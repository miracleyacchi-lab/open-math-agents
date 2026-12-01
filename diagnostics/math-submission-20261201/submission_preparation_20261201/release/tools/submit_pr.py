#!/usr/bin/env python3
"""Inspect or submit one exact PR through gh, preserving ambiguous responses.

Default: read-only inspection. --submit permits one POST, followed by a GET
readback. A failed or malformed response never triggers an automatic POST retry.
The authenticated gh CLI is supplied by the person running this script.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Callable
from urllib.parse import quote, urlencode


@dataclass
class Reply:
    code: int
    stdout: bytes
    stderr: bytes = b""


def decode_response(reply: Reply) -> tuple[int | None, Any | None, str | None]:
    """Parse status before JSON; tolerate HTTP/1.1, HTTP/2, and empty bodies."""
    raw = reply.stdout.replace(b"\r\n", b"\n")
    status: int | None = None
    body = raw
    while body.startswith(b"HTTP/"):
        split = body.find(b"\n\n")
        if split < 0:
            return None, None, "incomplete HTTP headers"
        headers, body = body[:split], body[split + 2:]
        match = re.match(rb"HTTP/\S+\s+(\d{3})(?:\s|$)", headers)
        if not match:
            return None, None, "invalid HTTP status line"
        status = int(match.group(1))
    if not body.strip():
        return status, None, "empty HTTP body"
    try:
        return status, json.loads(body), None
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        return status, None, f"invalid JSON: {error}"


def matching_prs(data: Any, config: dict[str, Any]) -> list[dict[str, Any]]:
    if not isinstance(data, list):
        raise ValueError("PR list response is not a JSON array")
    found = []
    for item in data:
        if not isinstance(item, dict):
            raise ValueError("PR list contains a non-object entry")
        head = item.get("head") or {}
        base = item.get("base") or {}
        repo = head.get("repo") or {}
        if (head.get("ref") == config["branch"]
                and repo.get("full_name", "").lower() == config["head_repository"].lower()
                and base.get("ref") == config["base"]):
            found.append(item)
    return found


def describe_pr(item: dict[str, Any]) -> dict[str, Any]:
    return {key: item.get(key) for key in ("html_url", "number", "state", "draft", "merged_at")}


def operate(config: dict[str, Any], body: str, submit: bool,
            call: Callable[[str, str, dict[str, Any] | None], Reply]) -> dict[str, Any]:
    endpoint = f"repos/{config['repository']}/pulls"
    owner = config["head_repository"].split("/", 1)[0]
    query = urlencode({"state": "all", "base": config["base"],
                       "head": owner + ":" + config["branch"], "per_page": 100})

    def inspect() -> tuple[list[dict[str, Any]] | None, dict[str, Any]]:
        matches: list[dict[str, Any]] = []
        for page in range(1, 101):
            reply = call("GET", endpoint + "?" + query + f"&page={page}", None)
            status, data, error = decode_response(reply)
            detail = {"http_status": status, "gh_exit_code": reply.code, "parse_error": error}
            if reply.code != 0 or status != 200 or error:
                return None, detail
            try:
                matches.extend(matching_prs(data, config))
            except ValueError as exc:
                detail["parse_error"] = str(exc)
                return None, detail
            if len(data) < 100:
                return matches, detail
        return None, {"parse_error": "PR pagination exceeded 100 pages"}

    existing, detail = inspect()
    if existing is None:
        return {"status": "inspection_failed", "post_attempted": False, "detail": detail}
    if existing:
        return {"status": "already_exists", "post_attempted": False,
                "pull_requests": [describe_pr(item) for item in existing]}
    if not submit:
        return {"status": "not_found", "post_attempted": False}

    ref = f"repos/{config['head_repository']}/git/ref/heads/" + quote(config["branch"], safe="/")
    reply = call("GET", ref, None)
    status, data, error = decode_response(reply)
    actual_sha = (data.get("object") or {}).get("sha") if isinstance(data, dict) else None
    if reply.code != 0 or status != 200 or error or actual_sha != config["expected_head_sha"]:
        return {"status": "head_check_failed", "post_attempted": False,
                "expected_head_sha": config["expected_head_sha"], "observed_head_sha": actual_sha,
                "http_status": status, "gh_exit_code": reply.code, "parse_error": error}

    payload = {"title": config["title"], "head": owner + ":" + config["branch"],
               "base": config["base"], "body": body, "draft": config["draft"],
               "maintainer_can_modify": True}
    reply = call("POST", endpoint, payload)
    status, data, error = decode_response(reply)
    post = {"http_status": status, "gh_exit_code": reply.code, "parse_error": error}
    if reply.code == 0 and status == 201 and not error:
        try:
            confirmed = matching_prs([data], config)
        except ValueError:
            confirmed = []
        if confirmed and confirmed[0].get("html_url"):
            return {"status": "created", "post_attempted": True,
                    "pull_requests": [describe_pr(confirmed[0])], "post_response": post}

    # A timeout or 5xx may occur after the server committed the write. Read back
    # the exact head before reporting uncertainty. Never POST again in this run.
    observed, readback = inspect()
    if observed:
        return {"status": "observed_after_post", "post_attempted": True,
                "pull_requests": [describe_pr(item) for item in observed], "post_response": post}
    return {"status": "post_outcome_unconfirmed", "post_attempted": True,
            "post_response": post, "readback": readback,
            "instruction": "Inspect again without --submit. Do not automatically repeat POST."}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", type=Path)
    parser.add_argument("--submit", action="store_true")
    parser.add_argument("--expected-head", help="Exact reviewed commit SHA after creating a fresh branch")
    parser.add_argument("--log-dir", type=Path)
    args = parser.parse_args()
    config_path = args.config.resolve()
    config = json.loads(config_path.read_text(encoding="utf-8"))
    if args.expected_head:
        if not re.fullmatch(r"[0-9a-fA-F]{40}", args.expected_head):
            parser.error("--expected-head must be a complete 40-character commit SHA")
        config["expected_head_sha"] = args.expected_head.lower()
    if args.submit and not config.get("expected_head_sha"):
        parser.error("Supply --expected-head with the reviewed local commit before submitting this new branch")
    source = (config_path.parent / config["source_file"]).resolve()
    observed_hash = hashlib.sha256(source.read_bytes()).hexdigest()
    if observed_hash != config["source_sha256"]:
        raise ValueError("Local submission source differs from the reviewed SHA-256")
    if not isinstance(config["draft"], bool):
        raise ValueError("draft must be a JSON boolean")
    body = (config_path.parent / config["body_file"]).read_text(encoding="utf-8")
    timestamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    log_dir = (args.log_dir or config_path.parent / "submission_logs" / timestamp).resolve()
    log_dir.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ)
    env.pop("GH_DEBUG", None)
    env["GH_PROMPT_DISABLED"] = "1"
    env["GH_PAGER"] = "cat"
    sequence = 0

    def call(method: str, endpoint: str, payload: dict[str, Any] | None) -> Reply:
        nonlocal sequence
        sequence += 1
        stem = f"{sequence:02d}_{method.lower()}"
        command = ["gh", "api", endpoint, "--method", method, "--include",
                   "-H", "Accept: application/vnd.github+json"]
        if payload is not None:
            payload_file = log_dir / (stem + ".request.json")
            payload_file.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
                                    encoding="utf-8")
            command.extend(["--input", str(payload_file)])
        try:
            result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                    env=env, timeout=180)
            reply = Reply(result.returncode, result.stdout, result.stderr)
        except subprocess.TimeoutExpired as exc:
            reply = Reply(124, exc.stdout or b"", (exc.stderr or b"") + b"\nrequest timed out\n")
        except OSError as exc:
            reply = Reply(127, b"", str(exc).encode("utf-8"))
        (log_dir / (stem + ".response.txt")).write_bytes(reply.stdout)
        (log_dir / (stem + ".stderr.txt")).write_bytes(reply.stderr)
        return reply

    result = operate(config, body, args.submit, call)
    result["source_sha256"] = observed_hash
    result["log_dir"] = str(log_dir)
    (log_dir / "result.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n",
                                         encoding="utf-8")
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0 if result["status"] in {"not_found", "already_exists", "created", "observed_after_post"} else 1


if __name__ == "__main__":
    sys.exit(main())
