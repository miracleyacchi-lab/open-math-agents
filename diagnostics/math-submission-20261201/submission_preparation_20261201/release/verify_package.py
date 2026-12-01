#!/usr/bin/env python3
"""Verify the frozen source snapshot, submission configs, bundles, and links."""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote
import zipfile


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    root = args.snapshot.resolve()
    manifest = json.loads((root / "MANIFEST.json").read_text())
    expected = {row["path"] for row in manifest["files"]}
    assert len(expected) == len(manifest["files"]), "Duplicate manifest paths"
    observed = {p.relative_to(root).as_posix() for p in root.rglob("*")
                if p.is_file() and p not in {root / "MANIFEST.json", root / "SHA256SUMS"}}
    assert expected == observed, {"missing": sorted(expected-observed), "extra": sorted(observed-expected)}
    for row in manifest["files"]:
        path = root / row["path"]
        assert path.stat().st_size == row["bytes"], path
        assert hashlib.sha256(path.read_bytes()).hexdigest() == row["sha256"], path
    expected_sums = "".join(row["sha256"] + "  " + row["path"] + "\n" for row in manifest["files"])
    assert (root / "SHA256SUMS").read_text() == expected_sums

    prep = root / "submission_preparation_20261201"
    configs = []
    for name, directory in [("erdos1052-r2.json", "erdos1052_r2"),
                            ("friedland-seven-split.json", "friedland_seven_split")]:
        config_path = prep / "submissions" / name
        config = json.loads(config_path.read_text())
        source = config_path.parent / config["source_file"]
        assert hashlib.sha256(source.read_bytes()).hexdigest() == config["source_sha256"], source
        body = config_path.parent / config["body_file"]
        assert body.is_file()
        submission_record = json.loads((config_path.parent / directory / "SUBMISSION.json").read_text())
        body_hash = submission_record.get("body_sha256", submission_record.get("pr_body_sha256"))
        assert body_hash == hashlib.sha256(body.read_bytes()).hexdigest(), body
        bundle = config_path.parent / directory / "submission.bundle"
        result = subprocess.run(["git", "bundle", "list-heads", str(bundle)],
                                capture_output=True, check=True, text=True)
        expected_head = config["expected_head_sha"] + " refs/heads/" + config["branch"]
        assert expected_head in result.stdout.splitlines(), result.stdout
        configs.append({"config": name, "source_sha256": config["source_sha256"],
                        "bundle_head_matches_config": True, "expected_head": config["expected_head_sha"]})

    status = json.loads((root / "STATUS.json").read_text())
    for unit in status["fresh_verified_units"]:
        record_path = root / unit["record"]
        assert hashlib.sha256(record_path.read_bytes()).hexdigest() == unit["record_sha256"]
        record = json.loads(record_path.read_text())
        assert record["all_passed"] and record["axiom_audit"]["passed"]
    for reduction in status["formal_reductions"]:
        verdict_path = root / reduction["verdict_record"]
        run_path = root / reduction["run_record"]
        assert hashlib.sha256(verdict_path.read_bytes()).hexdigest() == reduction["verdict_sha256"]
        assert hashlib.sha256(run_path.read_bytes()).hexdigest() == reduction["run_sha256"]
        verdict = json.loads(verdict_path.read_text())
        run = json.loads(run_path.read_text())
        assert verdict["verdict"] == "accepted" and verdict["ok"]
        assert run["exit_code"] == 0 and run["source_sha256"] == reduction["source_sha256"]

    documents = {root / "README.md"}
    for folder in ["release", "papers", "inventory"]:
        documents.update((prep / folder).glob("*.md"))
    # This template is copied to root/README.md, which is checked above.
    # Its root-relative links intentionally do not resolve at the template path.
    documents.discard(prep / "release/PACKAGE_README.md")
    for folder in ["lean_new", "lean_other", "lean_portfolio", "lean_recovered_extra", "lean_extended"]:
        documents.update((prep / folder).glob("*.md"))
    documents.update((prep / "submissions/erdos1052_r2").glob("*.md"))
    documents.update((prep / "submissions/friedland_seven_split").glob("*.md"))
    link_count = 0
    broken = []
    for path in sorted(documents):
        text = re.sub(r"```.*?```", "", path.read_text(encoding="utf-8"), flags=re.S)
        for target in re.findall(r"\[[^\]\n]*\]\(([^)\n]+)\)", text):
            if target.startswith(("http:", "https:", "mailto:", "#", "sandbox:")):
                continue
            target = target.split("#", 1)[0]
            if not target:
                continue
            resolved = (path.parent / unquote(target)).resolve()
            link_count += 1
            if not resolved.exists():
                broken.append({"document": str(path.relative_to(root)), "target": target})
    assert not broken, broken

    embedded_archives = []
    forbidden = {".olean", ".ilean", ".pyc", ".dll", ".exe", ".so"}
    assert not [str(p) for p in root.rglob("*") if p.is_file() and p.suffix in forbidden]
    for path in root.rglob("*.zip"):
        with zipfile.ZipFile(path) as archive:
            assert archive.testzip() is None
            assert not [name for name in archive.namelist() if Path(name).suffix in forbidden]
            embedded_archives.append({"path": str(path.relative_to(root)), "files": len(archive.namelist())})

    result = {
        "checked_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "all_passed": True, "manifest_files_checked": len(expected),
        "top_level_manifest_and_checksum_files": 2,
        "fresh_proof_modules": status["fresh_local_proof_modules"],
        "fresh_audited_declarations": status["fresh_audited_theorems"],
        "complete_locally_accepted_formal_reductions": len(status["formal_reductions"]),
        "submission_configs": configs, "review_documents": len(documents),
        "local_markdown_links_checked": link_count,
        "compiled_runtime_artifacts_found": False, "embedded_archives": embedded_archives,
        "scope": "Archive integrity and exact accepted source identities, not a new Lean run or remote submission",
    }
    if args.output:
        args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
