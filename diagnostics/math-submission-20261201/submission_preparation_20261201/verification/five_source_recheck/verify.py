#!/usr/bin/env python3
"""Fresh strict check of the unchanged recovered five-adic source lemma."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parent.parent
EXPECTED_SOURCE = "61fddefd691b508de3149b6b4edb0aec421432321dd224fac824576ba75e6cae"
EXPECTED_MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def capture(command: list[str], *, cwd: Path, env: dict[str, str]) -> str:
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=PACKAGE / "runtime" / "mathlib")
    parser.add_argument("--lean-bin", type=Path,
                        default=PACKAGE / "runtime" / "lean-4.33.1-linux" / "bin")
    parser.add_argument("--source", type=Path, default=PACKAGE / "source" / "five_source_prior")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    mathlib = args.mathlib.resolve()
    lean_bin = args.lean_bin.resolve()
    source_dir = args.source.resolve()
    stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    output = (args.output or HERE / stamp).resolve()
    output.mkdir(parents=True, exist_ok=False)
    build = output / "build"
    build.mkdir()
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"
    lean, lake = str(lean_bin / "lean"), str(lean_bin / "lake")
    version = capture([lean, "--version"], cwd=mathlib, env=env)
    pin = capture(["git", "rev-parse", "HEAD"], cwd=mathlib, env=env)
    if not re.search(r"\bversion 4\.33\.1\b", version) or pin != EXPECTED_MATHLIB:
        raise RuntimeError(f"Unexpected environment: {version}, Mathlib {pin}")
    source = source_dir / "Erdos1052FiveSourceBound.lean"
    audit = source_dir / "Erdos1052FiveSourceBoundAudit.lean"
    hashes_before = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (source, audit)}
    if hashes_before[source.name] != EXPECTED_SOURCE:
        raise RuntimeError("Recovered source does not match its historical SHA256")
    declarations = re.findall(r"^#print axioms\s+(\S+)", audit.read_text(), re.MULTILINE)
    if len(declarations) != 9 or len(set(declarations)) != 9:
        raise RuntimeError("Expected the original audit's nine distinct declarations")
    lake_path = capture([lake, "env", "printenv", "LEAN_PATH"], cwd=mathlib, env=env)
    env["LEAN_PATH"] = str(build) + os.pathsep + lake_path
    report = {
        "created_utc": stamp, "lean_version": version, "mathlib_commit": pin,
        "compiler_flags": FLAGS, "source_sha256": hashes_before,
        "source_matches_historical_sha256": True,
        "fresh_build_directory": str(build), "uses_original_audit": True,
        "source_modified": False, "official_ci_acceptance_claimed": False,
        "all_passed": False, "checks": [],
    }
    all_ok = True
    outputs: dict[str, str] = {}
    for path in (source, audit):
        command = [lean, *FLAGS, "-R", str(source_dir), "-o", str(build / (path.stem + ".olean")),
                   str(path)]
        started = time.monotonic()
        result = subprocess.run(command, cwd=mathlib, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        elapsed = time.monotonic() - started
        log = output / (path.stem + ".log")
        log.write_text(result.stdout, encoding="utf-8")
        outputs[path.name] = result.stdout
        ok = result.returncode == 0 and "sorryAx" not in result.stdout
        report["checks"].append({"module": path.stem, "command": command,
                                 "exit_code": result.returncode,
                                 "elapsed_seconds": round(elapsed, 3), "log": log.name,
                                 "passed": ok})
        print(f"{path.name}: {'PASS' if ok else 'FAIL'}", flush=True)
        all_ok = all_ok and ok
        if not ok:
            break
    audited = {
        name: [part.strip() for part in raw.split(",") if part.strip()]
        for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                                   outputs.get(audit.name, ""))
    }
    # Some purely computational declarations can be axiom-free.
    for name in re.findall(r"'([^']+)' does not depend on any axioms", outputs.get(audit.name, "")):
        audited[name] = []
    unexpected = {name: sorted(set(axioms) - ALLOWED_AXIOMS)
                  for name, axioms in audited.items() if set(axioms) - ALLOWED_AXIOMS}
    missing = sorted(set(declarations) - set(audited))
    report["axiom_audit"] = {
        "theorem_count": len(declarations), "theorems": audited,
        "unexpected_axioms": unexpected, "missing_theorems": missing,
        "passed": not unexpected and not missing,
    }
    all_ok = all_ok and not unexpected and not missing
    hashes_after = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (source, audit)}
    report["source_unchanged_after_check"] = hashes_after == hashes_before
    report["all_passed"] = all_ok and hashes_after == hashes_before
    (output / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"REPORT={output / 'verification.json'}", flush=True)
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
