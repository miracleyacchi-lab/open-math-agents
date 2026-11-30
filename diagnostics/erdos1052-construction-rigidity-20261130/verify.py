#!/usr/bin/env python3
"""Rebuild the partial Erdős 1052 research and audit transitive axioms.

Usage: python verify.py --mathlib /path/to/pinned/mathlib
Lean 4.33.1 and lake must be on PATH. Mathlib dependencies must already exist.
Uses a new temporary module directory; downloads nothing and modifies no
external checkout. This does not check or prove the original H2 declaration.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULES = [
    ("Rigidity", 5),
    ("RationalProductBound", 1),
    ("ExactBalanceExponentBound", 1),
    ("NeutralBridge", 3),
    ("UpstreamNeutralClassification", 0),
    ("UpstreamNeutralClassificationAudit", 3),
    ("OddExtensionObstructions", 10),
    ("SinglePrimeExtension", 8),
    ("FiveExtensionObstructions", 5),
    ("GlobalFinitenessBound", 4),
]


def capture(command: list[str], cwd: Path, env: dict[str, str]) -> str:
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    project = args.mathlib.resolve()
    env = os.environ.copy()
    version = capture(["lake", "env", "lean", "--version"], project, env)
    lean_commit = capture(["lake", "env", "lean", "--githash"], project, env)
    mathlib_commit = capture(["git", "rev-parse", "HEAD"], project, env)
    if lean_commit != LEAN_COMMIT or mathlib_commit != MATHLIB_COMMIT:
        raise SystemExit("Lean or Mathlib commit does not match the pinned environment.")
    report = {
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "lean_version": version,
        "lean_commit": lean_commit,
        "mathlib_commit": mathlib_commit,
        "formal_conjectures_pin": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "scope": "Partial structural results and existing-theorem reuse; H2 is not proved.",
        "original_h2_proved": False,
        "unbounded_family_constructed": False,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "modules": [],
    }
    successful = True
    with tempfile.TemporaryDirectory(prefix="erdos1052-construction-check-") as tmp:
        # Do not inherit stale research modules. lake supplies the pinned
        # project's Mathlib and package paths around this fresh directory.
        env["LEAN_PATH"] = tmp
        for module, expected_count in MODULES:
            source = root / f"{module}.lean"
            command = ["lake", "env", "lean", "-R", str(root),
                       "-o", str(Path(tmp) / f"{module}.olean"), str(source)]
            run = subprocess.run(command, cwd=project, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True)
            log = root / f"{module}.check.log"
            log.write_text(run.stdout, encoding="utf-8")
            printed = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
            printed += [(name, "") for name in re.findall(
                r"'([^']+)' does not depend on any axioms", run.stdout)]
            axioms = {name: sorted(x.strip() for x in body.split(",") if x.strip())
                      for name, body in printed}
            clean = (len(axioms) == expected_count and
                     all(set(xs) <= ALLOWED_AXIOMS for xs in axioms.values()))
            ok = run.returncode == 0 and clean
            report["modules"].append({
                "file": source.name,
                "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                "exit_code": run.returncode,
                "printed_axioms": axioms,
                "expected_printed_axiom_checks": expected_count,
                "axiom_audit_passed": clean,
                "passed": ok,
                "log": log.name,
            })
            print(f"{module}: {'PASS' if ok else 'FAIL'}; {len(axioms)} axiom checks",
                  flush=True)
            if not ok:
                print(run.stdout, flush=True)
                successful = False
                break
    report["total_printed_axiom_checks"] = sum(
        len(m["printed_axioms"]) for m in report["modules"])
    report["all_passed"] = successful and len(report["modules"]) == len(MODULES)
    (root / "verification.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
