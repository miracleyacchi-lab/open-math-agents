#!/usr/bin/env python3
"""Recheck exact certificates and rebuild the formal exponent exclusion.

Usage: python verify.py --mathlib /path/to/pinned/mathlib
Lean 4.33.1/lake must be on PATH and the selected Mathlib cache must exist.
Only the standard Python library is needed. No files are downloaded, and
the supplied Mathlib checkout is not edited. H2 is not proved by this run.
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
import sys
import tempfile

MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULES = [
    ("dependencies/Rigidity.lean", 5),
    ("dependencies/NeutralBridge.lean", 3),
    ("PrimeIndex67Certificate.lean", 1),
    ("PrimeIndex67Exclusion.lean", 5),
    ("UpstreamDirectDonorBound.lean", 1),
]
PYTHON_AUDITS = [
    "construction_attack_probe.py",
    "rigidity_attack_probe.py",
    "eligible_abundant_forest_probe.py",
    "prime_index_source_audit.py",
    "recovered_tail_archives/erdos1052_global_followup/erdos1052_global_followup_verify.py",
    "recovered_tail_archives/erdos1052_leaf_bound_research/erdos1052_leaf_bound_verify.py",
]


def capture(command, cwd, env):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    project = args.mathlib.resolve()
    env = os.environ.copy()
    lean_version = capture(["lake", "env", "lean", "--version"], project, env)
    lean_commit = capture(["lake", "env", "lean", "--githash"], project, env)
    mathlib_commit = capture(["git", "rev-parse", "HEAD"], project, env)
    if lean_commit != LEAN_COMMIT or mathlib_commit != MATHLIB_COMMIT:
        raise SystemExit("The Lean or Mathlib commit does not match the pinned environment.")
    report = {
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "lean_version": lean_version,
        "lean_commit": lean_commit,
        "mathlib_commit": mathlib_commit,
        "formal_conjectures_pin": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "original_H2_proved": False,
        "unbounded_actual_solution_family_constructed": False,
        "matveev_argument_formalized": False,
        "formal_scope": "ExactBalance implies e % 134 != 67; existing direct donor inequality.",
        "modules": [],
        "python_audits": [],
    }
    ok = True
    with tempfile.TemporaryDirectory(prefix="erdos1052-source-gap-check-") as tmp:
        # Never inherit stale research oleans from a preceding local build.
        env["LEAN_PATH"] = tmp
        for relative, expected_count in MODULES:
            source = root / relative
            command = ["lake", "env", "lean", "-R", str(source.parent),
                       "-o", str(Path(tmp) / (source.stem + ".olean")), str(source)]
            run = subprocess.run(command, cwd=project, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = root / (source.stem + ".check.log")
            log.write_text(run.stdout, encoding="utf-8")
            printed = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
            printed += [(name, "") for name in re.findall(
                r"'([^']+)' does not depend on any axioms", run.stdout)]
            axioms = {name: sorted(x.strip() for x in body.split(",") if x.strip())
                      for name, body in printed}
            clean = (len(axioms) == expected_count and
                     all(set(xs) <= ALLOWED_AXIOMS for xs in axioms.values()))
            passed = run.returncode == 0 and clean
            report["modules"].append({
                "file": relative,
                "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                "exit_code": run.returncode,
                "expected_axiom_checks": expected_count,
                "printed_axioms": axioms,
                "passed": passed,
                "log": log.name,
            })
            print(f"{relative}: {'PASS' if passed else 'FAIL'}; {len(axioms)} axiom checks",
                  flush=True)
            if not passed:
                print(run.stdout, flush=True)
                ok = False
                break
    if ok:
        for relative in PYTHON_AUDITS:
            source = root / relative
            run = subprocess.run([sys.executable, str(source)], cwd=source.parent,
                                 text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = root / (source.stem + ".replay.log")
            log.write_text(run.stdout, encoding="utf-8")
            passed = run.returncode == 0
            if relative == "prime_index_source_audit.py" and passed:
                expected = json.loads((root / "prime_index_source_audit.json").read_text())
                passed = json.loads(run.stdout) == expected
            report["python_audits"].append({
                "file": relative,
                "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                "exit_code": run.returncode,
                "passed": passed,
                "log": log.name,
                "scope": "Exact stated certificate; not a global search cutoff.",
            })
            print(f"{relative}: {'PASS' if passed else 'FAIL'}", flush=True)
            if not passed:
                print(run.stdout, flush=True)
                ok = False
                break
    report["all_passed"] = (ok and len(report["modules"]) == len(MODULES)
                            and len(report["python_audits"]) == len(PYTHON_AUDITS))
    report["total_printed_axiom_checks"] = sum(
        len(m["printed_axioms"]) for m in report["modules"])
    (root / "verification.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
