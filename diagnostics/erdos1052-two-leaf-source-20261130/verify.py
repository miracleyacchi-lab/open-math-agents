#!/usr/bin/env python3
"""Replay this package's arithmetic controls and Lean kernels.

This does not formalize the complete forest classification or prove H2.
The source-completeness controls are finite controls, not an infinite proof.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
EXPECTED_MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
EXPECTED_LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command: list[str], cwd: Path, log: Path, env: dict[str, str]) -> dict:
    proc = subprocess.run(command, cwd=cwd, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=300)
    log.write_text(proc.stdout)
    if proc.returncode:
        raise RuntimeError(f"Failed ({proc.returncode}): {command}; see {log}")
    return {"command": command, "cwd": str(cwd), "exit_code": proc.returncode,
            "log": str(log.relative_to(ROOT))}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=ROOT.parent / "mathlib")
    parser.add_argument("--lean-bin", type=Path,
                        default=Path("/tmp/erdos1052-runtime/lean-4.33.1-linux/bin"))
    args = parser.parse_args()
    mathlib = args.mathlib.resolve()
    lean_bin = args.lean_bin.resolve()
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env.get("PATH", "")
    lean = shutil.which("lean", path=env["PATH"])
    lake = shutil.which("lake", path=env["PATH"])
    if not lean or not lake:
        raise RuntimeError("Lean and Lake must be available; supply --lean-bin.")
    version = subprocess.check_output([lean, "--version"], text=True, env=env).strip()
    mathlib_sha = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip()
    if "4.33.1" not in version or EXPECTED_LEAN_COMMIT not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")
    if mathlib_sha != EXPECTED_MATHLIB:
        raise RuntimeError(f"Unexpected mathlib revision: {mathlib_sha}")

    import sympy

    out = ROOT / "verification"
    out.mkdir(exist_ok=True)
    python_files = ["source_arithmetic_check.py", "two_leaf_audit.py",
                    "defect_fraction_checks.py", "iteration_barrier_check.py"]
    lean_files = ["FourStepFork.lean", "MinusFork.lean"]
    hashes = {name: digest(ROOT / name) for name in python_files + lean_files}
    hashes["support/source_completeness_probe.py"] = digest(
        ROOT / "support/source_completeness_probe.py")
    hashes["target_H2.txt"] = digest(ROOT / "target_H2.txt")
    records = {}
    with tempfile.TemporaryDirectory(prefix="erdos1052-fork-verify-") as fresh:
        tasks = []
        with ThreadPoolExecutor(max_workers=4) as pool:
            for name in python_files:
                log = out / (Path(name).stem + ".log")
                tasks.append((name, pool.submit(run, [sys.executable, str(ROOT / name)],
                                               ROOT, log, env)))
            for name in lean_files:
                log = out / (Path(name).stem + ".log")
                command = [lake, "env", lean, "--root", str(ROOT), str(ROOT / name),
                           "-o", str(Path(fresh) / (Path(name).stem + ".olean"))]
                tasks.append((name, pool.submit(run, command, mathlib, log, env)))
            for name, future in tasks:
                record = future.result()
                if name.endswith(".lean"):
                    output = (ROOT / record["log"]).read_text()
                    if "sorryAx" in output:
                        raise AssertionError(f"sorryAx reported in {name}")
                    matches = re.findall(
                        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, re.S)
                    axioms = {theorem: sorted(x.strip() for x in deps.split(",") if x.strip())
                              for theorem, deps in matches}
                    if len(axioms) != 17:
                        raise AssertionError(f"Expected 17 axiom reports in {name}, got {len(axioms)}")
                    for theorem, deps in axioms.items():
                        if not set(deps) <= ALLOWED_AXIOMS:
                            raise AssertionError((theorem, deps))
                    record.update({"axioms": axioms, "axiom_theorem_count": len(axioms),
                                   "fresh_olean_output": True})
                records[name] = record
                print(f"PASS {name}", flush=True)

    prior_manifest = ROOT / "manifest.json"
    manifest_check = None
    if prior_manifest.exists():
        manifest = json.loads(prior_manifest.read_text())
        bad = [item["path"] for item in manifest["files"]
               if digest(ROOT / item["path"]) != item["sha256"]
               and not item["path"].startswith("verification/")]
        # Logs and fresh compile paths in verification/ are expected to change
        # between independent replays. All source and data files must match.
        if bad:
            raise AssertionError(f"Manifest mismatch: {bad}")
        manifest_check = {"non_verification_files_matched": True,
                          "verification_outputs_regenerated": True}

    report = {
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version,
        "sympy_version": sympy.__version__,
        "lean_version": version,
        "mathlib_commit": mathlib_sha,
        "source_sha256": hashes,
        "checks": records,
        "axiom_theorem_count": sum(r.get("axiom_theorem_count", 0) for r in records.values()),
        "manifest_check": manifest_check,
        "mathematical_leaf_classification_proof": "source_arithmetic.md",
        "independent_mathematical_audit": "two_leaf_audit.md",
        "all_finite_controls_passed": True,
        "arithmetic_kernels_lean_checked": True,
        "whole_forest_classification_lean_checked": False,
        "absolute_h2_bound_proved": False,
        "unbounded_family_of_exact_solutions_constructed": False,
    }
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"ok": True, "checks": len(records),
                      "axiom_theorem_count": report["axiom_theorem_count"],
                      "absolute_h2_bound_proved": False}))


if __name__ == "__main__":
    main()
