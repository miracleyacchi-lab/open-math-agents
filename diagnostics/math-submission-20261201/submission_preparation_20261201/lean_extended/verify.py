#!/usr/bin/env python3
"""Rebuild and audit every theorem against the pinned Lean/Mathlib environment."""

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


ROOT = Path(__file__).resolve().parent
EXPECTED_LEAN = "4.33.1"
EXPECTED_MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
NAMESPACES = {'RectangularGridArms': 'OMA.RectangularGridArms', 'CombinedArmCircuits': 'OMA.CombinedArmCircuits', 'DeficitTwoVandermonde': 'OMA.DeficitTwoVandermonde', 'MixedPencilElementary': 'FriedlandMixed'}
MODULES = list(NAMESPACES)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def capture(command: list[str], *, cwd: Path, env: dict[str, str]) -> str:
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=ROOT.parent / "runtime" / "mathlib")
    parser.add_argument(
        "--lean-bin", type=Path,
        default=ROOT.parent / "runtime" / "lean-4.33.1-linux" / "bin",
    )
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    mathlib = args.mathlib.resolve()
    lean_bin = args.lean_bin.resolve()
    timestamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    output = (args.output or ROOT / "verification" / timestamp).resolve()
    output.mkdir(parents=True, exist_ok=False)
    build = output / "build"
    build.mkdir()
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"
    lean = str(lean_bin / "lean")
    lake = str(lean_bin / "lake")
    version = capture([lean, "--version"], cwd=mathlib, env=env)
    mathlib_commit = capture(["git", "rev-parse", "HEAD"], cwd=mathlib, env=env)
    if not re.search(rf"\bversion {re.escape(EXPECTED_LEAN)}\b", version):
        raise RuntimeError(f"Unexpected Lean version: {version}")
    if mathlib_commit != EXPECTED_MATHLIB:
        raise RuntimeError(f"Unexpected Mathlib commit: {mathlib_commit}")
    lake_path = capture([lake, "env", "printenv", "LEAN_PATH"], cwd=mathlib, env=env)
    env["LEAN_PATH"] = str(build) + os.pathsep + lake_path
    report = {
        "created_utc": timestamp,
        "lean_version": version,
        "mathlib_commit": mathlib_commit,
        "compiler_flags": ["-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"],
        "all_passed": False,
        "official_ci_acceptance_claimed": False,
        "modules": [],
        "axiom_audit": {},
    }
    declarations: list[str] = []
    all_ok = True
    for module in MODULES:
        source = ROOT / f"{module}.lean"
        contents = source.read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit|axiom)\b", contents):
            raise RuntimeError(f"Forbidden placeholder or added axiom in {source.name}")
        declarations.extend(
            f"{NAMESPACES[module]}.{name}"
            for name in re.findall(r"^theorem\s+(\w+)", contents, flags=re.MULTILINE)
        )
        command = [
            lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", "-R", str(ROOT),
            "-o", str(build / f"{module}.olean"), str(source),
        ]
        started = time.monotonic()
        result = subprocess.run(command, cwd=mathlib, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
        log = output / f"{module}.log"
        log.write_text(result.stdout, encoding="utf-8")
        ok = result.returncode == 0 and "sorryAx" not in result.stdout
        report["modules"].append({
            "module": module,
            "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "exit_code": result.returncode,
            "elapsed_seconds": round(time.monotonic() - started, 3),
            "log": log.name,
            "passed": ok,
        })
        print(f"{module}: {'PASS' if ok else 'FAIL'}", flush=True)
        if not ok:
            all_ok = False
    if all_ok:
        audit_source = build / "AxiomAudit.lean"
        audit_source.write_text(
            "".join(f"import {module}\n" for module in MODULES) + "\n" +
            "\n".join(f"#print axioms {name}" for name in declarations) + "\n",
            encoding="utf-8",
        )
        result = subprocess.run(
            [lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", "-R", str(build), str(audit_source)],
            cwd=mathlib, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300,
        )
        (output / "AxiomAudit.log").write_text(result.stdout, encoding="utf-8")
        audited: dict[str, list[str]] = {}
        pattern = r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]"
        for name, raw in re.findall(pattern, result.stdout):
            audited[name] = [item.strip() for item in raw.split(",") if item.strip()]
        unexpected = {
            name: sorted(set(axioms) - ALLOWED_AXIOMS)
            for name, axioms in audited.items() if set(axioms) - ALLOWED_AXIOMS
        }
        missing = sorted(set(declarations) - set(audited))
        audit_ok = result.returncode == 0 and not unexpected and not missing
        report["axiom_audit"] = {
            "exit_code": result.returncode,
            "theorem_count": len(declarations),
            "theorems": audited,
            "unexpected_axioms": unexpected,
            "missing_theorems": missing,
            "passed": audit_ok,
        }
        all_ok = all_ok and audit_ok
        print(f"Axiom audit ({len(declarations)} theorems): {'PASS' if audit_ok else 'FAIL'}",
              flush=True)
    report["all_passed"] = all_ok
    (output / "verification.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(f"REPORT={output / 'verification.json'}", flush=True)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
