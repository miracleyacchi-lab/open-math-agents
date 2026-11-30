#!/usr/bin/env python3
"""Rebuild every local Lean source from scratch and replay exact controls.

Usage:
  ERDOS1052_LEAN_BIN=/path/to/lean/bin python verify.py --mathlib /path/to/mathlib

Only the pinned Mathlib build is reused. All local .olean dependencies are
rebuilt into a fresh dedicated directory. This verifies structural leaf
theorems, not the original existential absolute-bound conjecture.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
EXPECTED_MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONTROL_FILES = [
    "compression_limits_check.py", "integer_path_check.py",
    "five_source_check.py", "global_graham_check.py",
]


def run(cmd, *, cwd=HERE, env=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout


def strip_comments(text):
    # Lean block comments nest. Preserve line boundaries for diagnostics.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    assert depth == 0, "unclosed Lean comment"
    return "".join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mathlib", required=True, type=Path)
    args = ap.parse_args()
    mathlib = args.mathlib.resolve()
    env = os.environ.copy()
    if env.get("ERDOS1052_LEAN_BIN"):
        env["PATH"] = env["ERDOS1052_LEAN_BIN"] + os.pathsep + env["PATH"]
    code, version = run(["lean", "--version"], cwd=mathlib, env=env)
    assert code == 0 and "4.33.1" in version, version
    code, commit = run(["git", "rev-parse", "HEAD"], cwd=mathlib, env=env)
    assert code == 0 and commit.strip() == EXPECTED_MATHLIB, commit
    code, lean_path = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, env=env)
    assert code == 0, lean_path
    build = HERE / ".verification-build"
    if build.exists():
        shutil.rmtree(build)
    build.mkdir()
    env["LEAN_PATH"] = str(build) + os.pathsep + lean_path.strip()

    sources = {p.stem: p for p in HERE.glob("*.lean")}
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
              for p in sources.values()}
    dependencies = {}
    for name, path in sources.items():
        clean = strip_comments(path.read_text(encoding="utf-8"))
        assert not re.search(r"\b(?:sorry|admit|axiom)\b", clean), path.name
        imports = re.findall(r"(?m)^import\s+([^\n]+)", clean)
        dependencies[name] = [m for line in imports for m in line.split()
                              if m in sources]
    order, active, done = [], set(), set()

    def visit(name):
        if name in done:
            return
        assert name not in active, ("cyclic import", name)
        active.add(name)
        for dep in dependencies[name]:
            visit(dep)
        active.remove(name)
        done.add(name)
        order.append(name)

    for name in sorted(sources):
        visit(name)

    checks, axiom_reports = [], []
    for name in order:
        path = sources[name]
        start = time.monotonic()
        cmd = ["lean", "--root", str(HERE), str(path),
               "-o", str(build / (name + ".olean"))]
        code, output = run(cmd, cwd=mathlib, env=env)
        (HERE / (name + ".check.log")).write_text(output, encoding="utf-8")
        record = {"file": path.name, "exit_code": code,
                  "seconds": round(time.monotonic() - start, 3)}
        checks.append(record)
        print(json.dumps(record), flush=True)
        assert code == 0, output
        assert "sorryAx" not in output, output
        for theorem, axioms in re.findall(
                r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
            aset = {x.strip() for x in axioms.split(",") if x.strip()}
            assert aset <= ALLOWED_AXIOMS, (theorem, aset)
            axiom_reports.append({"theorem": theorem, "axioms": sorted(aset)})
    for name, digest in hashes.items():
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, (
            "source changed while verifying", name)
    controls = []
    for filename in CONTROL_FILES:
        code, output = run([sys.executable, "-I", "-S", str(HERE / filename)])
        assert code == 0, (filename, output)
        controls.append({"file": filename, "exit_code": code, "output": output.strip()})
        print(output.strip(), flush=True)
    audited = {r["theorem"] for r in axiom_reports}
    for required in [
        "Erdos1052Phase3.ExactData.three_le_binary_leaves",
        "Erdos1052Phase3.ExactData.H2_three_le_binary_leaves",
        "Erdos1052Phase3.BinarySource.two_leaf_classification",
        "Erdos1052Phase3.BinarySource.exists_two_leaf_source_iff",
        "Erdos1052Phase3.ExactData.two_le_five_leaves",
        "Erdos1052Phase3.ExactData.total_leaves_eq_binary_add_five",
        "Erdos1052Phase3.UnitaryNormalization.exactData",
        "Erdos1052Phase3.UnitaryNormalization.upstream_H2_three_le_binary_leaves",
        "Erdos1052Phase3.UnitaryNormalization.upstream_H2_two_le_five_leaves",
        "Erdos1052Phase3.UnitaryNormalization.upstream_H2_five_le_total_leaves",
    ]:
        assert required in audited, ("missing principal axiom report", required)
    result = {
        "status": "FRESH_LEAN_AND_EXACT_CONTROLS_ACCEPTED",
        "lean_version": version.strip(),
        "mathlib_commit": commit.strip(),
        "fresh_local_olean_directory": ".verification-build",
        "reused_preexisting_local_oleans": False,
        "lean_source_sha256": hashes,
        "lean_checks": checks,
        "axiom_reports": axiom_reports,
        "exact_controls": controls,
        "absolute_H2_bound_proved": False,
        "compression_estimate_proved": False,
        "five_source_all_exponent_two_leaf_exclusion_proved": False,
    }
    (HERE / "verification.json").write_text(
        json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(result["status"], flush=True)


if __name__ == "__main__":
    main()
