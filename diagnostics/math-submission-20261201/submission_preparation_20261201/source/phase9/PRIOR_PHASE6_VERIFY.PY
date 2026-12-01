#!/usr/bin/env python3
"""Freshly compile the complete phase6 Lean package and exact new controls.

Usage: ERDOS1052_LEAN_BIN=/path/to/lean/bin python verify.py --mathlib PATH
The full explicit exponent bound is a paper theorem, not a Lean theorem.
No local proof olean from an earlier build is reused.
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
PARENT = "4e083ca04741753b332511a8abee0e0e41d2d3cf"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONTROLS = ["segment_check.py", "multi_child_check.py"]
NEW_SOURCES = {
    "FiniteCunninghamSegments.lean", "UniformAbundanceGap.lean",
    "ForestCharges.lean", "MultiChildGraham.lean", "UnarySegmentLoss.lean",
}


def run(cmd, *, cwd=HERE, env=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments(text):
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
    assert code == 0 and commit.strip() == MATHLIB, commit
    code, lean_path = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, env=env)
    assert code == 0, lean_path
    assert "research_phase" not in lean_path, "local previous proof path leaked"
    build = HERE / ".verification-build"
    if build.exists():
        shutil.rmtree(build)
    build.mkdir()
    env["LEAN_PATH"] = str(build) + os.pathsep + lean_path.strip()

    sources = {p.stem: p for p in HERE.glob("*.lean")}
    hashes = {p.name: sha256(p) for p in sources.values()}
    prior = json.loads((HERE / "PRIOR_PHASE5_VERIFICATION.json").read_text())
    parent = json.loads((HERE / "PARENT_SOURCE_HASHES.json").read_text())
    assert parent["parent_commit"] == PARENT
    assert len(parent["unchanged_lean_sources"]) == 35
    assert parent["unchanged_lean_sources"] == prior["lean_source_sha256"]
    for filename, digest in parent["unchanged_lean_sources"].items():
        assert hashes[filename] == digest, ("parent source changed", filename)
    assert set(hashes) - set(parent["unchanged_lean_sources"]) == NEW_SOURCES
    assert len(sources) == 40

    dependencies = {}
    for name, path in sources.items():
        clean = strip_comments(path.read_text(encoding="utf-8"))
        assert not re.search(r"\b(?:sorry|admit|axiom)\b", clean), path.name
        imports = re.findall(r"(?m)^import\s+([^\n]+)", clean)
        dependencies[name] = [m for line in imports for m in line.split() if m in sources]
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
        code, output = run(["lean", "--root", str(HERE), str(path),
                            "-o", str(build / (name + ".olean"))],
                           cwd=mathlib, env=env)
        (HERE / (name + ".check.log")).write_text(output, encoding="utf-8")
        record = {"file": path.name, "exit_code": code,
                  "seconds": round(time.monotonic() - start, 3)}
        checks.append(record)
        print(json.dumps(record), flush=True)
        assert code == 0, output
        assert "sorryAx" not in output, output
        file_reports = []
        for theorem, axioms in re.findall(
                r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
            aset = {x.strip() for x in axioms.split(",") if x.strip()}
            assert aset <= ALLOWED_AXIOMS, (theorem, aset)
            entry = {"theorem": theorem, "axioms": sorted(aset), "file": path.name}
            axiom_reports.append(entry)
            file_reports.append(entry)
        if path.name in NEW_SOURCES:
            assert file_reports, ("missing new source axiom reports", path.name)

    for filename, digest in hashes.items():
        assert sha256(HERE / filename) == digest, ("source changed during build", filename)
    audited = {r["theorem"] for r in axiom_reports}
    old_audited = {r["theorem"] for r in prior["axiom_reports"]}
    assert old_audited <= audited, ("lost previous report", old_audited - audited)
    for required in [
        "Erdos1052Phase6.UniformAbundanceGap.uniform_positive_gap_of_div_lt",
        "Erdos1052Phase6.FiniteCunningham.finite_prime_segment_endpoint_le",
        "Erdos1052Forest.NatForest.chargedVertices_card",
        "Erdos1052Forest.NatForest.cutVertices_card",
        "Erdos1052Phase6.MultiChildGraham.rho_split_finset",
        "Erdos1052Phase6.MultiChildGraham.branch_residual_penalty",
    ]:
        assert required in audited, ("missing main theorem report", required)

    controls = []
    for filename in CONTROLS:
        code, output = run([sys.executable, "-I", "-S", str(HERE / filename)])
        (HERE / (Path(filename).stem + ".check.log")).write_text(output, encoding="utf-8")
        assert code == 0, (filename, output)
        controls.append({"file": filename, "exit_code": code, "output": output.strip()})
        print(json.dumps({"exact_control": filename, "exit_code": code}), flush=True)

    result = {
        "status": "FRESH_LEAN_AND_EXACT_PHASE6_CONTROLS_ACCEPTED",
        "lean_version": version.strip(), "mathlib_commit": commit.strip(),
        "parent_commit": PARENT,
        "fresh_local_olean_directory": ".verification-build",
        "reused_preexisting_local_oleans": False,
        "lean_source_sha256": hashes, "lean_checks": checks,
        "axiom_reports": axiom_reports,
        "axiom_report_count": len(axiom_reports),
        "unique_audited_declarations": len(audited),
        "new_unique_audited_declarations": len(audited - old_audited),
        "unchanged_parent_lean_files": 35,
        "new_lean_files": sorted(NEW_SOURCES),
        "exact_controls": controls,
        "prior_phase3_to_phase5_searches_replayed": False,
        "automatic_69_branch_replay_performed": False,
        "explicit_bound_formula": {
            "N": "2*L0+K0", "C(H)": "H*2^H", "D(x)": "x^x",
            "U(H)": "64*(L0+1)*D(C(H))^2", "H0": 2,
            "H(i+1)": "U(H(i))", "A(L0,K0)": "2*C(H(N))^2+4",
            "conclusion": "max(a,e)<=A(L0,K0)",
            "hypotheses": ["ExactData a e P", "a>=1", "e>=1", "L<=L0", "K<=K0"],
        },
        "explicit_conditional_bound_paper_proved": True,
        "explicit_conditional_bound_full_Lean_checked": False,
        "uniform_rational_gap_Lean_checked": True,
        "finite_prime_segment_bound_Lean_checked": True,
        "generic_forest_charge_counts_Lean_checked": True,
        "multi_child_local_split_Lean_checked": True,
        "unary_local_loss_telescope_Lean_checked": True,
        "global_log_budget_full_Lean_checked": False,
        "bounded_L_implies_bounded_K_proved": False,
        "leaf_divergence_excluded": False,
        "absolute_H2_bound_proved": False,
        "five_source_general_three_leaf_bound_proved": False,
        "S_unit_theorem_Lean_checked": False,
        "official_H2_checker_submission_performed": False,
    }
    (HERE / "verification.json").write_text(
        json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], "sources": len(sources),
                      "axiom_reports": len(axiom_reports), "unique": len(audited),
                      "new": len(audited - old_audited)}), flush=True)


if __name__ == "__main__":
    main()
