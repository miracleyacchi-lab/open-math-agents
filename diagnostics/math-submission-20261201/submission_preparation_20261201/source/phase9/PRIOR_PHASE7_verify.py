#!/usr/bin/env python3
"""Rebuild the complete explicit-bound package against pinned Mathlib.

Usage:
  ERDOS1052_LEAN_BIN=/path/to/lean-4.33.1/bin python verify.py --mathlib PATH

All local Lean dependencies are compiled from the sources in this folder
into a fresh directory. No previously compiled local proof is reused.
The exact-source explicit bound is required in the final axiom audit.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PARENT = "4e083ca04741753b332511a8abee0e0e41d2d3cf"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NEW_SOURCES = {
    "InterceptSupport.lean", "BranchDefectAggregation.lean",
    "ExactForestCutoff.lean", "ExactAbundanceGap.lean",
    "ForestReciprocalTail.lean", "FiniteThresholdRecurrence.lean",
    "FiniteCutoffNumerics.lean", "ExactProductTail.lean",
    "ExactExplicitBound.lean", "UpstreamExplicitBound.lean",
}
REQUIRED = {
    "Erdos1052Phase3.ExactData.explicit_max_bound",
    "Erdos1052Phase3.ExactData.positive_explicit_max_bound",
    "Erdos1052Phase3.ExactData.complexity_escape_of_large_exponent",
    "Erdos1052Phase3.ExactData.critical_interval_of_large_exponent",
    "Erdos1052Phase3.ExactData.reciprocal_tail_le_of_leaves_le",
    "Erdos1052Phase3.ExactData.empty_critical_interval_bounds_nodes",
    "Erdos1052Phase3.ExactData.bounded_subset_uniform_five_gap",
    "Erdos1052Phase3.ExactData.bounded_subset_uniform_two_gap",
    "Erdos1052Phase7.InterceptSupport.quotient_four_term_nondegenerate",
    "Erdos1052Phase7.BranchDefectAggregation.rational_cutoff_branch_defect_bound",
}


def run(args, *, cwd, env):
    r = subprocess.run(args, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return r.returncode, r.stdout


def digest(path):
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
    assert depth == 0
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
    assert all(x not in lean_path for x in ["research_phase", "root_formal", "/task1", "/task2", "/task3"])
    build = HERE / ".verification-build"
    if build.exists():
        shutil.rmtree(build)
    build.mkdir()
    env["LEAN_PATH"] = str(build) + os.pathsep + lean_path.strip()
    sources = {p.stem: p for p in HERE.glob("*.lean")}
    hashes = {p.name: digest(p) for p in sources.values()}
    prior = json.loads((HERE / "PRIOR_PHASE6_verification.json").read_text())
    assert len(prior["lean_source_sha256"]) == 40
    for name, value in prior["lean_source_sha256"].items():
        assert hashes[name] == value, ("frozen source changed", name)
    assert set(hashes) - set(prior["lean_source_sha256"]) == NEW_SOURCES
    assert len(sources) == 50

    dependencies = {}
    for name, p in sources.items():
        clean = strip_comments(p.read_text())
        assert not re.search(r"\b(?:sorry|admit|axiom)\b", clean), p.name
        imports = re.findall(r"(?m)^import\s+([^\n]+)", clean)
        dependencies[name] = [m for line in imports for m in line.split() if m in sources]
    order, seen, active = [], set(), set()

    def visit(name):
        if name in seen:
            return
        assert name not in active, ("cyclic import", name)
        active.add(name)
        for dep in dependencies[name]:
            visit(dep)
        active.remove(name)
        seen.add(name)
        order.append(name)

    for name in sorted(sources):
        visit(name)
    checks, reports = [], []
    for name in order:
        start = time.monotonic()
        code, output = run(["lean", "--root", str(HERE), str(sources[name]),
                            "-o", str(build / (name + ".olean"))], cwd=mathlib, env=env)
        (HERE / (name + ".check.log")).write_text(output)
        record = {"file": name + ".lean", "exit_code": code,
                  "seconds": round(time.monotonic()-start, 3)}
        checks.append(record)
        print(json.dumps(record), flush=True)
        assert code == 0 and "sorryAx" not in output, output
        local_reports = []
        for theorem, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
            ax = {s.strip() for s in axioms.split(",") if s.strip()}
            assert ax <= ALLOWED, (theorem, ax)
            report = {"theorem": theorem, "axioms": sorted(ax), "file": name + ".lean"}
            local_reports.append(report)
            reports.append(report)
        if name + ".lean" in NEW_SOURCES:
            assert local_reports, ("missing report", name)
    for name, value in hashes.items():
        assert digest(HERE / name) == value, ("changed during build", name)
    audited = {r["theorem"] for r in reports}
    previous = {r["theorem"] for r in prior["axiom_reports"]}
    assert previous <= audited
    assert REQUIRED <= audited, REQUIRED - audited
    result = {
        "status": "FULL_EXACT_EXPLICIT_BOUND_FRESH_LEAN_ACCEPTED",
        "lean_version": version.strip(), "mathlib_commit": commit.strip(),
        "parent_proof_commit": PARENT,
        "unchanged_parent_lean_files": 35,
        "unchanged_inherited_phase6_lean_files": 40,
        "new_lean_files_this_continuation": sorted(NEW_SOURCES),
        "lean_source_sha256": hashes, "lean_checks": checks,
        "reused_preexisting_local_oleans": False,
        "fresh_local_olean_directory": ".verification-build",
        "axiom_reports": reports,
        "axiom_report_count": len(reports),
        "unique_audited_declarations": len(audited),
        "new_unique_audited_declarations": len(audited-previous),
        "explicit_bound_formula": {
            "N": "2*L0+K0", "C(H)": "H*2^H", "D(x)": "x^x",
            "U(H)": "64*(L0+1)*D(C(H))^2", "H0": 2,
            "H(i+1)": "U(H(i))", "A(L0,K0)": "2*C(H(N))^2+4",
            "conclusion": "max(a,e)<=A(L0,K0)",
            "hypotheses": ["ExactData a e P", "Ltotal<=L0", "Ktotal<=K0"],
            "positive_exponent_wrapper_also_proved": True,
        },
        "explicit_conditional_bound_full_Lean_checked": True,
        "actual_forest_graph_wrappers_Lean_checked": True,
        "finite_reciprocal_and_product_tails_Lean_checked": True,
        "both_source_uniform_gap_wrappers_Lean_checked": True,
        "cutoff_forcing_and_final_recurrence_Lean_checked": True,
        "intercept_support_finiteness_paper_proved": True,
        "S_unit_theorem_Lean_checked": False,
        "bounded_L_implies_bounded_K_proved": False,
        "leaf_divergence_excluded": False,
        "absolute_H2_bound_proved": False,
        "global_log_budget_full_Lean_checked": False,
        "official_H2_submission_performed": False,
        "automatic_69_branch_replay_performed_here": False,
    }
    (HERE / "verification.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "sources": len(sources),
                      "audited": len(audited), "new_audited": len(audited-previous)}), flush=True)


if __name__ == "__main__":
    main()
