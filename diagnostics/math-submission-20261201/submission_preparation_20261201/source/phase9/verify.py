#!/usr/bin/env python3
"""Freshly rebuild the triangular-intercept / boundary-root package.

ERDOS1052_LEAN_BIN=/path/to/lean-4.33.1/bin python verify.py --mathlib PATH

The pinned Mathlib library may be reused. Every local proof dependency is
rebuilt in a new directory. No external S-unit theorem is added as an axiom.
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
PARENT = "26c29e860ecabbe4c17f503d67c9d5a238317887"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "Erdos1052Phase3.ExactData.explicit_max_bound",
    "Erdos1052Phase3.UnitaryNormalization.upstream_bounded_complexity_exponents",
    "Erdos1052Phase8.PositiveMonomialRigidity.factors_positive_of_nonzero_product",
    "Erdos1052Phase8.PositiveMonomialRigidity.source_monomial_slopes_zero",
    "Erdos1052Phase8.PositiveMonomialRigidity.zero_sum_block_preserved",
    "Erdos1052Phase8.InterceptPrimeCap.intercept_divisor_le_five_cap",
    "Erdos1052Phase8.InterceptSourceArithmetic.intercept_five_valuation_identity",
    "Erdos1052Phase8.InterceptSourceArithmetic.control_exactData",
    "Erdos1052Phase3.ExactData.reciprocal_tail_le_uniform_dyadic",
    "Erdos1052Phase3.ExactData.abundance_tail_le_uniform_dyadic",
    "Erdos1052Phase3.ExactData.uniform_prefix_mass",
    "Erdos1052Phase3.ExactData.high_child_defect_sum_le_uniform_dyadic",
    "Erdos1052Phase3.ExactData.high_child_defect_explicit_modulus",
    "Erdos1052Phase3.ExactData.support_unique",
    "Erdos1052Phase9.TriangularPositiveCore.positive_everywhere_of_nonnegative_boundary",
    "Erdos1052Phase9.TriangularPositiveCore.positive_monomial_minus_sum_is_monomial",
    "Erdos1052Phase3.ExactData.prefix_ratio_eq_root_quotient",
    "Erdos1052Phase3.ExactData.prefix_smooth_coprime_root_product",
    "Erdos1052Phase3.ExactData.uniform_prefix_root_mass",
    "Erdos1052Phase3.ExactData.uniform_prefix_root_mass_both",
    "Erdos1052Phase3.ExactData.prefix_completion_equation",
    "Erdos1052Phase3.ExactData.forced_boundary_extension",
    "Erdos1052Phase3.ExactData.source_exponents_lt_resolution_of_prefix_contained",
    "Erdos1052Phase9.DyadicChainDigits.defect_bitIndices",
    "Erdos1052Phase9.DyadicChainDigits.exceptions_eq_defect_gaps",
}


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


def run(cmd, cwd, env):
    r = subprocess.run(cmd, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return r.returncode, r.stdout


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mathlib", required=True, type=Path)
    args = ap.parse_args()
    mathlib = args.mathlib.resolve()
    env = os.environ.copy()
    if env.get("ERDOS1052_LEAN_BIN"):
        env["PATH"] = env["ERDOS1052_LEAN_BIN"] + os.pathsep + env["PATH"]
    code, version = run(["lean", "--version"], mathlib, env)
    assert code == 0 and "4.33.1" in version, version
    code, commit = run(["git", "rev-parse", "HEAD"], mathlib, env)
    assert code == 0 and commit.strip() == MATHLIB, commit
    code, lean_path = run(["lake", "env", "printenv", "LEAN_PATH"], mathlib, env)
    assert code == 0, lean_path
    assert all(x not in lean_path for x in ["research_phase", "root_formal", "/task1", "/task2", "/task3", "/phase8", "/phase9"])
    build = HERE / ".verification-build"
    if build.exists():
        shutil.rmtree(build)
    build.mkdir()
    env["LEAN_PATH"] = str(build) + os.pathsep + lean_path.strip()
    sources = {p.stem: p for p in HERE.glob("*.lean")}
    hashes = {p.name: digest(p) for p in sources.values()}
    prior = json.loads((HERE / "PRIOR_PHASE8_verification.json").read_text())
    assert len(prior["lean_source_sha256"]) == 59
    for name, value in prior["lean_source_sha256"].items():
        assert hashes[name] == value, ("frozen parent source changed", name)
    new_sources = set(hashes) - set(prior["lean_source_sha256"])
    expected_new = set(json.loads((HERE / "PROVENANCE.json").read_text())["new_lean_files"])
    assert new_sources == expected_new, (new_sources, expected_new)
    dependencies = {}
    for name, path in sources.items():
        clean = strip_comments(path.read_text())
        assert not re.search(r"\b(?:sorry|admit|axiom)\b", clean), path.name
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
                            "-o", str(build / (name + ".olean"))], mathlib, env)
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
        for theorem in re.findall(r"'([^']+)' does not depend on any axioms", output):
            report = {"theorem": theorem, "axioms": [], "file": name + ".lean"}
            local_reports.append(report)
            reports.append(report)
        if name + ".lean" in new_sources:
            assert local_reports, ("missing audit", name)
            assert "warning:" not in output, ("new-source warning", name, output)
    for name, value in hashes.items():
        assert digest(HERE / name) == value, ("source changed during build", name)
    audited = {r["theorem"] for r in reports}
    previous = {r["theorem"] for r in prior["axiom_reports"]}
    assert previous <= audited
    assert REQUIRED <= audited, REQUIRED - audited
    result = {
        "status": "TRIANGULAR_INTERCEPT_AND_BOUNDARY_ROOT_FRESH_LEAN_ACCEPTED",
        "lean_version": version.strip(), "mathlib_commit": commit.strip(),
        "parent_proof_commit": PARENT,
        "unchanged_parent_lean_files": 59,
        "new_lean_files": sorted(new_sources),
        "lean_source_sha256": hashes, "lean_checks": checks,
        "reused_preexisting_local_oleans": False,
        "fresh_local_olean_directory": ".verification-build",
        "axiom_reports": reports,
        "axiom_report_count": len(reports),
        "unique_audited_declarations": len(audited),
        "new_unique_audited_declarations": len(audited-previous),
        "inherited_explicit_bound_full_Lean_checked": True,
        "branching_fixed_intercept_support_finiteness_paper_proved": True,
        "branching_finiteness_full_Lean_checked": False,
        "S_unit_theorem_Lean_checked": False,
        "positive_interpolation_core_Lean_checked": True,
        "actual_uniform_reciprocal_and_abundance_tails_Lean_checked": True,
        "actual_uniform_prefix_mass_Lean_checked": True,
        "actual_high_child_defect_uniform_tail_Lean_checked": True,
        "finite_uniform_tail_modulus_Lean_checked": True,
        "complete_quotient_intercept_arithmetic_Lean_checked": True,
        "source_support_uniqueness_Lean_checked": True,
        "triangular_intercept_analytic_core_Lean_checked": True,
        "triangular_intercept_finiteness_paper_proved": True,
        "triangular_intercept_finiteness_full_Lean_checked": False,
        "bounded_positive_unit_sum_length_finiteness_paper_proved": True,
        "binary_intercept_weight_boundedness_equivalence_paper_proved": True,
        "binary_intercept_weight_bound_from_leaves_alone_proved": False,
        "fixed_support_explicit_solution_count_paper_proved": True,
        "fixed_support_solution_count_is_exponent_height_bound": False,
        "actual_reduced_prefix_denominator_Lean_checked": True,
        "actual_prefix_completion_equation_Lean_checked": True,
        "actual_prefix_root_certificates_Lean_checked": True,
        "actual_forced_boundary_extension_Lean_checked": True,
        "forced_boundary_extension_requires_cutoff_ordering_premise": False,
        "dyadic_defect_bit_indices_and_exception_gaps_Lean_checked": True,
        "dyadic_reset_growth_paper_proved": True,
        "external_digit_change_theorem_Lean_checked": False,
        "bounded_L_implies_bounded_K_proved": False,
        "leaf_divergence_excluded": False,
        "absolute_H2_bound_proved": False,
        "official_H2_submission_performed": False,
        "automatic_69_branch_replay_performed_here": False,
    }
    (HERE / "verification.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "sources": len(sources),
                      "audited": len(audited), "new_audited": len(audited-previous)}), flush=True)


if __name__ == "__main__":
    main()
