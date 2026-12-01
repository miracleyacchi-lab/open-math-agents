#!/usr/bin/env python3
"""Extract exact selected old declarations; verify hashes without rerunning Lean."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "source" / "phase9"

# The Markdown catalogue supplies mathematical interpretation and scope limits.
# This companion preserves exact source spelling, namespace, and verification data.
GROUPS = [
    ("source_five_cap", "Absolute five-adic source cap", {
        "SourceFiveCap": ["not_125_dvd_source", "five_source_exponent_le_two"],
        "FiveSourceBound": ["source_41_101_collision", "not_dvd_125_of_balance",
                            "source_factorization_five_le_two", "source_padicValNat_five_le_two"],
    }),
    ("two_binary_leaves", "Exact classification of binary sources with at most two leaves", {
        "TwoLeafClassification": ["two_leaf_classification"],
        "BinarySourceWitnesses": ["exists_two_leaf_source_iff"],
    }),
    ("actual_leaf_lower_bounds", "Actual forest and exponent lower bounds", {
        "H2BinaryLeaves": ["three_le_binary_leaves", "H2_three_le_binary_leaves"],
        "ExactFiveForest": ["two_le_five_leaves", "total_leaves_eq_binary_add_five",
                            "five_le_total_leaves", "H2_five_le_total_leaves"],
        "SmallBinaryLowerBound": ["fourteen_le_binary_exponent",
                                   "upstream_H2_fourteen_le_binary_exponent"],
        "UnitaryNormalization": ["upstream_H2_three_le_binary_leaves",
                                  "upstream_H2_two_le_five_leaves",
                                  "upstream_H2_five_le_total_leaves"],
    }),
    ("five_divisor_count", "Odd-part divisor count and five-source leaves", {
        "FiveDivisorCount": ["odd_divisor_count_le_five_roots",
                             "odd_divisor_count_le_five_leaves",
                             "odd_part_divisor_count_le_five_roots",
                             "odd_part_divisor_count_le_five_leaves",
                             "three_add_odd_part_divisor_count_le_total_leaves"],
        "FiveLeafResidual": ["prime_odd_part_of_five_leaves_le_two",
                             "three_le_five_leaves_of_composite_odd_part",
                             "six_le_total_leaves_of_composite_odd_part"],
    }),
    ("complete_five_quotient", "Complete five-source quotient and pure-chain obstructions", {
        "CompletePureFiveObstruction": ["no_pure_equation"],
        "CompleteQuotientPureObstruction": ["no_complete_quotient_pure_tail"],
        "PureForestQuotientObstruction": ["pure_component_normal_form",
                                          "actual_complete_quotient_not_pure"],
        "MultiplierTwoSourceObstruction": ["actual_complete_quotient_has_non_two_edge"],
    }),
    ("finite_explicit_bound", "Finite Cunningham obstruction and explicit complexity bound", {
        "FiniteCunninghamSegments": ["finite_prime_segment_length_le",
                                     "finite_prime_segment_endpoint_le"],
        "ExactExplicitBound": ["critical_interval_of_large_exponent", "explicit_max_bound",
                               "complexity_escape_of_large_exponent"],
        "ExactForestCutoff": ["criticalVertices_card_le"],
        "UpstreamExplicitBound": ["upstream_bounded_complexity_exponents",
                                  "upstream_complexity_escape"],
    }),
    ("uniform_tail", "Actual reciprocal, abundance, and high-child tails", {
        "ForestReciprocalTail": ["reciprocal_tail_le_of_leaves_le"],
        "ActualSmoothTail": ["reciprocal_tail_le_uniform_dyadic",
                             "abundance_tail_le_uniform_dyadic"],
        "GrahamPenaltyTail": ["high_child_defect_sum_le_uniform_dyadic"],
        "SmoothTailModulus": ["reciprocal_tail_explicit_modulus",
                              "high_child_defect_explicit_modulus"],
        "PrefixResolution": ["abundance_tail_explicit_modulus"],
        "UniformTailExclusion": ["uniform_prefix_mass"],
    }),
    ("prefix_roots", "Reduced prefix denominator, completion equation, and forced extension", {
        "ExactPrefixRootProduct": ["prefix_ratio_eq_root_quotient",
                                   "prefix_smooth_coprime_root_product"],
        "ExactPrefixCompletion": ["prefix_completion_equation"],
        "PrefixRootCertificates": ["prefix_integer_root_gap", "prefix_uniform_five_root_gap",
                                   "uniform_prefix_root_mass", "uniform_prefix_root_mass_both"],
        "PrefixResolution": ["source_exponents_lt_resolution_of_prefix_contained",
                             "forced_boundary_extension"],
    }),
    ("penalty", "Exact unary and branch penalties, including all extra-child aggregation", {
        "ForestCharges": ["sum_extra_children_add_card_roots", "extraChildren_card",
                          "chargedVertices_card", "cutVertices_card"],
        "GrahamPenalties": ["unary_defect_eq", "unary_reset_penalty", "unary_five_penalty",
                            "general_branch_penalty", "branch_penalty_gt_reciprocal",
                            "leaf_defect_negative"],
        "MultiChildGraham": ["rho_split_finset", "rho_lt_unselected_product"],
        "BranchDefectAggregation": ["all_extra_children_defect_bound",
                                    "cutoff_branch_defect_bound",
                                    "rational_cutoff_branch_defect_bound"],
        "UnarySegmentLoss": ["unary_segment_sum_le", "unary_segment_product_defect_lt"],
    }),
    ("binary_digits", "Exact dyadic intercept digits and reset gaps", {
        "DyadicChainDigits": ["path_binary_defect", "defect_bitIndices",
                              "exceptions_eq_defect_gaps"],
    }),
    ("intercepts_nondegeneracy", "Intercept arithmetic and elementary nondegeneracy", {
        "DoublingSignedSums": ["signed_subsum_ne_zero"],
        "InterceptSupport": ["four_pow_exception_le_intercept", "quotient_four_term_identity",
                             "quotient_four_term_nondegenerate"],
        "InterceptPrimeCap": ["intercept_divisor_le_five_cap"],
        "InterceptSourceArithmetic": ["component_five_budget_strict",
                                      "intercept_five_valuation_identity",
                                      "first_reset_intercept_two_valuation",
                                      "control_exactData",
                                      "actual_internal_intercept_control"],
    }),
    ("conditional_analytic_cores", "Positive exponential rigidity cores, without formalized ESS", {
        "PositiveMonomialRigidity": ["continuous_positive_of_nonzero",
                                     "factors_positive_of_nonzero_product",
                                     "positive_difference_slopes_equal",
                                     "positive_unary_difference_is_monomial",
                                     "source_monomial_slopes_zero", "zero_sum_block_preserved"],
        "TriangularPositiveCore": ["positive_everywhere_of_nonnegative_boundary",
                                   "positive_monomial_minus_sum_slopes",
                                   "positive_monomial_minus_sum_is_monomial"],
    }),
    ("source_support_uniqueness", "Fixed source exponents determine actual support", {
        "SourceSupportUniqueness": ["mem_iff_complete_source_reach", "support_unique",
                                    "binary_component_source_unique", "five_component_source_unique"],
    }),
]


def namespace_at(text: str, position: int) -> str:
    stack: list[tuple[str, str]] = []
    for line in text[:position].splitlines():
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            stack.append(("namespace", m.group(1)))
            continue
        m = re.match(r"^(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$", line)
        if m:
            stack.append(("section", m.group(1) or ""))
            continue
        if re.match(r"^end(?:\s+\S+)?\s*$", line):
            if not stack:
                raise ValueError(f"Unbalanced namespace before {position}")
            stack.pop()
    return ".".join(name for kind, name in stack if kind == "namespace")


def signature(text: str, name: str) -> tuple[str, str]:
    matches = list(re.finditer(r"(?m)^theorem\s+" + re.escape(name) + r"\b", text))
    if len(matches) != 1:
        raise ValueError(f"Expected one theorem {name}, found {len(matches)}")
    match = matches[0]
    rest = text[match.start():]
    # Do not let the delimiter search enter the next declaration.
    next_decl = re.search(r"(?m)^(?:theorem|private theorem|def|noncomputable def|namespace|end|#print)\b",
                          rest[len(match.group()):])
    if next_decl:
        rest = rest[:len(match.group()) + next_decl.start()]
    marker = re.search(r":=\s*by\b", rest)
    if marker is None:
        marker = re.search(r":=", rest)
    if marker is None:
        raise ValueError(f"Cannot find proof delimiter for {name}")
    ns = namespace_at(text, match.start())
    return f"{ns}.{name}" if ns else name, rest[:marker.start()].rstrip()


def main() -> None:
    verified = json.loads((SOURCE / "verification.json").read_text())
    hashes = verified["lean_source_sha256"]
    if len(hashes) != 66:
        raise ValueError("Expected the recovered historical 66-module manifest")
    for filename, expected in hashes.items():
        actual = hashlib.sha256((SOURCE / filename).read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"Historical source mismatch: {filename}")
    checks = {item["file"]: item for item in verified["lean_checks"]}
    if any(checks[name]["exit_code"] != 0 for name in hashes):
        raise ValueError("Historical manifest contains a failed module")
    audits: dict[str, set[str]] = {}
    for row in verified["axiom_reports"]:
        audits.setdefault(row["theorem"], set()).update(row["axioms"])
    data = {
        "catalogue_kind": "exact selected theorem source catalogue",
        "source_directory": "source/phase9",
        "historical_verification": "source/phase9/verification.json",
        "historical_status": verified["status"],
        "lean_version": verified["lean_version"],
        "mathlib_commit": verified["mathlib_commit"],
        "historical_module_count": len(hashes),
        "historical_axiom_report_count": len(verified["axiom_reports"]),
        "historical_unique_audited_declarations": verified["unique_audited_declarations"],
        "all_historical_source_hashes_match_recovered_files": True,
        "recompiled_phase9_in_this_catalogue_step": False,
        "source_modified": False,
        "official_ci_acceptance_claimed": False,
        "signature_note": "Exact source headers; inherited variable/open declarations are provided per file. This is not a new elaborator printout.",
        "external_theorems_not_formalized": [
            "Evertse–Schlickewei–Schmidt S-unit finiteness theorem",
            "Full fixed-support or triangular-intercept forest finiteness argument",
            "External two-base digit-change theorem",
        ],
        "unproved_structural_conclusions": [
            "Bounded leaves imply bounded exceptional internal vertices",
            "Unconditional bound on all leaves",
            "Absolute H2 exponent bound",
        ],
        "fresh_five_source_check": "verification/five_source_recheck/20261201T021851Z/verification.json",
        "files": {}, "groups": [],
    }
    count = 0
    for ident, title, modules in GROUPS:
        group = {"id": ident, "title": title, "theorems": []}
        for module, names in modules.items():
            filename = module + ".lean"
            text = (SOURCE / filename).read_text()
            data["files"][filename] = {
                "source_path": "source/phase9/" + filename,
                "sha256": hashes[filename],
                "historical_compilation": checks[filename],
                "imports": re.findall(r"(?m)^import\s+(.+)$", text),
                "variable_declarations": re.findall(r"(?m)^variable[^\n]*(?:\n[ \t]+[^\n]+)*", text),
                "open_declarations": re.findall(r"(?m)^open[^\n]*", text),
            }
            for name in names:
                fqname, header = signature(text, name)
                axioms = sorted(audits[fqname]) if fqname in audits else None
                if axioms is not None and set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
                    raise ValueError(f"Unexpected historical axiom for {fqname}")
                group["theorems"].append({
                    "name": fqname, "file": filename, "exact_source_signature": header,
                    "historical_individual_axiom_report_found": axioms is not None,
                    "historical_axioms": axioms,
                })
                count += 1
        data["groups"].append(group)
    data["selected_theorem_count"] = count
    data["selected_source_file_count"] = len(data["files"])
    data["selected_individually_audited_count"] = sum(
        item["historical_individual_axiom_report_found"]
        for group in data["groups"] for item in group["theorems"])
    target = HERE / "OLD_LEAN_THEOREM_CATALOGUE.json"
    target.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    print(f"Wrote {target}: {count} exact theorem headers, {len(data['files'])} files")
    print(f"Historical SHA256 verified for all {len(hashes)} modules; no Lean build run")


if __name__ == "__main__":
    main()
