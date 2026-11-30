#!/usr/bin/env python3
"""Small independent arithmetic audit of the automatic 68-prime prefix.

This does not rerun the 77-branch search. It verifies the 52 root-label
obstructions and their conditional source consequences from the given
68-prime subset. Standard library only; no floating-point decisions.
"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
import json

S = {
    3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,
    823,997,1249,1279,1459,1951,1993,1999,2503,2539,2557,
    2917,4999,5077,5113,5119,8191,12703,12799,15607,15991,
    16381,20023,20479,31249,31981,49999,51199,62497,65839,
    79999,81919,102259,102397,131071,160183,199999,204793,
    327619,409579,524287,635149,639949,655351,1249939,1249999,
    1310719,2499949,3276799,3291949,4095199,4194271,
}

# Quoted dependency from the previously verified phase4 Graham certificate.
# This script compares its exact rational value; it does not rerun that search.
PRIOR_NO_103_UPPER = F(
    297224474254998812536513591378652697967067202751379675513573462504971828035431458675272589452707777311686569869106431898551320576,
    149747727171841738403915457094773267198630595335998447746593300126560214253660991694762800423472270949787343852221965789794921875)
PRIOR_CERTIFICATE_SHA256 = "1e614496b1ed37e2a43501f0dce703f7511081aab64a92fe50fea144412de26a"


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    d, out = 2, {}
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def order(base, q):
    assert prime(q) and q not in (2, 5)
    n = q - 1
    for p in factor(n):
        while n % p == 0 and pow(base, n // p, q) == 1:
            n //= p
    assert pow(base, n, q) == 1
    tests = {p: pow(base, n // p, q) for p in factor(n)}
    assert all(value != 1 for value in tests.values())
    return n, tests


def ratio(q):
    return {"numerator": q.numerator, "denominator": q.denominator}


def main():
    assert len(S) == 68 and all(prime(p) for p in S)
    assert all(p == 3 or p % 6 == 1 for p in S)
    factors = {p: factor(p + 1) for p in S}
    owners = {}
    for p in sorted(S):
        for q, v in factors[p].items():
            if q in (2, 5):
                continue
            assert v == 1 and q in S and q not in owners
            owners[q] = p
    # Odd e supplies 3 directly from 5^e+1.
    assert 3 not in owners
    frontier = sorted(S - owners.keys() - {3})
    assert len(frontier) == 26 and min(frontier) == 1249
    B = prod(F(p + 1, p) for p in S)
    assert B < 2
    adaptive = B / (2 - B)
    L = adaptive.numerator // adaptive.denominator
    assert L == 227903678 and max(S) < L
    A = sum(factors[p].get(2, 0) for p in S)
    E = 1 + sum(factors[p].get(5, 0) for p in S)

    rows = []
    for q in frontier:
        for base in (2, 5):
            o, tests = order(base, q)
            row = {"q": q, "base": base, "order": o,
                   "q_minus_one_factorization": factor(q - 1),
                   "order_factorization": factor(o),
                   "order_minimality_tests": tests,
                   "base_pow_order_mod_q": pow(base, o, q)}
            modulus, residue = (8, 4) if base == 2 else (4, 2)
            if o % modulus != residue:
                row.update(reason="wrong_order_layer",
                           required_order_modulus=modulus,
                           required_order_residue=residue)
            else:
                d = o // 2
                assert pow(base, d, q) == q - 1
                row["half_order"] = d
                row["base_pow_half_order_mod_q"] = q - 1
                witness = next((r for r in (7, 13)
                                if r in owners and pow(base, d, r) == r - 1), None)
                if witness is not None:
                    row.update(reason="owned_source_collision", witness=witness,
                               existing_parent=owners[witness],
                               witness_power_residue=pow(base, d, witness),
                               existing_parent_plus_one_factorization=factors[owners[witness]])
                    assert (owners[witness] + 1) % witness == 0
                else:
                    witness = next((r for r in (23, 29)
                                    if pow(base, d, r) == r - 1), None)
                    assert witness is not None and prime(witness)
                    assert witness % 3 == 2 and (witness + 1) % 3 == 0
                    row.update(reason="bad_prime_duplicates_source_3",
                               witness=witness, collision_prime=3,
                               witness_power_residue=pow(base, d, witness),
                               witness_plus_one_factorization=factor(witness + 1))
            rows.append(row)
    counts = dict(Counter(r["reason"] for r in rows))
    assert counts == {
        "wrong_order_layer": 38,
        "owned_source_collision": 12,
        "bad_prime_duplicates_source_3": 2,
    }
    # The non-order witnesses depend only on 103 -> 13 -> 7, not
    # on the entire 68-prime set or on its earlier mandatory-core claim.
    assert owners[13] == 103 and owners[7] == 13
    assert all(row.get("existing_parent") in (None, 13, 103) for row in rows)
    R0 = F(2**15, 2**14 + 1) * F(5**41, 5**41 + 1)
    assert PRIOR_NO_103_UPPER < R0
    out = {
        "ok": True,
        "scope": {
            "exact_balance": True,
            "odd_e": True,
            "e_at_least_41": True,
            "a_mod_4": 2,
            "additional_conditional_assumption": "the explicit 68-prime set S is a subset of P",
            "S_mandatory_for_all_H2_proved": False,
        },
        "prefix": sorted(S),
        "prefix_cardinality": 68,
        "primality_method": "complete trial division through isqrt(q), independently for all listed primes",
        "primality_trial_bounds": {str(q): isqrt(q) for q in sorted(S | {23, 29})},
        "successor_owners": {str(q): p for q, p in sorted(owners.items())},
        "frontier": frontier,
        "frontier_cardinality": 26,
        "prefix_product": ratio(B),
        "adaptive_ratio": ratio(adaptive),
        "derived_exact_prefix_cutoff": L,
        "prefix_two_weight": A,
        "prefix_five_weight_plus_source_c1": E,
        "root_label_obstructions": rows,
        "obstruction_counts": counts,
        "source_conclusions": {
            "every_frontier_prime_has_unique_parent_outside_S": True,
            "all_those_parents_exceed": L,
            "number_of_parent_incidences": 26,
            "twenty_six_distinct_parents_proved": False,
            "ordinary_binary_source_roots_at_most_cutoff": [],
            "ordinary_five_source_roots_at_most_cutoff": [3],
            "ordinary_binary_part_of_source_is_cutoff_rough": True,
            "five_source_divided_by_6_is_cutoff_rough": True,
        },
        "root_obstruction_scope_without_68_subset": {
            "hypotheses": "ExactBalance; a=2 mod4; e positive odd; 103 in P",
            "conclusion": "none of the 26 listed primes divides either source",
            "requires_1951_in_P": False,
            "requires_33_or_68_prime_subset": False,
            "ordinary_parent_13_of_7_and_103_of_13_come_from_closure": True,
        },
        "odd_H2_scope_upgrade": {
            "uses_previously_verified_phase4_no_bad_forcing_of_103": True,
            "prior_upper_without_103": ratio(PRIOR_NO_103_UPPER),
            "comparison_R_14_41": ratio(R0),
            "prior_certificate_sha256": PRIOR_CERTIFICATE_SHA256,
            "prior_Graham_search_replayed_in_this_script": False,
            "all_even_e_cases_covered": False,
        },
        "input_source": {
            "commit": "57ba9bbcc24498217344e696e736e2f8b2ebafeb",
            "path": "diagnostics/erdos1052_disjoint_frontier_20261130.py",
            "git_blob": "a6cb569e6a4c7a77f6e1899bde523ef7c6aa09ff",
            "sha256": "f30e615d02751b32227bf21a898d27b2b53eee62de620c24d4ef807928f7d1d9",
        },
        "full_77_or_69_branch_search_rerun": False,
        "lean_checked": False,
        "original_H2_proved": False,
    }
    output = Path(__file__).with_suffix(".json")
    output.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({"ok": True, "frontier": frontier,
                      "root_label_obstructions": counts,
                      "derived_cutoff": L, "two_weight": A, "five_weight_plus_c1": E,
                      "original_H2_proved": False}, indent=2))


if __name__ == "__main__":
    main()
