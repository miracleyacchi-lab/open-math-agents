#!/usr/bin/env python3
"""Exact rational constants for the Graham penalty report.

Universal local inequalities are Lean-checked in GrahamPenalties.lean.
This file certifies all numerical comparisons used in GRAHAM_PENALTIES.md.
It does not infer an absolute exponent bound or L5 >= 3.
"""
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path


def pair(x):
    return {"numerator": x.numerator, "denominator": x.denominator}


def main():
    pure = Q(4, 3)*Q(16, 15)*Q(64, 63)/(1-Q(1, 3072))
    assert 2**11-1 == 23*89
    mixed_sum = Q(2, 3)*Q(5, 24)+Q(4, 3)*Q(1, 24)
    assert mixed_sum == Q(7, 36)
    remainder = mixed_sum-Q(1, 10)-Q(1, 25)
    assert remainder == Q(49, 900)
    mixed = Q(10, 9)/(1-remainder)
    assert pure == Q(4194304, 2902095)
    assert mixed == Q(1000, 851)
    cap = 2*pure*mixed
    assert cap == Q(1677721600, 493936569)
    target = Q(2**15, 2**14+1)*Q(5**41, 5**41+1)
    assert target > Q(1999, 1000)
    # exp(53/100) strictly exceeds this positive Taylor polynomial.
    log_upper = Q(53, 100)
    taylor_lower = sum((log_upper**i/Q(factorial(i)) for i in range(10)), Q(0))
    assert cap/target < taylor_lower

    # These are ceilings for the entire forest product, not local F(T).
    factors = {
        "root3_and_root7": Q(2, 3)*Q(6, 7),
        "root3_and_branch_with_child7": Q(2, 3)*Q(6, 7),
        "root3_and_five_internal_with_child7": Q(2, 3)*Q(15, 17),
        "root3_and_unary_multiplier_at_least32_with_child7":
            Q(2, 3)*Q(32*6, 32*7-2),
    }
    caps = {name: cap*f for name, f in factors.items()}
    for x in caps.values():
        assert x < target
    assert caps["root3_and_five_internal_with_child7"] == Q(16777216000, 8396921673)
    assert 4*7-1 == 3**3
    assert 8*7-1 == 5*11
    assert 16*7-1 == 3*37
    assert 2*7-1 == 13

    count_bounds = []
    for B in (7, 10, 100):
        fs = {
            "roots_plus_branch_vertices": Q(B-1, B),
            "unary_resets_without_five": Q(2*B-2, 2*B-1),
            "unary_vertices_with_five": Q(5*B-5, 5*B-1),
        }
        bounds = {}
        for name, f in fs.items():
            n = 0
            while cap*f**(n+1) >= target:
                n += 1
            assert cap*f**(n+1) < target
            bounds[name] = n
        count_bounds.append({"cutoff": B, "upper_counts": bounds})

    result = {
        "status": "EXACT_RATIONAL_PENALTY_CONSTANTS_ACCEPTED",
        "leaf_potential_cap": pair(cap),
        "H2_target_floor": pair(target),
        "log_penalty_budget_strict_upper": pair(log_upper),
        "exp_lower_Taylor_polynomial": pair(taylor_lower),
        "root3_forced_parent13_caps": {k: pair(v) for k, v in caps.items()},
        "cutoff_count_bounds": count_bounds,
        "scope": "constants only; universal local proofs are in GrahamPenalties.lean",
        "L5_ge_three_proved": False,
        "absolute_H2_bound_proved": False,
    }
    Path(__file__).with_name("penalty_certificates.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
