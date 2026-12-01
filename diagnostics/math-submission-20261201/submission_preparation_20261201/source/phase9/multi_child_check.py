#!/usr/bin/env python3
"""Exact constants and limited controls for MULTI_CHILD_GRAHAM.md.

The universal algebra and finite-forest cardinalities are proved in Lean.
This independent standard-library checker certifies the displayed rational
thresholds and examples. No finite computation here proves ExactBalance.
"""
from fractions import Fraction as Q
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import json


def rat(x):
    x = Q(x)
    return {"numerator": x.numerator, "denominator": x.denominator}


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def max_count(cap, target, factor):
    assert 0 < factor < 1 and target <= cap
    n = 0
    while cap * factor ** (n + 1) >= target:
        n += 1
    assert cap * factor ** n >= target
    assert cap * factor ** (n + 1) < target
    return n


def distinct_prime_count(cap, target, primes):
    """Largest possible count using the largest available primes first."""
    current = cap
    n = 0
    for p in sorted(primes, reverse=True):
        nxt = current * Q(p - 1, p)
        if nxt < target:
            break
        current = nxt
        n += 1
    assert current >= target
    return n


def star(children, multiplier=2):
    """A complete prime forest, without any claim about either source."""
    assert len(set(children)) == len(children) and len(children) >= 2
    assert all(is_prime(q) and q not in (2, 5) for q in children)
    for q in children:
        m = q + 1
        while m % 2 == 0:
            m //= 2
        while m % 5 == 0:
            m //= 5
        assert m == 1  # every displayed child really is a smooth leaf
    whole = prod(children)
    predecessor_product = prod(q - 1 for q in children)
    p = multiplier * whole - 1
    assert is_prime(p) and p not in (2, 5)
    assert p > max(children)
    rho = Q(multiplier * predecessor_product, p - 1)
    selected = max(children)
    extra = [q for q in children if q != selected]
    A = multiplier * prod(extra)
    theta = Q(A * (selected - 1), A * selected - 2)
    charged = [p] + extra
    assert len(charged) == len(children)
    assert len(set(charged)) == len(charged)
    extra_factor = prod((Q(q - 1, q) for q in extra), start=Q(1))
    assert rho == extra_factor * theta
    assert 0 < rho < extra_factor < 1
    assert Q(2, 3 * selected - 1) <= 1 - theta
    assert Q(1, min(children)) < 1 - rho
    assert rho == Q(predecessor_product, whole - 1)  # M=2 sharpness
    leaf_cap = prod((Q(q + 1, q - 1) for q in children), start=Q(1))
    F = prod((Q(q + 1, q) for q in [p] + children), start=Q(1))
    charge_factor = prod((Q(q - 1, q) for q in charged), start=Q(1))
    assert F == leaf_cap * charge_factor * theta
    return {
        "scope": "complete finite prime forest; NOT an ExactBalance solution",
        "root": p,
        "children": children,
        "selected_child": selected,
        "rho": rat(rho),
        "linear_defect": rat(1 - rho),
        "sum_extra_reciprocals": rat(sum((Q(1, q) for q in extra), Q(0))),
        "theta": rat(theta),
        "charged_vertices": charged,
        "leaf_count": len(children),
        "branch_count": 1,
        "branch_excess": len(children) - 1,
        "Euler_product": rat(F),
        "primality_method": "complete trial division through integer square root",
    }


def integer_star_controls():
    exponents = [5]
    while len(exponents) < 3:
        exponents.append(4 * prod(exponents) + 1)
    assert exponents == [5, 21, 421]
    assert all(gcd(x, y) == 1 for i, x in enumerate(exponents) for y in exponents[:i])
    leaves = [2 ** m - 1 for m in exponents]
    assert leaves[1] == 7 ** 2 * 127 * 337  # explicit primality failure
    result = []
    for n in (1, 2, 3):
        ls = leaves[:n]
        whole = prod(ls)
        p = 2 * whole - 1
        rho = Q(2 * prod(x - 1 for x in ls), p - 1)
        correction = Q(p - 1, p) * rho
        leaf_factor = prod((Q(x - 1, x) for x in ls), start=Q(1))
        assert correction == leaf_factor / (1 - Q(1, 2 * whole))
        assert Q(7, 8) < correction < 1
        assert all(gcd(x, y) == 1 for i, x in enumerate(ls) for y in ls[:i])
        result.append({
            "leaf_count": n,
            "leaf_exponents": exponents[:n],
            "root": p,
            "total_root_internal_correction": rat(correction),
            "correction_strictly_greater_than": rat(Q(7, 8)),
        })
    return {
        "scope": "integer-label relaxation only; primality fails already at exponent 21",
        "uniform_paper_log_loss_bound": rat(Q(1, 8)),
        "all_n_formula": "m_1=5; m_(i+1)=1+4*product_(j<=i)m_j; leaves=2^m_i-1; root=2*product(leaves)-1",
        "finite_controls": result,
    }


def main():
    pure = Q(4, 3) * Q(16, 15) * Q(64, 63) / (1 - Q(1, 3072))
    mixed_sum = Q(2, 3) * Q(5, 24) + Q(4, 3) * Q(1, 24)
    assert mixed_sum == Q(7, 36)
    mixed = Q(10, 9) / (1 - (mixed_sum - Q(1, 10) - Q(1, 25)))
    cap = 2 * pure * mixed
    assert cap == Q(1677721600, 493936569)
    target = Q(2 ** 15, 2 ** 14 + 1) * Q(5 ** 41, 5 ** 41 + 1)
    log_budget = Q(53, 100)
    taylor = sum((log_budget ** j / factorial(j) for j in range(10)), Q(0))
    assert cap / target < taylor

    thresholds = []
    for B in (7, 10, 30, 100, 1000):
        factors = {
            "charged_vertices_at_most_B": Q(B - 1, B),
            "residual_branches_all_children_at_most_B": Q(3 * B - 3, 3 * B - 1),
            "residual_unary_reset_without_five": Q(2 * B - 2, 2 * B - 1),
            "residual_unary_with_five": Q(5 * B - 5, 5 * B - 1),
        }
        primes = [p for p in range(3, B + 1) if p != 5 and is_prime(p)]
        thresholds.append({
            "cutoff": B,
            "individual_factor_count_bounds": {
                key: max_count(cap, target, f) for key, f in factors.items()},
            "available_ordinary_primes": len(primes),
            "charged_count_using_distinct_primes": distinct_prime_count(cap, target, primes),
            "additional_charged_count_if_3_is_charged": distinct_prime_count(
                cap * Q(2, 3), target, [p for p in primes if p != 3]),
        })

    forbidden = []
    for qs in ([3, 7], [3, 13, 19], [3, 13, 31, 61], [3, 13, 31, 79]):
        bound = cap * prod((Q(q - 1, q) for q in qs), start=Q(1))
        assert all(is_prime(q) for q in qs)
        assert bound < target
        forbidden.append({"charged_subset": qs, "Euler_product_upper": rat(bound)})
    surviving_control = [3, 19, 31, 61, 79]
    surviving_bound = cap * prod((Q(q - 1, q) for q in surviving_control), start=Q(1))
    assert target < surviving_bound

    stars = [star([3, 7]), star([3, 7, 31]), star([8191, 131071])]
    assert stars[1]["root"] == 1301
    assert Q(29, 65) < Q(10, 21)  # delta is NOT the additive log-loss charge
    assert stars[1]["linear_defect"] == rat(Q(29, 65))
    assert stars[1]["sum_extra_reciprocals"] == rat(Q(10, 21))

    result = {
        "status": "EXACT_MULTI_CHILD_CONSTANTS_AND_SCOPED_CONTROLS_ACCEPTED",
        "leaf_potential_cap_reused_from_PR44_phase4": rat(cap),
        "H2_target_floor_a14_e41": rat(target),
        "total_log_loss_strict_upper": rat(log_budget),
        "critical_frontier_reciprocal_sum_strict_upper": rat(2 * log_budget),
        "cutoff_thresholds": thresholds,
        "forbidden_charged_subsets": forbidden,
        "nonexcluded_charged_subset_control": {
            "set": surviving_control, "envelope": rat(surviving_bound),
            "scope": "passes this upper bound only, not an existence certificate"},
        "complete_prime_forest_controls": stars,
        "integer_relaxation": integer_star_controls(),
        "scope": {
            "universal_algebra_Lean": "MultiChildGraham.lean",
            "forest_counts_Lean": "ForestCharges.lean",
            "global_log_and_threshold_application": "paper proof",
            "unbounded_ExactBalance_family_constructed": False,
            "absolute_H2_bound_proved": False,
        },
    }
    out = Path(__file__).with_name("multi_child_certificates.json")
    out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": result["status"],
        "thresholds": thresholds,
        "prime_forest_roots": [x["root"] for x in stars],
        "linear_defect_counterexample": {"delta": rat(Q(29, 65)), "claimed_sum": rat(Q(10, 21))},
        "certificate": out.name,
    }, indent=2))


if __name__ == "__main__":
    main()
