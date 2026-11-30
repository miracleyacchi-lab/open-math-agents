"""Exact audit of a local-forest obstruction and source eligibility.

This is not a search for H2 solutions.  It checks a specified finite set by
complete trial division, integer products, and exact multiplicative orders.
No probabilistic primality test or floating-point predicate is used.
"""

from fractions import Fraction
import json
from math import prod
from pathlib import Path


SUPPORT = [
    3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313,
    397, 487, 499, 823, 997, 1249, 1279, 1459, 1993, 1999,
    2503, 2539, 2557, 2917, 4999,
]


def factor(n):
    assert n > 0
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def order(base, prime):
    assert factor(prime) == {prime: 1}
    assert base % prime
    result = prime - 1
    for q in factor(result):
        while result % q == 0 and pow(base, result // q, prime) == 1:
            result //= q
    assert pow(base, result, prime) == 1
    assert all(pow(base, result // q, prime) != 1 for q in factor(result))
    return result


def main():
    P = set(SUPPORT)
    assert len(P) == len(SUPPORT)
    parent = {}
    successors = {}
    H = T = 0
    F = Fraction(1)
    for p in SUPPORT:
        assert p not in (2, 5)
        assert factor(p) == {p: 1}
        assert p == 3 or p % 3 == 1
        fs = factor(p + 1)
        successors[p] = fs
        H += fs.get(2, 0)
        T += fs.get(5, 0)
        for q, multiplicity in fs.items():
            if q in (2, 5):
                continue
            assert multiplicity == 1
            assert q in P and q < p
            assert q not in parent
            parent[q] = p
        F *= Fraction(p + 1, p)
    assert 3 not in parent
    assert F > 2
    roots = sorted(P - parent.keys())
    assert F == Fraction(2**H * 5**T, prod(roots))

    # A legitimate five-source root whose whole individual closure avoids 3.
    # This checks a necessary local configuration, not the complete source.
    assert factor(1549) == {1549: 1}
    assert factor(31) == {31: 1}
    assert factor(1549 + 1) == {2: 1, 5: 2, 31: 1}
    assert factor(31 + 1) == {2: 5}
    assert order(5, 1549) == 86
    assert pow(5, 43, 1549) == 1548

    # Stronger counterexample: the individual source root respects every
    # original H2 filter on e and every edge of the independently forced core.
    large_root, large_e = 16366174207, 2727695701
    core = {3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157,
            199, 313, 397, 499}
    forced_parent = {7: 13, 13: 103, 19: 37, 37: 73,
                     31: 61, 79: 157, 157: 313, 199: 397}
    large_closure = {31, 61, 1951, large_root}
    assert factor(large_root) == {large_root: 1}
    assert factor(large_e) == {large_e: 1}
    assert large_root + 1 == 2**23 * 1951
    assert 1951 + 1 == 2**5 * 61
    assert large_root - 1 == 6 * large_e
    assert order(5, large_root) == 2 * large_e
    assert pow(5, large_e, large_root) == large_root - 1
    combined_parent = {}
    for p in sorted(core | large_closure):
        assert factor(p) == {p: 1}
        assert p == 3 or p % 3 == 1
        for q, multiplicity in factor(p + 1).items():
            if q in (2, 5):
                continue
            assert multiplicity == 1 and q in core | large_closure
            assert q not in combined_parent
            combined_parent[q] = p
    assert 3 not in combined_parent
    assert all(combined_parent[q] == r for q, r in forced_parent.items())
    excluded_half_residues = [5, 6, 7, 8, 10, 12, 13, 14, 16, 19,
                              20, 22, 26, 28, 29, 31, 32, 34, 37, 38]
    excluded_divisors = [11497, 18013, 11071]
    assert large_e >= 41 and large_e % 6 == 1 and large_e % 8 != 0
    assert all(large_e % (2 * d) != d for d in excluded_half_residues)
    assert all(large_e % d != 0 for d in excluded_divisors)

    source_types = []
    for p in SUPPORT:
        o2, o5 = order(2, p), order(5, p)
        source_types.append({
            "prime": p,
            "order_of_two": o2,
            "order_of_five": o5,
            "binary_root_possible_when_a_is_2_mod_4": o2 % 8 == 4,
            "five_root_passes_odd_exponent_prime_divisor_filter":
                o5 % 4 == 2 and all(q % 6 == 1 for q in factor(o5 // 2)),
        })

    result = {
        "scope": "Specified finite ordinary forest; not an exact-balance solution",
        "support": SUPPORT,
        "cardinality": len(P),
        "all_primes_checked_by_complete_trial_division": True,
        "ordinary_successor_multiplicities_all_one": True,
        "all_ordinary_children_present": True,
        "three_parentless": True,
        "all_other_vertices_one_mod_three": True,
        "successor_factorizations": successors,
        "roots": roots,
        "binary_charge": H,
        "five_charge": T,
        "abundance_numerator": F.numerator,
        "abundance_denominator": F.denominator,
        "strict_excess_integer": F.numerator - 2 * F.denominator,
        "source_type_checks": source_types,
        "five_source_root_counterexample": {
            "prime": 1549,
            "exponent": 43,
            "closure": [31, 1549],
            "order_of_five": 86,
            "five_to_exponent_mod_prime": 1548,
            "is_full_exact_balance_solution": False,
        },
        "core_compatible_root_passing_all_e_filters": {
            "prime": large_root,
            "exponent_prime": large_e,
            "closure": sorted(large_closure),
            "core_union": sorted(core | large_closure),
            "all_core_union_primes_checked_by_complete_trial_division": True,
            "exponent_checked_by_complete_trial_division": True,
            "core_union_ordinary_parent_map": combined_parent,
            "order_of_five": 2 * large_e,
            "five_to_exponent_mod_prime": large_root - 1,
            "half_residue_filter_remainders": {
                d: large_e % (2 * d) for d in excluded_half_residues},
            "large_divisor_filter_remainders": {
                d: large_e % d for d in excluded_divisors},
            "all_original_H2_exponent_e_filters_verified": True,
            "is_full_exact_balance_solution": False,
        },
    }
    out = Path(__file__).with_name("rigidity_attack_probe_result.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in
                      ("successor_factorizations", "source_type_checks")}, indent=2))


if __name__ == "__main__":
    main()
