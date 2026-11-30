"""Exact certificate for an abundant forest with compatible source roots.

This deliberately does not assert that the sources have no further factors,
that their stopping budgets match, or that the exact balance holds.
Only Python integer arithmetic is used; no third-party package is required.
"""

from fractions import Fraction
from math import gcd, lcm, prod
from pathlib import Path
import json

from rigidity_attack_probe import factor, SUPPORT


COVER = [
    ([487, 1999, 2917], 2, 141986871049, 5916119627),
    ([823, 1249, 2557], 2, 131420466949, 10951705579),
    ([1993, 2503, 2539], 6, 395804630656249, 16491859610677),
    ([5119], 8, 3999218749, 333268229),
]


def main():
    certificates = {}

    def certify_prime(n):
        if n in certificates:
            return
        if n == 2:
            certificates[n] = {"base_prime": 2}
            return
        assert n > 2
        fs = factor(n - 1)
        assert prod(q**v for q, v in fs.items()) == n - 1
        for q in fs:
            certify_prime(q)
        for witness in range(2, 1000):
            if pow(witness, n - 1, n) != 1:
                continue
            residues = {q: pow(witness, (n - 1) // q, n) for q in fs}
            if all(gcd(r - 1, n) == 1 for r in residues.values()):
                certificates[n] = {
                    "n_minus_one_factorization": fs,
                    "witness": witness,
                    "full_power_residue": 1,
                    "reduced_power_residues": residues,
                }
                return
        raise AssertionError(("No complete n-1 certificate found", n))

    P = (set(SUPPORT) - {4999}) | {5119} | {row[2] for row in COVER}
    for p in P:
        certify_prime(p)
    for children, t, p, d in COVER:
        assert p + 1 == 2 * 5**t * prod(children)
        assert pow(2, 4 * d, p) == 1
        for q in factor(4 * d):
            assert pow(2, (4 * d) // q, p) != 1

    parent = {}
    binary_charge = five_charge = 0
    F = Fraction(1)
    for p in sorted(P):
        assert p == 3 or p % 3 == 1
        fs = factor(p + 1)
        binary_charge += fs.get(2, 0)
        five_charge += fs.get(5, 0)
        for q, v in fs.items():
            if q in (2, 5):
                continue
            assert q in P and q < p and v == 1
            assert q not in parent
            parent[q] = p
        F *= Fraction(p + 1, p)
    roots = P - parent.keys()
    binary_roots = {397} | {row[2] for row in COVER}
    assert roots == binary_roots | {3}
    assert 3 not in parent
    core_parent = {7: 13, 13: 103, 19: 37, 37: 73,
                   31: 61, 79: 157, 157: 313, 199: 397}
    assert all(parent[q] == r for q, r in core_parent.items())
    assert F > 2
    assert F == Fraction(2**binary_charge * 5**five_charge, prod(roots))

    a = 2 * lcm(11, *(row[3] for row in COVER))
    e = 2727695701
    assert factor(e) == {e: 1}
    assert a % 4 == 2 and a % 3 and a % 5

    # Every included ordinary root is supplied by exactly one of the two
    # actual exponential sources, to exponent one. Every included nonroot
    # is supplied by neither source, and already has its unique parent.
    binary_source_intersection = {p for p in P if pow(2, a, p) == p - 1}
    five_source_intersection = {p for p in P if pow(5, e, p) == p - 1}
    assert binary_source_intersection == binary_roots
    assert five_source_intersection == {3}
    assert all(pow(2, a, p*p) != p*p - 1 for p in binary_roots)
    assert pow(5, e, 9) != 8
    # An explicit omitted source prime illustrates why this is not a complete
    # source closure: 29 -> 3 would collide with the five source's visit to 3.
    assert 29 not in P and pow(2, a, 29) == 28
    assert 29 + 1 == 2 * 3 * 5

    D = [5, 6, 7, 8, 10, 12, 13, 14, 16, 19,
         20, 22, 26, 28, 29, 31, 32, 34, 37, 38]
    R = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
         15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32]
    assert e >= 41 and e % 6 == 1 and e % 8 != 0
    assert all(e % (2*d) != d for d in D)
    assert all(e % q != 0 for q in [11497, 18013, 11071])
    assert a % 6 not in [3, 5] and a % 10 != 5 and a % 14 != 7
    assert all(a % 2**(r+1) != 2**r for r in R)

    # Explicitly record why these necessary conditions are not sufficient.
    assert binary_charge != a
    assert five_charge + 1 != e
    result = {
        "scope": "Abundant finite forest with source-compatible ordinary roots; not E",
        "support": sorted(P),
        "ordinary_parent_map": parent,
        "root_cover": [dict(children=c, five_exponent=t, prime=p,
                             order_of_two=4*d) for c, t, p, d in COVER],
        "a": a,
        "e": e,
        "binary_roots": sorted(binary_roots),
        "five_roots": [3],
        "all_H2_exponent_filters_checked": True,
        "ordinary_source_valuations_all_exactly_one_at_roots": True,
        "ordinary_sources_absent_at_all_included_nonroots": True,
        "all_forced_core_edges_preserved": True,
        "abundance_numerator": F.numerator,
        "abundance_denominator": F.denominator,
        "strict_excess_integer": F.numerator - 2*F.denominator,
        "binary_successor_charge": binary_charge,
        "five_successor_charge": five_charge,
        "complete_source_factorizations_claimed": False,
        "explicit_omitted_binary_source_prime": 29,
        "omitted_source_prime_would_cause_collision_at": 3,
        "exact_stopping_budgets_match": False,
        "full_exact_balance_solution_claimed": False,
        "complete_n_minus_one_prime_certificates": certificates,
    }
    path = Path(__file__).with_name("eligible_abundant_forest_result.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in
                      ("ordinary_parent_map", "complete_n_minus_one_prime_certificates")},
                     indent=2))
    print("All exact assertions passed.")


if __name__ == "__main__":
    main()
