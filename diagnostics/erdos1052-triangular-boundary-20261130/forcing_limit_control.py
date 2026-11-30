#!/usr/bin/env python3
"""Independent exact control: the relaxed forest hypotheses allow F near 2."""
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import json


SUPPORT = [
    3, 7, 11, 19, 31, 37, 73, 79, 109, 127, 157, 199, 223, 313,
    397, 499, 619, 997, 1249, 1279, 1459, 1993, 1999, 2539, 2557,
    4951, 4999, 5077, 5113, 5119, 8191, 12703, 12799, 15991,
    16381, 17839, 20479, 21799, 24979, 31249, 31981, 35677,
    39607, 40903, 49957, 49999, 51199, 62497, 72949, 79999, 81919,
    305175781249,
]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def ratio(q):
    return {"numerator": q.numerator, "denominator": q.denominator}


def main():
    P = set(SUPPORT)
    assert len(P) == len(SUPPORT) == 52
    assert all(prime(p) and p not in (2, 5) for p in P)
    assert 13 not in P
    assert {p for p in P if p % 3 == 2} == {11}
    ff = {p: factor(p + 1) for p in P}
    children = {p: sorted(q for q in ff[p] if q not in (2, 5)) for p in P}
    parent = {}
    for p in sorted(P):
        for q in children[p]:
            assert ff[p][q] == 1 and q in P and q < p
            assert q not in parent
            parent[q] = p
    assert parent[3] == 11
    assert 313 not in parent
    assert children[313] == [157]
    assert children[157] == [79]
    assert children[79] == []
    assert 305175781249 + 1 == 2 * 5**16

    F = prod(Fraction(p + 1, p) for p in P)
    R0 = Fraction(2**15, 2**14 + 1) * Fraction(5**41, 5**41 + 1)
    assert R0 < F < 2
    assert Fraction(199999986, 10**8) < F < Fraction(199999987, 10**8)

    # These are the only possible valuation budgets for this support.
    a = sum(ff[p].get(2, 0) for p in P)
    value, c = 2**a + 1, 0
    while value % 5 == 0:
        value //= 5
        c += 1
    e = c + sum(ff[p].get(5, 0) for p in P)
    assert a > 0 and e > 0
    assert (a, c, e) == (182, 1, 68)
    # Every exponent-only filter displayed in the saved upstream H2 target.
    assert e >= 41
    assert e % 2 == 0 or e % 6 == 1
    assert all(e % (2*d) != d for d in
               [5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26,
                28, 29, 31, 32, 34, 37, 38])
    assert a % 6 not in (3, 5) and a % 10 != 5 and a % 14 != 7
    assert all(a % 2**(r+1) != 2**r for r in
               [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
                16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32])
    assert e % 8 != 0 and all(e % l != 0 for l in [11497, 18013, 11071])
    assert pow(5, e, 313) == 312
    assert prime(29) and 29 not in P and pow(2, a, 29) == 28
    lhs = (2**a + 1) * (5**e + 1) * prod(p + 1 for p in P)
    rhs = 2**(a + 1) * 5**e * prod(P)
    assert lhs != rhs
    out = {
        "ok": True,
        "support": sorted(P),
        "cardinality": len(P),
        "children": {str(p): children[p] for p in sorted(P)},
        "roots": sorted(P - parent.keys()),
        "leaves": sorted(p for p in P if not children[p]),
        "ordinary_successor_squarefreeness": True,
        "unique_parent": True,
        "designated_parentless_source": 313,
        "unique_bad_prime": 11,
        "forbidden_prime": 13,
        "product": ratio(F),
        "product_decimal_display": float(F),
        "comparison_R_14_41": ratio(R0),
        "R0_strictly_less_than_product_strictly_less_than_2": True,
        "forced_valuation_budgets": {"a": a, "c": c, "e": e},
        "both_valuation_ledgers_satisfied": True,
        "all_displayed_H2_exponent_filters_satisfied": True,
        "exponent_filter_source": "research_resolution/target_H2.txt",
        "designated_313_divides_actual_5_source": True,
        "missing_ordinary_binary_source_prime": 29,
        "exact_balance_at_forced_budgets": False,
        "scope": "finite complete relaxed forest; exhaustive ordinary source equations are not satisfied",
        "disproved_claim": "these forest and designated-source hypotheses alone imply F<R(14,41)",
        "H2_counterexample": False,
        "absolute_unboundedness_proved": False,
    }
    output = Path(__file__).with_suffix(".json")
    output.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"ok": True, "product": float(F), "a": a, "e": e,
                      "exact_balance": False, "H2_counterexample": False}, indent=2))


if __name__ == "__main__":
    main()
