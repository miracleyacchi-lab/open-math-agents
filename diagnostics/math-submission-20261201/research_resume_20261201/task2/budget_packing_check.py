#!/usr/bin/env python3
"""Finite arithmetic audit. The general theorem is proved in the note."""
import json
from math import isqrt, prod


def valuation(n, p):
    r = 0
    while n % p == 0:
        n //= p
        r += 1
    return r


def packing(n):
    m = isqrt(n + 1) - 1
    r = n - m * (m + 2)
    assert 0 <= r < 2 * m + 3
    s, rem = divmod(m * (4 * m * m + 12 * m + 11), 3)
    assert rem == 0
    return s + (2 * m + 3) * r


def example(a, e, vertices):
    lhs = (2 ** a + 1) * (5 ** e + 1) * prod(p + 1 for p in vertices)
    rhs = 2 ** (a + 1) * 5 ** e * prod(vertices)
    assert lhs == rhs
    children = {p: [q for q in vertices if (p + 1) % q == 0] for p in vertices}
    uv = {p: (valuation(p + 1, 2), valuation(p + 1, 5)) for p in vertices}
    leaves = [p for p in vertices if not children[p]]
    internal = len(vertices) - len(leaves)
    exceptions = sum(bool(children[p]) and 2 ** uv[p][0] * 5 ** uv[p][1] != 2
                     for p in vertices)
    source_fives = valuation(2 ** a + 1, 5)
    cost = a + e - source_fives
    assert sum(x[0] for x in uv.values()) == a
    assert sum(x[1] for x in uv.values()) == e - source_fives
    lower = internal + 2 * exceptions + packing(len(leaves)) - 1
    assert cost == lower
    return dict(a=a, e=e, P=vertices, L=len(leaves), I=internal,
                K=exceptions, t=source_fives, source_cost=cost,
                lower_bound=lower)


def main():
    weights = [2 * j + 1 for j in range(1, 102)
               for _ in range(2 * j + 1)]
    total = 0
    assert packing(0) == 0
    for n, w in enumerate(weights, 1):
        total += w
        assert packing(n) == total
    for m in range(200):
        deficits = sum(2 * (m - j + 1) * (2 * j + 1)
                       for j in range(1, m + 1))
        assert 3 * deficits == m * (m + 1) * (2 * m + 7)
    rows = [example(2, 1, [3]), example(6, 1, [3, 7, 13])]
    result = dict(status="FINITE_ARITHMETIC_AUDIT_ACCEPTED",
                  packing_values_checked=len(weights) + 1,
                  deficit_formulas_checked=200,
                  actual_exact_examples=rows,
                  note="General proof is in SOURCE_BUDGET_PACKING.md; no Lean claim.")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
