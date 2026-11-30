#!/usr/bin/env python3
"""Exact certificate for iteration_barrier.md; uses only the standard library."""
from collections import Counter
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import json


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    answer = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            answer[d] = answer.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        answer[n] = answer.get(n, 0) + 1
    assert all(is_prime(p) for p in answer)
    return answer


def order_two(p):
    assert p > 2 and is_prime(p)
    for d in range(1, p):
        if pow(2, d, p) == 1:
            return d
    raise AssertionError("Fermat order missing")


def main():
    a = 22
    source = factor(2**a + 1)
    assert source == {5: 1, 397: 1, 2113: 1}
    pending = [p for p in source if p not in (2, 5)]
    visits = Counter({p: k for p, k in source.items() if p not in (2, 5)})
    children = {}
    charges = {}
    factorizations = {}
    while pending:
        p = pending.pop()
        assert p not in children and is_prime(p)
        factors = factor(p + 1)
        assert prod(q**k for q, k in factors.items()) == p + 1
        ordinary = {q: k for q, k in factors.items() if q not in (2, 5)}
        for q, k in ordinary.items():
            visits[q] += k
            assert visits[q] == 1
            pending.append(q)
        children[p] = sorted(ordinary)
        charges[p] = (factors.get(2, 0), factors.get(5, 0))
        factorizations[p] = factors

    assert children == {2113: [7, 151], 151: [19], 19: [], 7: [],
                        397: [199], 199: []}
    leaves = sorted(p for p, ch in children.items() if not ch)
    assert leaves == [7, 19, 199]
    H = sum(h for h, t in charges.values())
    T = sum(t for h, t in charges.values())
    W = H + 2*T
    assert (H, T, W) == (13, 3, 19) and W <= a
    abundance = prod(Fraction(p+1, p) for p in children)
    assert abundance == Fraction(2**H * 5**(T+source[5]), 2**a+1)
    assert abundance == Fraction(5120000, 4194305) and abundance < 2

    x = 2**5
    assert 2113 == 2*x*x + 2*x + 1
    assert x*x+x+1 == 7*151
    orders = {p: order_two(p) for p in (7, 151)}
    assert orders == {7: 3, 151: 15}
    # These finite periods exhaust all possible exponents modulo the order.
    assert all(pow(2, b, p) != p-1
               for p, d in orders.items() for b in range(d))
    result = {
        "ok": True,
        "claim": "Exact counterexample to restarting the binary-source theorem on fork children",
        "a": a,
        "source_factorization": source,
        "successor_factorizations": factorizations,
        "children": children,
        "ordinary_visits_all_once": all(k == 1 for k in visits.values()),
        "leaves": leaves,
        "H": H, "T": T, "W": W,
        "abundance": {"numerator": abundance.numerator, "denominator": abundance.denominator},
        "fork_child_orders_of_two": orders,
        "neither_child_divides_any_binary_plus_source": True,
        "full_exact_balance_solution_claimed": False,
        "original_h2_proved": False,
    }
    path = Path(__file__).with_suffix(".json")
    path.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"ok": True, "leaves": leaves, "orders": orders,
                      "W": W, "original_h2_proved": False}, indent=2))


if __name__ == "__main__":
    main()
