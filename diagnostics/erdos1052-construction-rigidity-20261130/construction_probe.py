"""Exact examples accompanying the single-prime construction obstruction.

This checks examples only; it is not a bounded or unbounded search for H2.
"""
from fractions import Fraction
from math import prod, isqrt
import json


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def check(a, e, support):
    assert a >= 1 and e >= 1
    assert len(support) == len(set(support))
    assert all(prime(p) and p not in (2, 5) for p in support)
    n = 2**a * 5**e * prod(support)
    lhs = (2**a + 1) * (5**e + 1) * prod(p + 1 for p in support)
    rhs = 2 * n
    assert lhs == rhs
    return {"a": a, "e": e, "ordinary_primes": support,
            "n": n, "sigma_star": lhs, "exact_balance": True}


examples = [check(2, 1, [3]), check(6, 1, [3, 7, 13]),
            check(18, 4, [3, 7, 11, 13, 19, 37, 79, 109, 157, 313])]
addition = Fraction(8, 7) * Fraction(14, 13)
binary_quotient = Fraction(5, 4) / Fraction(65, 64)
assert addition == binary_quotient == Fraction(16, 13)
assert examples[-1]["n"] == 146361946186458562560000
print(json.dumps({"examples": examples,
                  "60_to_87360_added_abundance": str(addition),
                  "h2_example_claim": False}, indent=2))
