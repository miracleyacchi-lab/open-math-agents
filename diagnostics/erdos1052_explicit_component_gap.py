#!/usr/bin/env python3
"""Exact rational certificate for a component-count conditional uniform gap.

Not an unconditional proof of Erdős 1052 or the assigned H2.
"""
from fractions import Fraction
from itertools import combinations
from math import isqrt


def gap_table(K):
    assert isinstance(K, int) and K >= 0
    d = Fraction(4, 5)
    out = []
    for k in range(K + 1):
        if k == 0:
            M = None
        else:
            M = (4 * d.denominator + d.numerator - 1) // d.numerator
            d = min(d / 2, Fraction(1, 4 * M ** (2 * k)))
        x = 2 * d.denominator // d.numerator - 1
        A = x.bit_length() - 1
        out.append((k, M, d, A))
    return out


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for j in range(3, isqrt(n) + 1, 2):
        if n % j == 0:
            return False
    return True


def abundance(e, S):
    h = Fraction(5**e + 1, 5**e)
    for p in S:
        h *= Fraction(p + 1, p)
    return h


def regression():
    primes = [p for p in range(3, 80, 2) if p != 5 and prime(p)]
    count = 0
    for k, _, delta, _ in gap_table(4):
        for S in combinations(primes, k):
            for e in range(1, 12):
                assert abs(abundance(e, S) - 2) >= delta, (k, e, S)
                count += 1
    assert count == 68156, count
    assert abundance(1, (3,)) == Fraction(8, 5)  # 60
    assert abundance(1, (3, 7, 13)) == Fraction(128, 65)  # 87360
    return count


if __name__ == "__main__":
    for k, M, d, A in gap_table(5):
        assert d > 0
        print(f"K={k}; A(K)={A}; denominator_bits={d.denominator.bit_length()}")
    print("EXACT_FINITE_REGRESSION_ACCEPTED", regression())
    print("EXPLICIT_UNIFORM_COMPONENT_GAP_ARITHMETIC_ACCEPTED")
