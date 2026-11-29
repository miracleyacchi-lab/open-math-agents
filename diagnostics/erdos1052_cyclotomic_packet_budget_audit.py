#!/usr/bin/env python3
"""Exact checks for cyclotomic source-packet budget bounds.

The infinite-range assertions are proved in ERDOS1052_LOCAL_DICHOTOMY_AND_CYCLOTOMIC_BUDGET_20261129.md.  This program uses only
integer and rational arithmetic and does not assume primality of source values.
"""
from fractions import Fraction
from itertools import product
from math import isqrt, prod


def factor(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def divisors(n):
    values = [1]
    for p, a in factor(n).items():
        values = [d * p**b for d in values for b in range(a + 1)]
    return sorted(values)


def mobius(n):
    fac = factor(n)
    return 0 if any(a > 1 for a in fac.values()) else (-1)**len(fac)


def phi(n):
    return prod((p - 1) * p**(a - 1) for p, a in factor(n).items())


def source_factor(t, d):
    """Phi_(2d)(2^(2^t)), d odd, via the exact Mobius formula."""
    assert d % 2 == 1
    value = Fraction(1)
    for c in divisors(d):
        mu = mobius(d // c)
        if mu:
            term = (1 << ((1 << t) * c)) + 1
            value *= Fraction(term)**mu
    assert value.denominator == 1
    return value.numerator


def aurif(n, sigma):
    assert n > 0 and n % 2 == 1 and sigma in (-1, 1)
    return (1 << n) + 1 + sigma * (1 << ((n + 1) // 2))


def chi2(p):
    assert p % 2 == 1
    return 1 if p % 8 in (1, 7) else -1


def pure_trinomial_obstruction(M):
    """A proper factor of a forced chain node, for every M>=3.

    The proof forces z_i=2^i(2^(M+1)-2)+1, i=0,...,M-1.
    For M>=11, either one of its first ten nodes is a proper multiple of11,
    or10|M and the root has the displayed cyclotomic factor.
    """
    assert M >= 3
    def node(i):
        return (1 << i) * ((1 << (M + 1)) - 2) + 1
    if M <= 10:
        for i in range(M):
            z = node(i)
            for p in range(2, isqrt(z) + 1):
                if z % p == 0:
                    return i, p, "small"
        raise AssertionError("No small-case obstruction found")
    if M % 10:
        for i in range(10):
            if node(i) % 11 == 0:
                return i, 11, "mod11"
        raise AssertionError("Primitive-root obstruction missing")
    x = 1 << (M // 5)
    return M - 1, x*x - x + 1, "cyclotomic"


def run():
    # Rational bounds used in the proof, with no floating-point logs.
    assert Fraction(36864, 24575) < Fraction(25, 16)
    assert Fraction(75, 59) < Fraction(4, 3)
    assert Fraction(32, 25)**3 > 2
    assert Fraction(3, 2)**2 > 2
    assert Fraction(1321, 1024) < Fraction(4, 3)

    checked_factors = 0
    for t in range(7):
        for d in range(1, 502, 2):
            value = source_factor(t, d)
            degree = (1 << t) * phi(d)
            base = 1 << degree
            omega = len(factor(d))
            assert (value > base) == (omega % 2 == 0)
            if omega % 2 == 0:
                assert 16 * value < 25 * base
                if t >= 1:
                    assert 3 * value < 4 * base
            checked_factors += 1

    checked_sources = 0
    for t in range(5):
        for s in range(1, 102, 2):
            assert prod(source_factor(t, d) for d in divisors(s)) == (
                (1 << ((1 << t) * s)) + 1
            )
            checked_sources += 1

    profiles = 0
    for r in range(1, 6):
        for alphas in product(range(1, 7), repeat=r):
            tau = prod(a + 1 for a in alphas)
            signed = prod(1 - a for a in alphas)
            even = (tau + signed) // 2
            assert (tau + signed) % 2 == 0
            assert even >= 2**(r - 1)
            if r >= 2:
                assert even >= sum(alphas)
                if r % 2 == 0:
                    assert tau <= 2 * even
                else:
                    assert tau**(r - 1) <= even**r
                    assert tau**2 <= even**3
            selected = even + sum(a - 1 for a in alphas)
            assert selected >= sum(alphas)
            profiles += 1

    primes = [p for p in range(3, 48, 2) if factor(p) == {p: 1}]
    half_checks = 0
    for p in primes:
        for m in range(1, 52, 2):
            chi = chi2(p)
            halves = {}
            for sigma in (-1, 1):
                denominator = aurif(m, sigma * chi)
                numerator = aurif(p * m, sigma)
                quotient, rem = divmod(numerator, denominator)
                assert rem == 0
                halves[sigma] = quotient
            assert prod(halves.values()) == (
                ((1 << (2 * p * m)) + 1) // ((1 << (2 * m)) + 1)
            )
            if m >= 5:
                high = halves[-chi]
                scale = 1 << ((p - 1) * m)
                assert scale < high
                assert 3 * high < 4 * scale
                assert 1024 * high <= 1321 * scale
            half_checks += 1

    assert aurif(9, 1) // aurif(3, -1) == 109
    assert 109 + 1 == 2 * 5 * 11
    # General evaluated cyclotomic values need not be coprime.
    assert source_factor(1, 1) == 5
    assert source_factor(1, 5) == 205
    assert source_factor(1, 3) == 13
    assert source_factor(1, 39) % 13 == 0
    # A genuine E solution with a pure negative packet: Phi_12(2)=13.
    a, e, primes_E = 6, 1, (3, 7, 13)
    assert ((1 << a) + 1) * (5**e + 1) * prod(p + 1 for p in primes_E) == (
        (1 << (a + 1)) * 5**e * prod(primes_E)
    )
    assert Fraction(14, 13) * Fraction(8, 7) == Fraction(16, 13)

    trinomial_counts = {"small": 0, "mod11": 0, "cyclotomic": 0}
    for M in range(3, 1001):
        i, factor_M, kind = pure_trinomial_obstruction(M)
        z = (1 << i) * ((1 << (M + 1)) - 2) + 1
        assert 0 <= i < M
        assert 1 < factor_M < z and z % factor_M == 0
        trinomial_counts[kind] += 1
    assert (1 << 2) - (1 << 1) + 1 == 3
    assert (1 << 4) - (1 << 2) + 1 == 13

    print("SOURCE_PACKET_SIGN_AND_RANGE_CHECKS", checked_factors)
    print("FULL_SOURCE_FACTORIZATIONS", checked_sources)
    print("EXPONENT_PROFILE_COUNT_AND_DIVISOR_BOUNDS", profiles)
    print("AURIFEUILLEAN_INTEGER_HALF_AND_RANGE_CHECKS", half_checks)
    print("COPRIMALITY_EXCEPTIONS_CONFIRMED: 5 at d=1,5; 13 at d=3,39")
    print("PURE_NEGATIVE_PACKET_CONFIRMED: a=6,e=1,P={3,7,13}")
    print("PURE_TRINOMIAL_COMPOSITE_CERTIFICATES", trinomial_counts)
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    run()
