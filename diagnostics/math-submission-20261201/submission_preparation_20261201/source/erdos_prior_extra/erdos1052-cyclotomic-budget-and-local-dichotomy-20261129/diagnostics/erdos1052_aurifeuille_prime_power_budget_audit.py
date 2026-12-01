#!/usr/bin/env python3
"""Exact audits for prime-power Aurifeuillean source packets.

Only Python's standard library is required. The infinite theorem is proved in
ERDOS1052_LOCAL_DICHOTOMY_AND_CYCLOTOMIC_BUDGET_20261129.md; these finite checks verify its arithmetic and exceptional certificates.
"""

from fractions import Fraction
from itertools import product
from math import gcd, prod


def factor_small(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors(n):
    out = [1]
    for p, a in factor_small(n).items():
        out = [d * p**j for d in out for j in range(a + 1)]
    return sorted(out)


def mobius(n):
    f = factor_small(n)
    return 0 if any(a > 1 for a in f.values()) else (-1) ** len(f)


def phi(n):
    out = n
    for p in factor_small(n):
        out = out // p * (p - 1)
    return out


def cyclo_4d_at_2(d):
    assert d > 0 and d % 2
    value = Fraction(1)
    for h in divisors(d):
        mu = mobius(d // h)
        term = (1 << (2 * h)) + 1
        if mu == 1:
            value *= term
        elif mu == -1:
            value /= term
    assert value.denominator == 1
    return value.numerator


def chi2(n):
    assert n % 2
    return 1 if n % 8 in (1, 7) else -1


def A(n, sign):
    assert n > 0 and n % 2 and sign in (-1, 1)
    return (1 << n) + 1 + sign * (1 << ((n + 1) // 2))


def half(p, m, sign):
    num, den = A(p * m, sign), A(m, sign * chi2(p))
    q, r = divmod(num, den)
    assert r == 0
    return q


def is_prime_small(n):
    return n >= 2 and factor_small(n) == {n: 1}


def order2(p):
    out, value = 1, 2 % p
    while value != 1:
        value = value * 2 % p
        out += 1
    return out


def selected_count(exponents):
    even_count = (prod(a + 1 for a in exponents)
                  + prod(1 - a for a in exponents)) // 2
    return even_count + sum(a - 1 for a in exponents), even_count


def main():
    comparisons = 0
    for p in range(3, 64, 2):
        for m in range(1, 64, 2):
            lo_sign, hi_sign = chi2(p), -chi2(p)
            lo, hi = half(p, m, lo_sign), half(p, m, hi_sign)
            scale = 1 << ((p - 1) * m)
            assert lo < scale < hi
            assert gcd(lo, hi) == 1
            assert lo * hi * ((1 << (2 * m)) + 1) == (1 << (2 * p * m)) + 1
            if m >= 5:
                assert 3 * hi < 4 * scale
            comparisons += 1

    pp_cases = []
    for p in range(3, 101, 2):
        if not is_prime_small(p):
            continue
        r, d = 2, p * p
        while d <= 10000:
            m = d // p
            low = half(p, m, chi2(p))
            high = half(p, m, -chi2(p))
            assert low * high == cyclo_4d_at_2(d)
            assert (p - 1) * m == phi(d)
            if d == 9:
                assert (low, high) == (37, 109)
            else:
                assert 3 * high < 4 * (1 << phi(d))
            pp_cases.append((p, r, d))
            r += 1
            d *= p

    # The sole m=3 prime-power exception cannot have zero five-budget.
    assert is_prime_small(109)
    assert 109 + 1 == 2 * 5 * 11
    assert is_prime_small(11)
    assert 11 + 1 == 4 * 3
    assert 3 + 1 == 4
    assert Fraction(110, 109) * Fraction(12, 11) * Fraction(4, 3) == Fraction(160, 109)

    # Counterexamples to unconditional coprimality / nontrivial halves.
    assert cyclo_4d_at_2(1) == 5
    assert cyclo_4d_at_2(3) == 13
    assert cyclo_4d_at_2(5) == 205
    assert gcd(cyclo_4d_at_2(1), cyclo_4d_at_2(5)) == 5
    assert gcd(cyclo_4d_at_2(3), cyclo_4d_at_2(39)) == 13
    assert half(3, 1, -1) == 1 and half(3, 1, 1) == 13
    assert Fraction(14, 13) * Fraction(8, 7) == Fraction(16, 13)
    # In fact this packet occurs in a genuine small solution of the base (E).
    a, e, P = 6, 1, (3, 7, 13)
    assert ((1 << a) + 1) * (5**e + 1) * prod(p + 1 for p in P) == (1 << (a + 1)) * 5**e * prod(P)

    # Exact range constants used in the paper proof.
    fminus5 = Fraction(A(5, -1), 1 << 5)
    fplus15 = Fraction(A(15, 1), 1 << 15)
    assert fminus5 == Fraction(25, 32)
    assert fplus15 == Fraction(33025, 32768)
    assert fplus15 / fminus5 == Fraction(1321, 1024)
    assert fplus15 / fminus5 < Fraction(4, 3)
    assert Fraction(3, 2) ** 2 > 2

    # Cyclotomic range/sign at t=1, used for the disjoint even-support packets.
    sign_cases = 0
    for d in range(1, 1000, 2):
        value, scale = cyclo_4d_at_2(d), 1 << (2 * phi(d))
        sign = 1 if len(factor_small(d)) % 2 == 0 else -1
        assert sign * (value - scale) > 0
        assert 3 * value < 4 * scale
        assert 3 * scale < 4 * value
        sign_cases += 1

    primitive_cases = 0
    exceptional_cases = []
    small_primes = [p for p in range(3, 2001, 2) if p != 5 and is_prime_small(p)]
    for d in range(1, 100, 2):
        value = cyclo_4d_at_2(d)
        for p in small_primes:
            if value % p:
                continue
            order = order2(p)
            assert order % 4 == 0 and (order // 4) % 2 == 1
            f = order // 4
            assert d % f == 0
            assert cyclo_4d_at_2(f) % p == 0
            if f != d:
                assert ((1 << (2 * d)) + 1) % (p * p) == 0
                exceptional_cases.append((d, p, f))
            primitive_cases += 1

    count_cases = 0
    best = {}
    for w in range(1, 7):
        for aa in product(range(1, 7), repeat=w):
            count, even = selected_count(aa)
            omega = sum(aa)
            assert even >= 2 ** (w - 1) >= w
            assert count >= omega
            assert prod(a + 1 for a in aa) <= 2 ** omega
            for B in range(count, 41):
                best[B] = max(best.get(B, 0), prod(a + 1 for a in aa))
            count_cases += 1

    print('PRIME_POWER_AURIFEUILLEAN_AUDIT_PASS')
    print('odd_p_m_quotient_range_cases=', comparisons)
    print('prime_power_cases_d_le_10000=', len(pp_cases))
    print('cyclotomic_sign_range_cases=', sign_cases)
    print('ordinary_prime_order_cases=', primitive_cases)
    print('nonprimitive_cases_all_force_source_square=', exceptional_cases)
    print('exponent_tuple_count_cases=', count_cases)
    print('exception_d9_high=109: K>=1 since 109+1=2*5*11')
    print('ordinary_overlap: gcd(Phi_12(2),Phi_156(2))=13')
    print('five_overlap: gcd(Phi_4(2),Phi_20(2))=5')
    print('trivial_half_d3=(1,13); pure_subforest={13,7}, F=16/13')
    print('base_E_example: a=6,e=1,P={3,7,13}; not an H2 counterexample')
    print('uniform_high_ratio_upper=', fplus15 / fminus5, '< 4/3')
    print('selected_count=E_even+Omega-omega <= k+1; hence Omega<=k+1')
    print('finite_enumeration_max_divisors_by_B=', {B: best[B] for B in range(2, 13)})
    print('All range comparisons used exact integer or Fraction arithmetic.')


if __name__ == '__main__':
    main()
