#!/usr/bin/env python3
"""Exact finite checks for the Zsigmondy/root-count audit.

Primary mathematical source:
 S. P. Glasby, F. Luebeck, A. C. Niemeyer, C. E. Praeger,
 Primitive prime divisors and the nth cyclotomic polynomial,
 J. Aust. Math. Soc. 102 (2017), 122-135.
 https://doi.org/10.1017/S1446788715000269
 Introduction and Lemma 2.1(c), accessed 2026-11-29.
 Original: K. Zsigmondy (1892), Zur Theorie der Potenzreste,
 https://doi.org/10.1007/BF01692444
 https://zenodo.org/records/2131326

General mathematical bound (not proved by this finite regression):
 If a=2**t*s with s odd, and r counts ordinary distinct prime factors
 of 2**a+1 (prime 5 excluded), then
 r >= divisor_count(s) - int(t==0 and 3|s) - int(t==1).
 For a genuine full balance (E), odd a divisible by3 is impossible,
 so r >= divisor_count(s) - int(t==1).

A bound on r bounds the NUMBER and MULTIPLICITIES of odd prime
factors of a, but does not bound their SIZES. Thus Zsigmondy alone
does NOT justify 'a unbounded implies v2(a) unbounded'.
The controls a=14,22,58 are finite examples, not an infinite
bounded-root family and not genuine H2 solutions.

The general theorem is a mathematical proof, not a finite search result.
No assertion here establishes infinitely many bounded-root source factors
or infinitely many Mersenne primes, and no H2 solution is claimed.
Only standard-library exact integer and Fraction checks are used.
"""
from fractions import Fraction
from math import isqrt, prod


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def factor(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def val(n, p):
    assert n > 0
    h = 0
    while n % p == 0:
        h += 1
        n //= p
    return h


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def has_order_two(p, order):
    return pow(2, order, p) == 1 and all(
        pow(2, order//q, p) != 1 for q in factor(order)
    )


def source_closure(a):
    root_factors = {p:h for p,h in factor(2**a+1).items() if p not in (2,5)}
    assert all(h == 1 for h in root_factors.values())
    supplier = {p:"source" for p in root_factors}
    done = set()
    pending = list(root_factors)
    while pending:
        p = pending.pop()
        assert p not in done
        done.add(p)
        for q,h in factor(p+1).items():
            if q in (2,5):
                continue
            assert h == 1 and q not in supplier
            assert q < p
            supplier[q] = p
            pending.append(q)
    return root_factors, done


def F(S):
    return prod((Fraction(p+1,p) for p in S), start=Fraction(1))


def leaves(S):
    return {p for p in S if set(factor(p+1)) <= {2,5}}


def main():
    # Finite regression of the exact Zsigmondy root-count bookkeeping.
    for a in range(1,33):
        t = val(a,2)
        s = a//2**t
        roots = set(factor(2**a+1)) - {5}
        lower = len(divisors(s)) - int(t == 0 and s % 3 == 0) - int(t == 1)
        assert len(roots) >= lower
        primitive = set()
        for d in divisors(s):
            order = 2**(t+1)*d
            if order == 6:
                continue
            choices = [p for p in factor(2**a+1) if has_order_two(p,order)]
            assert choices
            p = choices[0]
            assert p not in primitive
            primitive.add(p)
        assert len(primitive-{5}) >= lower
    print("ROOT_COUNT_BOOKKEEPING_EXACT_FOR_A_1_TO_32")

    data = {14:{5:1,29:1,113:1},
            22:{5:1,397:1,2113:1},
            58:{5:1,107367629:1,536903681:1}}
    for a, factors in data.items():
        assert prod(p**h for p,h in factors.items()) == 2**a+1
        assert all(prime(p) for p in factors)
        assert val(a,2) == 1 and prime(a//2)
        assert len(set(factors)-{5}) == 2
        q = a//2
        assert (2**q+1-2**((q+1)//2))*(2**q+1+2**((q+1)//2)) == 2**a+1
        print("FINITE_SOURCE_CONTROL", a, factors, "root_count=2; not a full solution")

    roots, S = source_closure(22)
    assert set(roots) == {397,2113}
    assert S == {7,19,151,199,397,2113}
    assert sum(val(p+1,2) for p in S) == 13
    assert sum(val(p+1,5) for p in S) == 3
    assert F(S) == Fraction(1024000,838861)
    print("SOURCE_COMPLETE_S2_CONTROL_A22", sorted(S), "U=13 V=3 F="+str(F(S)))

    tree = {433,7,31}
    assert all(prime(p) for p in tree)
    assert 433+1 == 2*7*31 and 7+1 == 2**3 and 31+1 == 2**5
    assert sum(val(p+1,5) for p in tree) == 0
    assert F(tree) == Fraction(512,433)
    assert leaves(tree) == {7,31}
    print("ZERO_FIVE_VALUATION_BRANCH_CONTROL", "root=433", "leaves=7,31", "F=512/433")

    exponents = (2,3,5,7,13,17,19,31)
    mersennes = {2**q-1 for q in exponents}
    assert all(prime(q) for q in exponents)
    assert all(prime(p) for p in mersennes)
    odd_exponents = [q for q in exponents if q > 2]
    total = sum((Fraction(1,2**q) for q in odd_exponents), Fraction())
    denominator = prod((1-Fraction(1,2**q) for q in odd_exponents), start=Fraction(1))
    assert total < Fraction(1,6)
    assert denominator >= 1-total > Fraction(5,6)
    assert F(mersennes) < Fraction(8,5)
    assert F(mersennes-{3}) < Fraction(6,5)

    for forest in (S,tree,{3},{7,31},mersennes):
        L = leaves(forest)
        upper = prod((Fraction(p+1,p-1) for p in L),start=Fraction(1))
        assert F(forest) < upper
    print("LEAF_UPPER_BOUND_ARITHMETIC_CONTROLS_ACCEPTED")
    print("ZSIGMONDY_AND_LEAF_AUDIT_ACCEPTED")
    print("SCOPE: finite checks plus stated mathematical lemmas; H2 remains open")


if __name__ == "__main__":
    main()


