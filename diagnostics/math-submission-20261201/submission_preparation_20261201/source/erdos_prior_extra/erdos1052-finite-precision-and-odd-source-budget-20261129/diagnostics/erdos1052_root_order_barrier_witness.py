#!/usr/bin/env python3
"""An exact obstruction to a naive Erdős1052 H2 upper-bound strategy.

The finite P below satisfies the *local* odd-e necessary conditions:
  - primes are distinct, odd, and not 5; 3 is present;
  - all other primes are 1 modulo 3;
  - odd prime successors other than 5 stay in P;
  - no non-5 odd prime divides the successor product twice;
yet ∏(1+1/p)>2. Thus these conditions alone cannot imply a
universal product ceiling strictly less than 2.

This P is NOT a unitary-perfect solution. The root r=1999 cannot
divide either 2^a+1 or 5^e+1 for ANY a,e, since 2^333=1 and
5^999=1 mod 1999, and 333 and 999 are both odd.
All tests use exact integer arithmetic and full trial division.
"""
from collections import defaultdict
from fractions import Fraction
from math import isqrt, prod

P = (
    3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313,
    397, 487, 499, 823, 997, 1249, 1279, 1459, 1993, 1999,
    2503, 2539, 2557, 2917, 4999, 5077, 5113, 5119, 8191, 9739,
)

def prime(n):
    if n < 2:
        return False
    return all(n % d != 0 for d in range(2, isqrt(n) + 1))

def factor(n):
    saved = n
    out = []
    for d in range(2, isqrt(saved) + 1):
        if n % d:
            continue
        exponent = 0
        while n % d == 0:
            exponent += 1
            n //= d
        out.append((d, exponent))
    if n > 1:
        out.append((n, 1))
    assert prod(p ** exponent for p, exponent in out) == saved
    assert all(prime(p) for p, _ in out)
    return out

def vp(n,p):
    k=0
    while n % p == 0:
        n //= p
        k += 1
    return k

def main():
    assert len(P) == len(set(P)) == 34
    assert 3 in P and 5 not in P
    assert all(prime(p) and p % 2 == 1 for p in P)
    assert all(p == 3 or p % 3 == 1 for p in P)
    predecessors = defaultdict(list)
    for p in P:
        for q, exponent in factor(p+1):
            if q in (2,5):
                continue
            assert exponent == 1, ("successor square", p,q)
            assert q in P and q < p, ("not closed",p,q)
            predecessors[q].append(p)
            assert len(predecessors[q]) == 1, ("shared successor",q)
    ratio = prod(Fraction(p+1,p) for p in P)
    assert ratio > 2
    assert ratio == Fraction(
       3777893186295716170956800000000000000000000000,
       1887095681680447490205406796510515926066086781)
    roots=[p for p in P if not predecessors[p]]
    assert len(roots)==14 and 1999 in roots
    assert prime(1999)
    assert 333 % 2 == 999 % 2 == 1
    assert pow(2,333,1999)==1
    assert pow(5,999,1999)==1
    # Odd-order certificates imply 1999 never divides 2^a+1
    # or 5^e+1 for any positive a,e. Yet 1999 has no predecessor.
    # Thus the entire forest is NOT an actual unitary-perfect support.
    print("EXACT_34_PRIME_LOCAL_FOREST_CERTIFICATE_ACCEPTED")
    print("SUPPORT_PRODUCT_EXCEEDS_TWO",ratio.numerator,ratio.denominator)
    print("ROOTS",roots)
    print("NO_POSSIBLE_SOURCE_FOR_ROOT_1999_ODD_ORDER_CERTIFICATE_ACCEPTED")
    print("DYADIC_SUCCESSOR_WEIGHT",sum(vp(p+1,2) for p in P))
    print("FIVE_SUCCESSOR_WEIGHT",sum(vp(p+1,5) for p in P))
    print("THIS_IS_NOT_A_UNITARY_PERFECT_SOLUTION")

if __name__=="__main__":
    main()
