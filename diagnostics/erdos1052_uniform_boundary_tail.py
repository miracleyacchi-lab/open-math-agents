#!/usr/bin/env python3
"""Exact admissible-prime sieve and a UNIFORM partial tail bound.

Applies under the published unitary-perfect balance when either
a=v2(n) or e=v5(n) is odd: 3 is a source prime and each other
supported odd prime is 1 mod 3. Prime successors must remain
in the squarefree support with no non-5 odd-prime collisions.

For B=10^6, at most 1615 individually eligible primes q<=B.
Every actual prime parent p>B with SOME q<=B dividing p+1
can be uniquely charged to a small q, because two distinct
parents cannot share a non-5 odd prime successor. Consequently

  sum_{p>B : exists q<=B, q|p+1} 1/p <= 1615/1000001.

This DOES NOT bound the contribution from large primes with
no small successor. No universal upper bound on v2(n) is claimed.

Uses only the standard library, full exact sieve and Fraction.
"""
from math import isqrt
from fractions import Fraction

def eligible(limit):
    # Deterministic least-prime-factor sieve, p+1<=limit+1.
    spf=list(range(limit+2))
    for p in range(2,isqrt(limit+1)+1):
        if spf[p]==p:
            for x in range(p*p,limit+2,p):
                if spf[x]==x:spf[x]=p
    descendants={3:frozenset((3,))}
    for p in range(7,limit+1,2):
        if spf[p]!=p or p%3!=1:continue
        q=p+1
        closure={p}
        valid=True
        while q>1:
            d=spf[q]
            k=0
            while q%d==0:
                q//=d;k+=1
            if d in (2,5):continue
            if (k!=1 or d not in descendants or
                closure.intersection(descendants[d])):
                valid=False
                break
            closure.update(descendants[d])
        if valid:
            descendants[p]=frozenset(closure)
    return descendants

def main():
    D100k=eligible(100_000)
    D1m=eligible(1_000_000)
    assert len(D100k)==450, len(D100k)
    assert len(D1m)==1615, len(D1m)
    assert set(D100k)=={p for p in D1m if p<=100_000}
    assert 3 in D1m and 1999 in D1m
    B=1_000_000
    max_count=len(D1m)
    reciprocal_upper=Fraction(max_count,B+1)
    product_upper=Fraction(B+2,B+1)**max_count
    assert reciprocal_upper==Fraction(1615,1000001)
    assert product_upper<Fraction(1002,1000)
    assert reciprocal_upper<Fraction(1,250)
    # Boundary logic: q=1999 can have a unique parent larger
    # than B0=10000 even when no source order permits q.
    assert 15991+1==8*1999 and 1999<10_000<15991
    print("ELIGIBLE_PRIMES_UP_TO_100000",len(D100k))
    print("ELIGIBLE_PRIMES_UP_TO_1000000",len(D1m))
    print("UNIFORM_CROSS_BOUNDARY_PARENT_RECIPROCAL_UPPER",reciprocal_upper)
    print("UNIFORM_CROSS_BOUNDARY_PARENT_PRODUCT_BELOW_1_002",
          product_upper<Fraction(1002,1000))
    print("EXTERNAL_PARENT_1999_FROM_15991_VERIFIED")
    print("NO_BOUND_ON_PURE_LARGE_ONLY_FORESTS_OR_H2_A_CLAIMED")

if __name__=="__main__":
    main()
