#!/usr/bin/env python3
"""Exact finite small-prime support admissibility and product bounds for H2.

This certifies the FIRST SIXTEEN locally admissible primes under the
necessary conditions: (i) 3 allowed, all others 1 mod 3;
(ii) every odd prime divisor q!=5 of p+1 is a smaller eligible prime,
with exponent exactly one; (iii) descending successor closures have
no duplicated non-5 odd-prime nodes.

The actual unitary-perfect support must satisfy these conditions
when either a is odd or e is odd, but the reverse is not claimed.
The exact rational inequalities yield global cardinality lower
bounds for specified H2 parity branches; NO upper bound on a.
"""
from fractions import Fraction
from math import isqrt, prod

FIRST16=(3,7,13,19,31,37,61,73,79,103,127,139,151,157,199,223)

def prime(n):
    return n>=2 and all(n%d!=0 for d in range(2,isqrt(n)+1))

def factors(n):
    original=n;out=[];d=2
    while d*d<=n:
        if n%d:
            d+=1
            continue
        exponent=0
        while n%d==0:
            n//=d
            exponent+=1
        out.append((d,exponent));d+=1
    if n>1:out.append((n,1))
    assert original==prod(q**k for q,k in out)
    return out

def admissible_primes_under(upper):
    descendants={3:frozenset((3,))}
    for p in range(7,upper+1,2):
        if not prime(p) or p%3!=1:
            continue
        children=[]
        invalid=False
        for q,exponent in factors(p+1):
            if q in (2,5):
                continue
            if exponent!=1 or q not in descendants:
                invalid=True
                break
            children.append(q)
        if invalid:continue
        closure={p}
        for child in children:
            if closure.intersection(descendants[child]):
                invalid=True
                break
            closure.update(descendants[child])
        if not invalid:
            descendants[p]=frozenset(closure)
    return tuple(sorted(descendants))

def ratio(primes):
    return prod(Fraction(p+1,p) for p in primes)

def main():
    verified=admissible_primes_under(223)
    assert verified==FIRST16,verified
    for p in verified:
        assert prime(p) and p not in (2,5) and (p==3 or p%3==1)
    U14,U15,U16=(ratio(verified[:k]) for k in (14,15,16))
    assert U14==Fraction(1142461300736000,575845921803567)
    assert U15==Fraction(228492260147200000,114593338438909833)
    R7=Fraction(2**8,2**7+1)*Fraction(5**41,5**41+1)
    R80=Fraction(2**81,2**80+1)*Fraction(5**41,5**41+1)
    assert U14<R7 and U15<R80
    assert R7<U15<U16
    print("FIRST_SIXTEEN_LOCALLY_ADMISSIBLE_PRIMES_CERTIFIED",verified)
    print("GLOBAL_IF_A_ODD_GE7_E_EVEN_GE41_THEN_CARD_P_GE15",U14,R7)
    print("GLOBAL_IF_A_EVEN_GE80_E_ODD_GE41_THEN_CARD_P_GE16",U15,R80)
    print("EXACT_LOCALLY_ADMISSIBLE_PRODUCT_BOUNDS_ACCEPTED")
    print("NEITHER_STATEMENT_IS_AN_UPPER_BOUND_ON_A")

if __name__=="__main__":
    main()
