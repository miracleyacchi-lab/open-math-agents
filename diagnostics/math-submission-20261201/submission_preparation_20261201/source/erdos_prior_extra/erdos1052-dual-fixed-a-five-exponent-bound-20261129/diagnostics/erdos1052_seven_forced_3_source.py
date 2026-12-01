#!/usr/bin/env python3
"""Exact arithmetic certificate for the global 7-forcing, 3-source theorem.
Original H2 remains OPEN. This script is a finite arithmetic check supporting
the complete graph/tail mathematical proof in the accompanying .md note.
"""
from fractions import Fraction
from math import isqrt, prod
B = 128
EXPECTED = (3, 19, 31, 37, 61, 73, 79, 127)

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def factors(n):
    out=[];d=2;o=n
    while d*d<=n:
        if n%d:
            d+=1;continue
        k=0
        while n%d==0:
            n//=d;k+=1
        out.append((d,k));d+=1
    if n>1:out.append((n,1))
    assert prod(q**v for q,v in out)==o and all(prime(q) for q,v in out)
    return out

def recursive_ok(p):
    if p==7 or not prime(p):return False
    seen=set()
    def dfs(q):
        if q in seen or q==7 or not prime(q) or (q!=3 and q%3!=1): return False
        seen.add(q)
        for r,v in factors(q+1):
            if r in (2,5):continue
            if v!=1 or not dfs(r):return False
        return True
    return dfs(p)

def bottom_up():
    D={3:frozenset((3,))}
    for p in range(7,B+1,2):
        if p==7 or not prime(p) or p%3!=1:continue
        s={p};good=True
        for q,v in factors(p+1):
            if q in (2,5):continue
            if v!=1 or q not in D or not s.isdisjoint(D[q]):
                good=False;break
            s.update(D[q])
        if good:D[p]=frozenset(s)
    return tuple(sorted(D))

def required(a,e):
    return Fraction(2**(a+1),2**a+1)*Fraction(5**e,5**e+1)

def main():
    d=bottom_up()
    r=tuple(p for p in range(3,B+1,2) if recursive_ok(p))
    assert d==r==EXPECTED,(d,r)
    small=prod(Fraction(p+1,p) for p in d)
    assert small==Fraction(209715200,134030847)
    leaf_terms=(Fraction(1,96),Fraction(1,60),Fraction(2,75),
                Fraction(4,375),Fraction(11,2250))
    leaf=sum(leaf_terms)
    assert leaf==Fraction(499,7200)
    # Independent geometric computation of the t=0,...,3 terms.
    direct=Fraction(0)
    for t in range(4):
        x=5**t;h=max(1,(B//x).bit_length())
        if (h+t)%2!=1:h+=1
        direct+=Fraction(16,3*2**h*x)
    assert direct+Fraction(11,2250)==leaf
    tail=Fraction(7,64)+leaf
    assert tail==Fraction(2573,14400)
    U=small/(1-tail)
    assert U==Fraction(1006632960000,528394275823)
    assert U<required(7,2)==Fraction(3200,1677)
    assert U<required(6,3)==Fraction(1600,819)
    assert Fraction(4,3)<required(2,3)
    good5=prod(Fraction(p+1,p) for p in (3,7,13,19,31))
    assert good5==Fraction(40960,22971)<required(6,3)
    assert 2**3+1==9 and 2**5+1==3*11
    assert (11+1)%3==0
    assert (5**2+1)%13==0 and (2**6+1)%13==0 and (13+1)%7==0
    print("SEVEN_FREE_THREE_SOURCE_ELIGIBLE_PRIMES",d)
    print("SEVEN_FREE_GLOBAL_RECIPROCAL_TAIL",tail)
    print("SEVEN_FREE_GLOBAL_SUPPORT_PRODUCT_UPPER",U)
    print("SEVEN_FORCED_IF_A_ODD_OR_E_ODD_AND_E_GE_2_ARITHMETIC_ACCEPTED")
    print("ORIGINAL_H2_UNIFORM_DYADIC_BOUND_NOT_PROVED")
if __name__=="__main__":main()
