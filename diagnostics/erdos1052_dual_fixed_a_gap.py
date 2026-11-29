#!/usr/bin/env python3
"""Exact, standalone conditional bound on e for fixed dyadic exponent a.
Not a proof of original Erdos1052 H2, which needs uniform a bound.
"""
from fractions import Fraction
from itertools import combinations
from math import isqrt

def eta_sequence(a):
    assert isinstance(a,int) and a>=1
    C=Fraction(2**(a+1),2**a+1)
    d=C-1
    yield 0,None,d
    for k in range(1,a+1):
        r=2*C/d
        M=(r.numerator+r.denominator-1)//r.denominator
        assert M>=3
        d=min(d/2,Fraction(2**k,(2**a+1)*M**k))
        assert d>0
        yield k,M,d

def upper_e(a):
    C=Fraction(2**(a+1),2**a+1)
    d=list(eta_sequence(a))[-1][2]
    Z=C/d
    e=0
    p=1
    while Fraction(5*p+1)<=Z:
        p*=5
        e+=1
    assert Fraction(p+1)<=Z<Fraction(5*p+1)
    return e,d

def primes(limit):
    return [p for p in range(3,limit+1,2)
            if p!=5 and all(p%d for d in range(2,isqrt(p)+1))]

def v2(x):
    assert x>0
    return (x&-x).bit_length()-1

def check():
    for a in range(1,7):
        C=Fraction(2**(a+1),2**a+1)
        rows=list(eta_sequence(a))
        assert rows[0][2]==C-1
        for k,M,eta in rows[1:]:
            assert eta<=rows[k-1][2]/2
            assert M>=2*C/rows[k-1][2]
        E,eta=upper_e(a)
        print("a=",a,"e_upper=",E,"eta_denominator_bits=",eta.denominator.bit_length())
        if a<=5:
            ps=primes(79)
            cnt=0
            for k in range(a+1):
                for S in combinations(ps,k):
                    W=sum(v2(p+1) for p in S)
                    if W>a: continue
                    F=Fraction(1)
                    for p in S: F*=Fraction(p+1,p)
                    assert abs(F-C)>=rows[k][2] and F!=C,(a,k,S,F)
                    cnt+=1
            print("EXACT_LOCAL_GAP_CHECK_ACCEPTED",a,cnt)
    assert Fraction(4,3)*Fraction(6,5)==Fraction(8,5)
    assert Fraction(4,3)*Fraction(8,7)*Fraction(14,13)*Fraction(6,5)==Fraction(128,65)
    print("FIXED_A_UNIFORM_FIVE_EXPONENT_BOUND_EXACT_AUDIT_ACCEPTED")
    print("ORIGINAL_H2_UNIFORM_A_BOUND_NOT_PROVED")

if __name__=="__main__":
    check()
