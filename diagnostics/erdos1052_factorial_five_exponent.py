#!/usr/bin/env python3
"""Exact checks of e <= (a+4)*a! for the 5-only-repeated-odd-prime balance.
The all-prime mathematical proof is in ERDOS1052_FACTORIAL_E_BOUND_20261129.md.
This is NOT a proof of original Erdos1052 H2's uniform a-bound.
"""
from fractions import Fraction
from math import factorial, prod

def B_exact(a):
    B=2
    for k in range(1,a+1):
        B=k*B+a+1+2*k
    return B

def earlier_exact_eta_e(a):
    C=Fraction(2**(a+1),2**a+1)
    eta=C-1
    for k in range(1,a+1):
        x=2*C/eta
        M=(x.numerator+x.denominator-1)//x.denominator
        eta=min(eta/2,Fraction(2**k,(2**a+1)*M**k))
    cap=C/eta
    e=0
    v=1
    while 5*v+1<=cap:
        e+=1
        v*=5
    assert v+1<=cap<5*v+1
    return eta,e

def distinct_prime_factors(n):
    assert n>=1
    ans=set()
    d=2
    while d*d<=n:
        if n%d==0:
            ans.add(d)
            while n%d==0: n//=d
        d+=1
    if n>1:ans.add(n)
    return ans

def full_source_closure(a,e):
    P=(distinct_prime_factors(2**a+1)|distinct_prime_factors(5**e+1))-{2,5}
    while True:
        new=set(P)
        for p in P:
            new|=distinct_prime_factors(p+1)-{2,5}
        if new==P:return P
        P=new

def audit():
    assert Fraction(1)+1+Fraction(1,2)+Fraction(1,6)/(1-Fraction(1,4))==Fraction(49,18)<Fraction(11,4)
    for a in range(1,101):
        B=B_exact(a)
        assert B<(2*a+8)*factorial(a),(a,B)
        if a<=6:
            eta,E=earlier_exact_eta_e(a)
            assert eta>=Fraction(1,2**B)
            assert E<=(a+4)*factorial(a)
            print(f"a={a} exact_E={E} factorial_E={(a+4)*factorial(a)} B={B}")
    for a,e,n in [(2,1,60),(6,1,87360),(18,4,146361946186458562560000)]:
        P=full_source_closure(a,e)
        assert 2**a*5**e*prod(P)==n
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        print(f"KNOWN_SOLUTION_CONTROL a={a} e={e} |P|={len(P)} OK")
    print("FACTORIAL_FIVE_EXPONENT_EXACT_AUDIT_ACCEPTED")
    print("ORIGINAL_H2_UNIFORM_A_BOUND_NOT_PROVED")

if __name__=="__main__":
    audit()
