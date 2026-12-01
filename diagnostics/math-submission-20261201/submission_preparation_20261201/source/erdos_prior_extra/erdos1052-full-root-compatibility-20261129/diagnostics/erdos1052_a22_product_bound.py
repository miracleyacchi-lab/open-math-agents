#!/usr/bin/env python3
"""Exact rational bound eliminating last a=22 cases, conditional on
the unchanged Erdős1052 unitary-perfect identity.
No probabilistic primality, floating-point comparisons or SymPy.
NOT the official H2 upper bound.
"""
from fractions import Fraction
from math import isqrt
from collections import deque

def prime(n):
    if n<2:return False
    if n==2:return True
    return n%2!=0 and all(n%d for d in range(3,isqrt(n)+1,2))

def factors(n):
    out=[];d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d=3 if d==2 else d+2
    if n>1:out.append(n)
    assert all(prime(p) for p in out)
    return out

def v(n,p):
    c=0
    while n%p==0:n//=p;c+=1
    return c

def forced(seed):
    assert (1<<22)+1==5*397*2113
    d=1 if seed==3 else 4
    assert prime(seed) and pow(5,d,seed)==seed-1
    q=deque([397,2113,seed]);S=set()
    while q:
        p=q.popleft()
        if p in S:continue
        assert prime(p)
        S.add(p)
        q.extend(r for r in factors(p+1) if r not in (2,5))
    return S

def product(S):
    z=Fraction(1)
    for p in S:
        assert prime(p)
        z*=Fraction(p+1,p)
    return z

def smallest_allowed(S,count,odd_e):
    selected=[]
    for p in range(3,500):
        if prime(p) and p not in S and p!=5 and (not odd_e or p%3==1):
            selected.append(p)
            if len(selected)==count:break
    assert len(selected)==count
    return selected

def main():
    # e >= 5 makes the exact identity's RHS product at least this.
    lower=Fraction(2**23*5**5,(2**22+1)*(5**5+1))
    checks=(
        ("odd",3,{3,7,19,151,199,397,2113},15,4,7,
         [13,31,37,43,61,67,73],
         Fraction(834532278272000,419711205539847)),
        ("four_mod_eight",313,{7,19,79,151,157,199,313,397,2113},
         19,5,3,[3,11,13],Fraction(73400320000,37546579499)),
    )
    for name,seed,S,w2,w5,slots,extras,U in checks:
        assert forced(seed)==S
        assert sum(v(p+1,2) for p in S)==w2
        assert v((1<<22)+1,5)+sum(v(p+1,5) for p in S)==w5
        assert 22-w2==slots
        assert smallest_allowed(S,slots,name=="odd")==extras
        assert product(S)*product(extras)==U
        assert U<lower,(name,U,lower)
        print("A22_PRODUCT_BOUND_ACCEPTED",name,"U=",U,
              "below_lower_target=",lower,"slots=",slots,
              "extra_candidate_primes=",extras)
    print("A22_TWO_REMAINING_CASES_EXCLUDED_BY_EXACT_RATIONAL_BOUNDS")

if __name__=="__main__":main()
