#!/usr/bin/env python3
"""Exact forced support / five-adic pressure for residual a=22 cases.

Uses standard-library trial division only. Statements are conditional on
the unchanged Erdos1052 unitary-perfect balance, NOT proof of H2.
"""
from collections import deque
from math import isqrt

def prime(p):
    if p<2: return False
    if p==2: return True
    return p%2!=0 and all(p%d for d in range(3,isqrt(p)+1,2))

def odd_factors(n):
    fac=[]
    d=2
    while d*d<=n:
        if n%d==0:
            if d not in (2,5):fac.append(d)
            while n%d==0:n//=d
        d=3 if d==2 else d+2
    if n>1 and n not in (2,5):fac.append(n)
    return fac

def v(n,p):
    c=0
    while n%p==0: c+=1; n//=p
    return c

def forced(seed):
    roots=[397,2113,seed]
    assert 2**22+1==5*397*2113
    assert prime(seed) and seed in (3,313)
    assert (5**(1 if seed==3 else 4)+1)%seed==0
    q=deque(roots)
    seen=set()
    while q:
        p=q.popleft()
        if p in seen:continue
        assert prime(p)
        seen.add(p)
        q.extend(odd_factors(p+1))
    return seen

def main():
    cases=[
        ("odd",3,41,(15,4,7,6)),
        ("four_mod_eight",313,44,(19,5,3,13)),
    ]
    for name,seed,min_e,expect in cases:
        S=forced(seed)
        cost2=sum(v(p+1,2) for p in S)
        base5=v(2**22+1,5)+sum(v(p+1,5) for p in S)
        slots=22-cost2
        forcedmax=(min_e-base5+slots-1)//slots
        assert slots>0 and min_e>base5
        assert (cost2,base5,slots,forcedmax)==expect
        print(name,sorted(S),"v2_cost",cost2,"known_v5",base5,
              "remaining_slots",slots,"some_new_prime_v5_at_least",forcedmax,
              "minimum_prime",2*5**forcedmax-1)
    print("A22_FIVEADIC_PRESSURE_CERTIFICATES_ACCEPTED")

if __name__=="__main__":main()
