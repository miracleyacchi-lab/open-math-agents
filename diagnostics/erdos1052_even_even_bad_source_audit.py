#!/usr/bin/env python3
"""Exact arithmetic checks for the even-even exceptional 3-parent source dichotomy.

The accompanying research note proves the ALL-EXPONENT statements. This
finite regression neither proves Erdős 1052 H2 nor replaces a Lean check.
"""
from math import prod, isqrt

EXCLUDED_T=set(range(2,20))|{21,22,23}|set(range(25,33))

def factor(n):
    assert n>=1
    orig=n;out={};p=2
    while p*p<=n:
        if n%p==0:
            k=0
            while n%p==0:
                n//=p;k+=1
            out[p]=k
        p+=1 if p==2 else 2
    if n>1:out[n]=out.get(n,0)+1
    assert prod(p**k for p,k in out.items())==orig
    return out

def v(n,p):
    k=0
    while n%p==0:
        n//=p;k+=1
    return k

def dyadic_source_signatures():
    checked=0
    examples=[]
    for a in range(2,41,2):
        F=factor(2**a+1)
        tau=F.get(5,0)
        # This parity identity holds even when source squarefreeness fails.
        bad=sum(k for p,k in F.items() if p!=5 and p%3==2)
        assert (tau+bad)%2==1
        if all(k==1 for p,k in F.items() if p!=5) and bad<=1:
            assert (bad==1)==(tau%2==0)
            checked+=1
            if bad==1:
                b=next(p for p in F if p!=5 and p%3==2)
                t=v(a,2)
                assert (b-1)%2**(t+1)==0
                assert v(b+1,2)==1
                examples.append((a,tau,b))
    assert (4,0,17) in examples
    assert (8,0,257) in examples
    assert (10,2,41) in examples
    assert (32,0,641) in examples
    assert not any(a==18 for a,t,b in examples)
    print("EXACT_DYADIC_SOURCE_SIGNATURES_ACCEPTED",checked,examples)

def check_known_solution():
    a,e=18,4
    P={3,7,11,13,19,37,79,109,157,313}
    assert prod(P)*2**a*5**e==146361946186458562560000
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    assert {p for p in P if p%3==2}=={11}
    b=11;tau=v(2**a+1,5)
    assert tau==1 and (2**a+1)%b!=0 and (5**e+1)%b!=0
    parents=[p for p in P if (p+1)%b==0]
    assert parents==[109] and 109+1==2*5*11
    assert (v(109+1,2)+v(109+1,5))%2==0
    assert sum(1 for p in P if (p+1)%3==0)==1
    print("KNOWN_EVEN_EVEN_BALANCE_ACCEPTED",a,e,"b",b,"parent",109)

def check_h2_large_root():
    T=[t for t in range(2,45) if t not in EXCLUDED_T]
    assert T==[20,24]+list(range(33,45))
    for t in (20,24):
        assert pow(2,t+1,3)==2
        assert (1+2**(t+1))%3!=2
        assert (1+2**(t+2))%3==2
        assert (1+2**(t+2))%5==0
    threshold=1+5*2**21
    assert threshold==10485761
    assert threshold%11==0
    assert 1+5*2**25>threshold and 1+2**34>threshold
    print("H2_FOUR_DIVIDES_A_EXCEPTIONAL_3_PARENT_GT",threshold,"ACCEPTED")

def negative_controls():
    assert 2**4+1==17 and (17+1)%9==0
    assert (2**32+1)%641==0 and 641+1==6*107
    assert factor(641)=={641:1} and factor(107)=={107:1}
    assert 107%3==2 and 641%72==65 and v(642,5)==0
    assert 257%72==41 and v(258,5)==0
    print("NEAR_MISS_CONTROLS_ACCEPTED")

if __name__=="__main__":
    dyadic_source_signatures()
    check_known_solution()
    check_h2_large_root()
    negative_controls()
    print("ERDOS1052_EVEN_EVEN_BAD_SOURCE_DICHOTOMY_EXACT_AUDIT_ACCEPTED")
    print("ORIGINAL_H2_ABSOLUTE_A_BOUND_NOT_PROVED")
