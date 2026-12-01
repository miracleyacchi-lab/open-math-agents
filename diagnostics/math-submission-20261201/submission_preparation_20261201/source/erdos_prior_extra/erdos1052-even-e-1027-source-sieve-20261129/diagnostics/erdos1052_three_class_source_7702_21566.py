#!/usr/bin/env python3
"""Exact witness certificate for ALL three e parity classes in the
original Erdős1052 H2 residual branch 8∤e.

If p is an ordinary odd prime with p | 2^d+1 and
3*13*79 | p+1, then for every odd t the dyadic exponent
a=d*t is incompatible with the original unitary-perfect balance:

e odd: 3|5^e+1 and 3|p+1 (source/successor collision);
e=2*odd: 13|5^e+1 and 13|p+1 (same);
e=4*odd: 313|5^e+1 -> 157 in P and
79|(157+1), also 79|p+1 (distinct successor collision).

The seed pairs (d,p)=(7702,30809),(21566,43133)
give TWO infinite dyadic families excluded in ALL e classes
of the actual H2 residual branch. The certificate uses only
standard-library exact primality, factorization and modular pow.
It is NOT the missing H2 upper bound on a.
"""
from math import isqrt, prod

SEEDS = ((7702,30809),(21566,43133))
D = (5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
R = (2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
     21,22,23,25,26,27,28,29,30,31,32)

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def factor(n):
    m=n; result=[]
    for d in range(2,isqrt(m)+1):
        if n%d:continue
        e=0
        while n%d==0:n//=d;e+=1
        result.append((d,e))
    if n>1:result.append((n,1))
    assert prod(p**e for p,e in result)==m
    assert all(prime(p) for p,e in result)
    return result

def h2_exponent_only(a,e):
    return (a>0 and e>=41 and e%8!=0
            and (e%2==0 or e%6==1)
            and all(e%(2*d)!=d for d in D)
            and all(e%l!=0 for l in (11071,11497,18013))
            and a%6 not in (3,5) and a%10!=5 and a%14!=7
            and all(a%2**(s+1)!=2**s for s in R))

def main():
    assert all(prime(p) for p in (3,7,13,79,157,313))
    assert 5**1+1==6 and 5**2+1==26 and 5**4+1==626
    assert 313+1==2*157 and 157+1==2*79
    for d,p in SEEDS:
        assert prime(p)
        assert d%4==2
        assert pow(2,d,p)==p-1
        assert (p+1)%(3*13*79)==0
        pp=factor(p+1)
        assert all(any(q==r and k==1 for q,k in pp) for r in (3,13,79))
        assert p!=157
        for t in (1,3,5,7,9,11,21):
            assert pow(2,d*t,p)==p-1
            for e in (1,2,4,44,46,73):
                if e%8==0:continue
                if e%2:
                    q,f=3,1
                elif e%4==2:
                    q,f=13,2
                else:
                    q,f=313,4
                assert pow(5,e,q)==q-1
                if q!=313:assert (p+1)%q==0
                else: assert (p+1)%79==0
        print("THREE_E_CLASS_SOURCE_COLLISION_WITNESS_ACCEPTED",d,p,pp)
        for e in (44,46,73):
            assert h2_exponent_only(d,e),(d,e)
            print("ORIGINAL_H2_EXPONENT_ONLY_SURVIVOR_EXCLUDED",d,e)
    print("ALL_8_NOT_DIVIDING_E_A7702_A21566_ODD_MULTIPLE_FAMILIES_EXCLUDED")
    print("NO_UNIFORM_DYADIC_A_UPPER_BOUND_CLAIMED")

if __name__=="__main__":
    main()
