#!/usr/bin/env python3
"""Exact finite controls for the complete at-most-one-S2-leaf classification.

The accompanying proof classifies all genuine balances (E) with at most one
S2 leaf as n=60 or n=87360. It uses ordinary-prime squarefreeness, tau<=2,
a coprime factorization, and the full U5=2 forest enumeration modulo5.
The infinite proof is in the note; finite substitutions do not replace it.
No third-party dependencies are required. This does not prove general H2.
"""
from math import isqrt, prod
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def audit_one_leaf_classification():
    # Exact order modulo125 proves tau>=3 would force a=50*odd.
    assert pow(2,100,125)==1
    assert pow(2,50,125)==124
    assert pow(2,20,125)==76
    assert prime(41) and prime(101)
    assert pow(2,50,41)==40 and pow(2,50,101)==100
    assert 41+1==2*3*7 and 101+1==2*3*17
    # These algebraic identities are proved for every odd s in the note.
    # Small substitutions audit index conventions and the three boundary cases.
    splits=[]
    from math import gcd
    for s in (1,3,5,7,9,11,13,19):
        A=2**s+1-2**((s+1)//2)
        B=2**s+1+2**((s+1)//2)
        assert A*B==2**(2*s)+1
        assert B-A==2**((s+3)//2)
        assert A%2 and B%2 and gcd(A,B)==1
        if s>=7:
            assert A>25 and B>25
        if s<=7:
            splits.append({'s':s,'a':2*s,'A':A,'B':B})
    assert 2**2+1==5
    assert 2**6+1==5*13 and 13+1==2*7 and 7+1==2**3
    assert 2**10+1==25*41 and 41+1==2*3*7
    # All possible U5=2 forests: one node, two roots, or a two-node chain.
    assert (2*3)%5==1  # the only-root residue is3 mod5
    assert (3+1)%5==4
    assert (2*4*4)%5==2 and (2*4*4)%5!=1  # two leaf roots impossible
    assert (2*4)%5==3 and (2*4)%5!=4  # two-node chain impossible
    assert 5**1+1==2*3 and 3+1==2**2
    cases=[]
    for a,e,P,n in [(2,1,{3},60),(6,1,{3,7,13},87360)]:
        assert all(prime(q) and q not in(2,5) for q in P)
        assert 2**a*5**e*prod(P)==n
        assert (2**a+1)*(5**e+1)*prod(q+1 for q in P)==2**(a+1)*5**e*prod(P)
        cases.append({'a':a,'e':e,'P':sorted(P),'n':n})
    return {'coprime_factorization_controls':splits,'one_leaf_solutions':cases}



def main():
    print(json.dumps(audit_one_leaf_classification(), indent=2))
    print('ONE_LEAF_CLASSIFICATION_ARITHMETIC_ACCEPTED')
    print('FINITE_AUDIT_SUPPORTS_PROOF_NOT_GENERAL_H2')


if __name__ == '__main__':
    main()
