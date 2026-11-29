#!/usr/bin/env python3
"""Finite positive controls for an odd-e support-cardinality parity lemma.

Universal mathematical statement from the published balance and the
already accepted odd-e support restriction:
if e odd, |P| mod 2 == v5(2^a+1) mod 2
(and since a=2m with m odd, equals (1+v5(m)) mod 2).
This script tests known examples; it is NOT a proof of the general
statement, nor an Erdős 1052 solution or kernel verification.
"""
from math import prod

def vp(n,p):
    k=0
    while n%p==0:
        n//=p;k+=1
    return k

for a,e,P in ((2,1,(3,)),(6,1,(3,7,13))):
    assert a%4==2 and e%2==1 and 3 in P
    assert all(p==3 or p%3==1 for p in P)
    A,B=2**a+1,5**e+1
    lhs=A*B*prod(p+1 for p in P)
    rhs=2**(a+1)*5**e*prod(P)
    assert lhs==rhs
    assert sum(vp(p+1,2) for p in P)==a
    assert vp(A,5)+sum(vp(p+1,5) for p in P)==e
    assert all((vp(p+1,2)+vp(p+1,5))%2==1
               for p in P if p!=3)
    assert len(P)%2==vp(A,5)%2
    assert vp(A,5)==1+vp(a//2,5)
    print("ODD_E_SUPPORT_PARITY_POSITIVE_CONTROL",a,e,P,
          "cardinality",len(P),"v5_source",vp(A,5))
print("ODD_E_SUPPORT_PARITY_KNOWN_CONTROLS_ACCEPTED")
