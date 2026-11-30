#!/usr/bin/env python3
"""Exact controls for infinite prime-chain irrationality and fixed-e bounds.

The proof of the fixed-e, at-most-one-S2-leaf bound uses uniform chain tail
bounds, stabilized subsequences, and irrationality of an infinite
pure-dyadic prime-chain product. These finite arithmetic controls do not
replace those proofs and do not prove general H2.
The separate one-leaf-classification audit records the stronger elementary
classification n=60 or n=87360. Standard library only.
"""
from fractions import Fraction as F
from math import isqrt, prod
import json


def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


def affine_block(period):
    assert period and all(isinstance(u,int) and u>=1 for u in period)
    A,B = 1,0
    for u in period:
        A *= 2**u
        B = 2**u*B+1
    assert A == 2**sum(period)
    assert B == sum(2**sum(period[j+1:]) for j in range(len(period)))
    assert 1 <= B <= A-1
    return A,B


def periodic_obstruction(p,period):
    assert prime(p) and p%2
    A,B = affine_block(period)
    x = 0
    return_blocks = None
    for T in range(1,p+1):
        x = (A*x-B)%p
        if x==0:
            return_blocks = T
            break
    assert return_blocks is not None

    q = p
    s = 0
    delta = F()
    abundance = F(1)
    block_values = [p]
    for block in range(return_blocks):
        before = q
        for u in period:
            prev = q
            q = 2**u*prev-1
            assert q>prev
            s += u
            delta += F(1,2**s)
            abundance *= F(q+1,q)
            assert F(q,2**s) == p-delta
            assert abundance == F(2**s*p,q) == F(p)/(p-delta)
        assert q == A*before-B
        block_values.append(q)
    assert q%p==0 and q>p
    return {
        'starting_prime':p,'period':list(period),'A':A,'B':B,
        'blocks_until_same_prime_divides':return_blocks,
        'later_value':str(q),'cofactor':str(q//p),
        'forced_composite':True
    }


def audit_tail_bounds():
    controls = [
        (3,[(1,0),(2,0),(1,0),(3,0)]),
        (7,[(1,0)]),
        (13,[(2,1),(1,0),(1,2),(3,0)]),
        (19,[(1,0),(2,3),(1,0),(1,0)])
    ]
    for leaf,steps in controls:
        qs=[leaf]
        for u,v in steps:
            assert u>=1 and v>=0
            qs.append(2**u*5**v*qs[-1]-1)
        full=prod((F(q+1,q) for q in qs),start=F(1))
        assert full<=F(leaf+1,leaf-1)
        for j,q in enumerate(qs):
            prefix=prod((F(p+1,p) for p in qs[:j+1]),start=F(1))
            tail=prod((F(p+1,p) for p in qs[j+1:]),start=F(1))
            assert F(1)<=tail<=F(q,q-1)
            assert prefix<=full<=prefix*F(q,q-1)
            if j+1<len(qs):
                first=qs[j+1]
                assert tail<=F(first+1,first-1)
        for j in range(len(qs)):
            for r in range(1,len(qs)-j):
                assert qs[j+r]>=2**r*(qs[j]-1)+1
    # Genuine n=87360: S2 is the one-leaf chain 13 -> 7.
    a,e,m,k=6,1,2,1
    C=F(5**k,2**m)
    S2=[7,13]
    assert F(8,7)*F(14,13)==C/(1+F(1,2**a))
    assert 13+1==2*7 and 7+1==2**3
    assert (2**a+1)*(5**e+1)*4*8*14==2**(a+1)*5**e*3*7*13
    # Finite odd-prime products have odd reduced denominators.
    finite=prod((F(q+1,q) for q in S2),start=F(1))
    assert finite.denominator%2==1
    assert C.denominator==2**m and finite!=C
    return True




def main():
    rows=[]
    for p,period in [
        (3,(1,)),(3,(2,)),(3,(1,2)),(5,(2,1)),(7,(1,)),
        (11,(3,1,2)),(13,(2,3)),(31,(1,2,1))
    ]:
        rows.append(periodic_obstruction(p,period))
    print(json.dumps({'periodic_exponent_obstructions':rows},indent=2))

    # Integer sequence: rational product is possible after primality fails.
    q0=3
    q1=4*q0-1
    q2=4*q1-1
    q3=4*q2-1
    assert [q1,q2,q3] == [11,43,171]
    assert prime(q1) and prime(q2) and not prime(q3)
    assert q3 == 3*57
    A,B=affine_block((2,))
    delta_infinite=F(B,A-1)
    limit=F(q0)/(q0-delta_infinite)
    assert delta_infinite == F(1,3) and limit == F(9,8)
    print('INTEGER_SEQUENCE_RATIONAL_LIMIT_CONTROL',str(limit))
    print('PERIODIC_PRIME_CHAIN_OBSTRUCTIONS_ACCEPTED')
    assert audit_tail_bounds()
    print('UNIFORM_CHAIN_TAIL_BOUNDS_ACCEPTED')
    print('FIXED_E_ONE_LEAF_KNOWN_SOLUTION_CONTROL_ACCEPTED')
    print('FINITE_AUDIT_SUPPORTS_PROOFS_NOT_GENERAL_H2')


if __name__=='__main__':
    main()

