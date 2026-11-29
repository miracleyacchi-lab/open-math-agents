#!/usr/bin/env python3
"""Exact GF(3) tangent-rank certificate for a 7×9×26 tensor at rank 41.

41 literal base-three factor triples. Reconstructs the full 1638×1722
tangent Jacobian from the literal factors, and performs characteristic-3
row elimination using two packed bitsets for nonzero residues.
No NumPy, random sampling, approximate arithmetic or external packages.
A full row rank mod 3 implies a nonzero integral minor over ℂ.
This is a finite mathematical certificate, NOT Lean kernel acceptance.
"""
from __future__ import annotations
import json
from pathlib import Path

FACTOR_FILE = Path(__file__).with_name("seven_nine_twenty_six_gf3_factors.json")

def digits(value:int, count:int)->tuple[int,...]:
    assert isinstance(value,int) and 0<=value<3**count
    return tuple((value//(3**i))%3 for i in range(count))

def ternary_add(a1:int,a2:int,b1:int,b2:int)->tuple[int,int]:
    # Disjoint bit masks represent entries 1 and 2; absent bits are 0.
    a0=~(a1|a2)
    b0=~(b1|b2)
    one=(a1&b0)|(a0&b1)|(a2&b2)
    two=(a2&b0)|(a0&b2)|(a1&b1)
    assert (one&two)==0
    return one,two

def packed_tangent_rows(points):
    a,b,c=7,9,26
    stride=a+b+c
    for i in range(a):
        for j in range(b):
            for k in range(c):
                ones=twos=0
                for t,(x,y,z) in enumerate(points):
                    off=t*stride
                    for at,val in ((off+i,y[j]*z[k]%3),
                                   (off+a+j,x[i]*z[k]%3),
                                   (off+a+b+k,x[i]*y[j]%3)):
                        if val==1: ones |= 1<<at
                        elif val==2: twos |= 1<<at
                assert (ones&twos)==0
                yield ones,twos

def rank_gf3(rows):
    basis={}
    for one,two in rows:
        while one|two:
            pivot=(one|two).bit_length()-1
            old=basis.get(pivot)
            if old is None:
                if (two>>pivot)&1:
                    one,two=two,one  # normalize leading coefficient 2 to 1
                basis[pivot]=(one,two)
                break
            if (one>>pivot)&1:
                b1,b2=old[1],old[0]  # subtract a unit pivot: +2*old
            else:
                b1,b2=old          # subtract two times pivot: +old
            one,two=ternary_add(one,two,b1,b2)
    return len(basis)

def main():
    raw=json.loads(FACTOR_FILE.read_text(encoding="utf-8"))
    assert len(raw)==41
    points=[(digits(x,7),digits(y,9),digits(z,26)) for x,y,z in raw]
    assert all(len(x)==7 and len(y)==9 and len(z)==26 for x,y,z in points)
    # Exhaustively check the three coefficients' packed group law.
    for a in range(3):
        for b in range(3):
            one,two=ternary_add(int(a==1),int(a==2),int(b==1),int(b==2))
            assert (one+2*two)==(a+b)%3
    rank=rank_gf3(packed_tangent_rows(points))
    expected=(7*9*26 + (7+9+26-2)-1)//(7+9+26-2)
    assert expected==41
    assert rank==7*9*26, f"rank {rank} < 1638"
    print("SEVEN_NINE_TWENTY_SIX_GF3_TANGENT_FULL_RANK_VERIFIED")
    print("rows=1638 cols=1722 rank=1638 rank_one_terms=41")
    print("LEAN_KERNEL_ACCEPTANCE_NOT_CLAIMED")

if __name__=="__main__":
    main()
