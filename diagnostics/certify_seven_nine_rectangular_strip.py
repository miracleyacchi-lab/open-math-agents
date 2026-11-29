#!/usr/bin/env python3
"""Exact self-contained GF(2) rank certificate for all 7x9xc, 9<=c<=25.

Rebuilds every tangent Jacobian directly from literal factor triples.
Steps either reset to an independently found full witness or extend
the previous factors by one new coordinate plus 0/1 extra points.

No randomness, floating point, NumPy or precomputed ranks in the audit.
The untrusted factor data are mathematically validated by full GF(2)
row elimination at the dimension-count ceiling. Not Lean acceptance.
"""
from __future__ import annotations
import json
from pathlib import Path

DATA = Path(__file__).with_name("seven_nine_rectangular_strip_factors.json")

def predicted_r(c: int) -> int:
    numerator=7*9*c
    denominator=7+9+c-2
    return (numerator+denominator-1)//denominator

def get_factors(step: dict, previous):
    if "full" in step:
        return [tuple(map(int,p)) for p in step["full"]]
    digits=step["bits"]
    assert len(digits)==len(previous)
    assert set(digits)<=set("01")
    new=[(x,y,2*z+int(digits[t]))
         for t,(x,y,z) in enumerate(previous)]
    return new+[tuple(map(int,p)) for p in step["extra"]]

def packed_tangent_rows(c: int, factors) -> list[int]:
    rows=[]
    stride=7+9+c
    for i in range(7):
        for j in range(9):
            for k in range(c):
                word=0
                for t,(x,y,z) in enumerate(factors):
                    start=t*stride
                    if (y>>j)&1 and (z>>k)&1:
                        word |= 1 << (start+i)
                    if (x>>i)&1 and (z>>k)&1:
                        word |= 1 << (start+7+j)
                    if (x>>i)&1 and (y>>j)&1:
                        word |= 1 << (start+16+k)
                rows.append(word)
    return rows

def exact_rank(rows: list[int]) -> int:
    pivots:dict[int,int]={}
    for row in rows:
        while row:
            k=row.bit_length()-1
            if k not in pivots:
                pivots[k]=row
                break
            row ^= pivots[k]
    return len(pivots)

def verify_right_inverse(rows: list[int], total_cols: int) -> None:
    """Full GF(2) right inverse, checked against every standard basis vector."""
    num_rows=len(rows)
    cols=[0]*total_cols
    for i,row in enumerate(rows):
        while row:
            bit=row & -row
            cols[bit.bit_length()-1] |= 1<<i
            row ^= bit
    basis:dict[int,tuple[int,int]]={}
    for j,column in enumerate(cols):
        word=column
        coeff=1<<j
        while word:
            k=word.bit_length()-1
            if k in basis:
                x,y=basis[k]
                word ^= x
                coeff ^= y
            else:
                basis[k]=(word,coeff)
                break
    assert len(basis)==num_rows
    for i in range(num_rows):
        remaining=1<<i
        mask=0
        while remaining:
            k=remaining.bit_length()-1
            pivot,coeff=basis[k]
            remaining ^= pivot
            mask ^= coeff
        product=0
        while mask:
            bit=mask & -mask
            product ^= cols[bit.bit_length()-1]
            mask ^= bit
        assert product==1<<i, f"AB != I at basis row {i}"

def main() -> None:
    saved=json.loads(DATA.read_text(encoding="utf-8"))
    assert saved["format"]=="7x9xc"
    steps=saved["steps"]
    assert [s["width"] for s in steps]==list(range(9,26))
    factors=[]
    for s in steps:
        c=s["width"]
        factors=get_factors(s,factors)
        assert len(factors)==predicted_r(c),(c,len(factors),predicted_r(c))
        assert all(0<=x<128 and 0<=y<512 and 0<=z<(1<<c)
                   for x,y,z in factors)
        rows=packed_tangent_rows(c,factors)
        cols=len(factors)*(7+9+c)
        assert len(rows)==63*c and all(v.bit_length()<=cols for v in rows)
        rank=exact_rank(rows)
        assert rank==63*c,(c,rank,63*c)
        print(f"GF2_TANGENT_EXACT 7x9x{c}: {len(rows)}x{cols} rank={rank} r={len(factors)}",flush=True)
        # Independently reconstruct a genuine right inverse for the
        # newly discovered odd-width one-axis extensions.
        if c in (10,11,24,25):
            verify_right_inverse(rows,cols)
            print(f"RIGHT_INVERSE_VERIFIED 7x9x{c} entries={len(rows)**2}",flush=True)
    print("SEVENTEEN_RECTANGULAR_OR_SQUARE_FORMATS_FINITE_GF2_VERIFIED")
    print("FULL_FRIEDLAND_CONJECTURE_NOT_CLAIMED")

if __name__=="__main__":
    main()
