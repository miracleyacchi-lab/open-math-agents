#!/usr/bin/env python3
"""Exact GF(2) 7x15 -> 7x17 border and direct 7x17 tangent audit.

Uses 45 literal binary rank-one base factors and seven new factors.
Proves full GF(2) rank of the 448x467 border Jacobian and also,
independently, all 2023 tangent rows in the full 2023x2132 matrix.
Pure Python integers, exact elimination, no search and no external data.
These are arithmetic audits, not Lean kernel verdicts.
"""
from __future__ import annotations

BASE_X = (25, 60, 66, 59, 118, 44, 32, 13, 35, 48, 114, 96, 112, 18, 24, 110, 93, 98, 5, 82, 27, 101, 104, 113, 38, 58, 87, 90, 20, 99, 109, 64, 7, 103, 14, 117, 72, 57, 30, 11, 6, 91, 83, 3, 9)
BASE_Y = (32182, 14117, 3286, 29632, 19483, 16499, 493, 32316, 29461, 18918, 12377, 6686, 18800, 9354, 13942, 6236, 6540, 23250, 1108, 1420, 8394, 29422, 30078, 20108, 24122, 27432, 3777, 4182, 12939, 2082, 7381, 18815, 321, 9254, 1782, 26546, 31883, 6113, 31752, 14699, 4328, 5576, 26308, 29104, 14746)
BASE_Z = (7773, 10080, 969, 16582, 1948, 5989, 5437, 14466, 10972, 16373, 17581, 9561, 22025, 15193, 20544, 31315, 29853, 9061, 8444, 23439, 2202, 10283, 24041, 31342, 2781, 25637, 17340, 6773, 30568, 22669, 23216, 24567, 30242, 31009, 10194, 17495, 31761, 3774, 32382, 20687, 16203, 31312, 6097, 20354, 21101)
NEW_X = (102, 50, 52, 69, 60, 33, 62)
NEW_Y = (83406, 22967, 46149, 26194, 42833, 59967, 17905)
NEW_Z = (121635, 73573, 84729, 122429, 74546, 87519, 120127)

def rank_gf2(rows: list[int]) -> int:
    pivots: dict[int, int] = {}
    for row in rows:
        while row:
            p=row.bit_length()-1
            if p in pivots:
                row^=pivots[p]
            else:
                pivots[p]=row
                break
    return len(pivots)

def bit(data:tuple[int,...],t:int,i:int)->bool:
    return bool((data[t]>>i)&1)

def border_rows() -> list[int]:
    rows=[]
    for i in range(7):
        for j in range(17):
            for k in range(17):
                if j>=2 and k>=2:
                    continue
                row=0
                for t in range(7):
                    s=t*41
                    if bit(NEW_Y,t,j) and bit(NEW_Z,t,k):row|=1<<(s+i)
                    if bit(NEW_X,t,i) and bit(NEW_Z,t,k):row|=1<<(s+7+j)
                    if bit(NEW_X,t,i) and bit(NEW_Y,t,j):row|=1<<(s+24+k)
                s=7*41
                if j<2 and k>=2:
                    for t in range(45):
                        if bit(BASE_X,t,i) and bit(BASE_Z,t,k-2):
                            row|=1<<(s+4*t+j)
                if j>=2 and k<2:
                    for t in range(45):
                        if bit(BASE_X,t,i) and bit(BASE_Y,t,j-2):
                            row|=1<<(s+4*t+2+k)
                rows.append(row)
    return rows

def tangent_rows() -> list[int]:
    x=BASE_X+NEW_X
    y=tuple(v<<2 for v in BASE_Y)+NEW_Y
    z=tuple(v<<2 for v in BASE_Z)+NEW_Z
    assert len(x)==len(y)==len(z)==52
    rows=[]
    for i in range(7):
        for j in range(17):
            for k in range(17):
                row=0
                for t in range(52):
                    s=t*41
                    if bit(y,t,j) and bit(z,t,k):row|=1<<(s+i)
                    if bit(x,t,i) and bit(z,t,k):row|=1<<(s+7+j)
                    if bit(x,t,i) and bit(y,t,j):row|=1<<(s+24+k)
                rows.append(row)
    return rows

def expected(m:int)->int:
    n=7*m*m;d=7+2*m-2
    return (n+d-1)//d

def main()->None:
    assert len(BASE_X)==len(BASE_Y)==len(BASE_Z)==45
    assert len(NEW_X)==len(NEW_Y)==len(NEW_Z)==7
    assert all(x.bit_length()<=7 for x in BASE_X+NEW_X)
    assert all(y.bit_length()<=15 for y in BASE_Y+BASE_Z)
    assert all(v.bit_length()<=17 for v in NEW_Y+NEW_Z)
    border=border_rows()
    assert len(border)==7*(17*17-15*15)==448
    assert all(x.bit_length()<=7*41+45*4 for x in border)
    brank=rank_gf2(border)
    assert brank==448,f"border rank {brank}"
    print("SEVEN_FIFTEEN_TO_SEVENTEEN_BORDER_GF2_VERIFIED rows=448 cols=467 rank=448")
    full=tangent_rows()
    assert len(full)==7*17*17==2023
    assert all(x.bit_length()<=52*41 for x in full)
    frank=rank_gf2(full)
    assert frank==2023,f"full tangent rank {frank}"
    assert expected(15)==45 and expected(17)==52
    print("SEVEN_SEVENTEEN_GF2_TANGENT_FULL_RANK_VERIFIED rows=2023 cols=2132 rank=2023")
    assert all(expected(15+2*t)==45+7*t for t in range(35))
    assert expected(85)==289 and 45+7*35==290
    print("DIMENSION_CEILINGS_7xODD_SQUARES_15_TO_83_MATCH_45_PLUS_7T")
    print("LEAN_KERNEL_CERTIFICATION_OF_NEW_BORDER_NOT_CLAIMED")

if __name__=="__main__":
    main()
