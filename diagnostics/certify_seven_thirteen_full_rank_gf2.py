#!/usr/bin/env python3
"""Independently reproduce exact GF(2) rank for 7 x 13 x 13 tangent.

39 explicit binary rank-one points: 25 old 7x9 padded with four zeros,
7 factors extending to 7x11 padded with two zeros, plus 7 new factors.
The 1183x1287 tangent matrix is reconstructed from literal factor data;
pure-Python GF(2) integer row elimination verifies complete row rank.
This computation is NOT a Lean kernel-accepted proof of the infinite conjecture.
"""
from __future__ import annotations

BASE_X = (0x28,0x5,0x48,0x19,0x43,0x21,0x4,0x2a,0x11,0x8,0x10,0x12,0x15,0x2,0x30,0x50,0x40,0x44,0x60,0x20,0x1c,0x14,0x22,0x42,0x1)
BASE_Y = (0xc4,0x3,0x80,0x24,0x54,0x10,0xa0,0x15,0x1a4,0x41,0x2,0x100,0x4e,0x12,0x20,0x4,0xc0,0x113,0x19,0x1,0x8,0x34,0x140,0x188,0xa8)
BASE_Z = (0x14,0x2,0x81,0x100,0x1,0x108,0x124,0x8,0x40,0x22,0x101,0x30,0x160,0x10,0x90,0x80,0x8,0x1c,0x2,0x88,0x40,0x20,0xc0,0x4,0x3)
MID_X = (125,70,95,111,88,89,126)
MID_Y = (1291,138,169,630,1998,1597,1387)
MID_Z = (1474,1246,73,259,427,1677,1361)
NEW_X = (68,75,32,23,26,59,109)
NEW_Y = (7909,603,2257,1713,5414,5335,5619)
NEW_Z = (2855,3873,1762,4466,43,4025,5966)

def rank_mod2(words: list[int]) -> int:
    pivots: dict[int,int] = {}
    for w in words:
        while w:
            p = w.bit_length() - 1
            if p in pivots:
                w ^= pivots[p]
            else:
                pivots[p] = w
                break
    return len(pivots)

def tangent() -> list[int]:
    # Existing coordinates always occupy the final 9, then final 11, axes.
    x = BASE_X + MID_X + NEW_X
    y = tuple(v<<4 for v in BASE_Y) + tuple(v<<2 for v in MID_Y) + NEW_Y
    z = tuple(v<<4 for v in BASE_Z) + tuple(v<<2 for v in MID_Z) + NEW_Z
    assert len(x) == len(y) == len(z) == 39
    assert all(v.bit_length()<=7 for v in x)
    assert all(v.bit_length()<=13 for v in y+z)
    rows = []
    for i in range(7):
        for j in range(13):
            for k in range(13):
                bits = 0
                for t in range(39):
                    off = t*33
                    if (y[t]>>j)&1 and (z[t]>>k)&1:
                        bits |= 1<<(off+i)
                    if (x[t]>>i)&1 and (z[t]>>k)&1:
                        bits |= 1<<(off+7+j)
                    if (x[t]>>i)&1 and (y[t]>>j)&1:
                        bits |= 1<<(off+20+k)
                rows.append(bits)
    return rows

def main() -> None:
    rows=tangent()
    assert len(rows)==7*13*13==1183
    assert all(v.bit_length()<=39*33 for v in rows)
    rank=rank_mod2(rows)
    assert rank==1183,f"GF(2) row rank deficient: {rank}"
    r=(7*13*13 + (7+13+13-2)-1)//(7+13+13-2)
    assert r==39
    print("DIRECT_SEVEN_THIRTEEN_GF2_TANGENT_FULL_RANK_VERIFIED")
    print(f"rows={len(rows)} cols={39*33} rank={rank} r={r}")
    print("LEAN_KERNEL_ACCEPTANCE_NOT_CLAIMED")

if __name__=="__main__":
    main()
