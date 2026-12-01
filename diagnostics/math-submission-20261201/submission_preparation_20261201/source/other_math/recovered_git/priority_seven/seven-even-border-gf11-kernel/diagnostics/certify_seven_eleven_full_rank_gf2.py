#!/usr/bin/env python3
"""Independent exact GF(2) full-rank audit for a 7 x 11 x 11 tensor tangent.

Uses 32 rank-one points: 25 original 7x9x9 points padded by two zeros
on each 11-axis, plus seven new points. Every entry is reconstructed
directly from the factor words; no right-inverse data or border-matrix
source is imported. The 847x928 binary tangent is checked by exact
Gaussian elimination. This is NOT a Lean kernel proof of the conjecture.
"""
from __future__ import annotations

BASE_X = (0x28,0x5,0x48,0x19,0x43,0x21,0x4,0x2a,0x11,0x8,0x10,0x12,0x15,0x2,0x30,0x50,0x40,0x44,0x60,0x20,0x1c,0x14,0x22,0x42,0x1)
BASE_Y = (0xc4,0x3,0x80,0x24,0x54,0x10,0xa0,0x15,0x1a4,0x41,0x2,0x100,0x4e,0x12,0x20,0x4,0xc0,0x113,0x19,0x1,0x8,0x34,0x140,0x188,0xa8)
BASE_Z = (0x14,0x2,0x81,0x100,0x1,0x108,0x124,0x8,0x40,0x22,0x101,0x30,0x160,0x10,0x90,0x80,0x8,0x1c,0x2,0x88,0x40,0x20,0xc0,0x4,0x3)
NEW_X = (125,70,95,111,88,89,126)
NEW_Y = (1291,138,169,630,1998,1597,1387)
NEW_Z = (1474,1246,73,259,427,1677,1361)

def rank_gf2(rows: list[int]) -> int:
    pivots: dict[int, int] = {}
    for original in rows:
        r = original
        while r:
            k = r.bit_length() - 1
            if k not in pivots:
                pivots[k] = r
                break
            r ^= pivots[k]
    return len(pivots)

def full_tangent_rows() -> list[int]:
    # Padding by two new initial coordinates ensures the old 25 factor
    # triples have zeros on new positions (coordinate 0 and 1).
    xx = BASE_X + NEW_X
    yy = tuple(y << 2 for y in BASE_Y) + NEW_Y
    zz = tuple(z << 2 for z in BASE_Z) + NEW_Z
    assert len(xx) == len(yy) == len(zz) == 32
    assert all(x.bit_length() <= 7 for x in xx)
    assert all(y.bit_length() <= 11 for y in yy)
    assert all(z.bit_length() <= 11 for z in zz)
    rows: list[int] = []
    for i in range(7):
        for j in range(11):
            for k in range(11):
                word = 0
                for t in range(32):
                    slot = 29*t
                    if (yy[t] >> j) & 1 and (zz[t] >> k) & 1:
                        word |= 1 << (slot + i)
                    if (xx[t] >> i) & 1 and (zz[t] >> k) & 1:
                        word |= 1 << (slot + 7 + j)
                    if (xx[t] >> i) & 1 and (yy[t] >> j) & 1:
                        word |= 1 << (slot + 18 + k)
                rows.append(word)
    return rows

def main() -> None:
    rows = full_tangent_rows()
    assert len(rows) == 7*11*11 == 847
    assert all(row.bit_length() <= 32*(7+11+11) for row in rows)
    rank = rank_gf2(rows)
    assert rank == len(rows), f"Rank deficient: {rank} < {len(rows)}"
    predicted = (7*11*11 + (7+11+11-2) - 1)//(7+11+11-2)
    assert predicted == 32
    print("DIRECT_SEVEN_ELEVEN_GF2_TANGENT_FULL_RANK_VERIFIED")
    print(f"rows={len(rows)} cols={32*(7+11+11)} rank={rank} r={predicted}")
    print("LEAN_KERNEL_ACCEPTANCE_NOT_CLAIMED")

if __name__ == "__main__":
    main()
