#!/usr/bin/env python3
"""Independent GF(2) exact row-rank certificate for 7x15x15.

The 1575x1665 tangent matrix is generated from 45 explicit binary
factor triples. Exact integer XOR row elimination verifies rank 1575.
No floats, randomness, external packages, imported witnesses or
untrusted lookup tables. This is a finite mathematical certificate, not
an accepted Lean proof of the general Friedland conjecture.
"""
from __future__ import annotations

XX = (25, 60, 66, 59, 118, 44, 32, 13, 35, 48, 114, 96, 112, 18, 24, 110, 93, 98, 5, 82, 27, 101, 104, 113, 38, 58, 87, 90, 20, 99, 109, 64, 7, 103, 14, 117, 72, 57, 30, 11, 6, 91, 83, 3, 9)
YY = (32182, 14117, 3286, 29632, 19483, 16499, 493, 32316, 29461, 18918, 12377, 6686, 18800, 9354, 13942, 6236, 6540, 23250, 1108, 1420, 8394, 29422, 30078, 20108, 24122, 27432, 3777, 4182, 12939, 2082, 7381, 18815, 321, 9254, 1782, 26546, 31883, 6113, 31752, 14699, 4328, 5576, 26308, 29104, 14746)
ZZ = (7773, 10080, 969, 16582, 1948, 5989, 5437, 14466, 10972, 16373, 17581, 9561, 22025, 15193, 20544, 31315, 29853, 9061, 8444, 23439, 2202, 10283, 24041, 31342, 2781, 25637, 17340, 6773, 30568, 22669, 23216, 24567, 30242, 31009, 10194, 17495, 31761, 3774, 32382, 20687, 16203, 31312, 6097, 20354, 21101)

def build_tangent() -> list[int]:
    assert len(XX) == len(YY) == len(ZZ) == 45
    assert all(0 <= w < (1 << 7) for w in XX)
    assert all(0 <= w < (1 << 15) for w in YY + ZZ)
    rows: list[int] = []
    for i in range(7):
        for j in range(15):
            for k in range(15):
                word = 0
                for t in range(45):
                    start = 37*t
                    if ((YY[t] >> j) & 1) and ((ZZ[t] >> k) & 1):
                        word |= 1 << (start+i)
                    if ((XX[t] >> i) & 1) and ((ZZ[t] >> k) & 1):
                        word |= 1 << (start+7+j)
                    if ((XX[t] >> i) & 1) and ((YY[t] >> j) & 1):
                        word |= 1 << (start+22+k)
                rows.append(word)
    return rows

def rank_gf2(rows: list[int]) -> int:
    pivots: dict[int, int] = {}
    for source in rows:
        row = source
        while row:
            p = row.bit_length()-1
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
    return len(pivots)

def main() -> None:
    rows = build_tangent()
    assert len(rows) == 7*15*15 == 1575
    assert all(w.bit_length() <= 45*37 for w in rows)
    rank = rank_gf2(rows)
    assert rank == 1575, f"GF2 rank={rank} != 1575"
    predicted = (7*15*15 + (7+15+15-2) - 1) // (7+15+15-2)
    assert predicted == 45
    print("SEVEN_FIFTEEN_GF2_FULL_TANGENT_RANK_VERIFIED")
    print(f"rows={len(rows)} cols={45*37} rank={rank} predicted_rank={predicted}")
    print("LEAN_KERNEL_PROOF_NOT_CLAIMED")

if __name__ == "__main__":
    main()
