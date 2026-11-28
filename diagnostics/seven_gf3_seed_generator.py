#!/usr/bin/env python3
"""Reproduce exact GF(3) rank-90 and rank-94 tangent witnesses with no data files.

Usage: python3 -I diagnostics/seven_gf3_seed_generator.py 28
       python3 -I diagnostics/seven_gf3_seed_generator.py 29

The output is an integer matrix factor specification consumed by
verify_seven_gf3_rank.cpp. Factor entries are deterministic, in {0,1,2}.
For m=28 we use seed=12 and 90 points; for m=29 seed=1 and 94 points.
No floating point or external libraries are involved.
"""
import sys


def xorshift32(state: int) -> int:
    state ^= (state << 13) & 0xFFFFFFFF
    state ^= state >> 17
    state ^= (state << 5) & 0xFFFFFFFF
    return state & 0xFFFFFFFF


def generate(m: int, seed: int | None = None) -> list[str]:
    if m not in (28, 29):
        raise ValueError("Only independently verified m=28 or m=29")
    a = 7
    r = 90 if m == 28 else 94
    state = (12 if m == 28 else 1) if seed is None else seed
    if state < 1 or state >= 2**32:
        raise ValueError("Require a nonzero 32-bit seed")
    result = [f"{a} {m} {r}"]
    for _ in range(r):
        for length in (a, m, m):
            line = []
            for _ in range(length):
                state = xorshift32(state)
                line.append(str(state % 3))
            result.append(" ".join(line))
    return result


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        sys.exit("Usage: python3 seven_gf3_seed_generator.py {28|29} [seed]")
    m = int(sys.argv[1])
    seed = int(sys.argv[2]) if len(sys.argv) == 3 else None
    print("\n".join(generate(m, seed)))
