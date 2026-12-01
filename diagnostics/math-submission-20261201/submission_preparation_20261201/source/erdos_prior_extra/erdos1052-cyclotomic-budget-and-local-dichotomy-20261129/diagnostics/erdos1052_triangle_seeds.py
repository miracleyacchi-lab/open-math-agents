#!/usr/bin/env python3
"""Exact integer certificates for parity-independent prime-successor triangle.

Proof of universal implication uses inherited prime-support closure and
squarefree support, not finite computation. This tests the three seeds.
"""
from math import isqrt

def prime(n):
    if n < 2: return False
    if n == 2: return True
    if n % 2 == 0: return False
    return all(n % k for k in range(3, isqrt(n)+1, 2))

cases = (
    (68, 137, 23, 3),
    (86, 173, 29, 3),
    (379, 4549, 13, 7),
)
for d, p, r, q in cases:
    assert all(prime(v) for v in (p, r, q)), (d, p, r, q)
    assert all(v not in (2, 5) for v in (p, r, q))
    assert p != r
    assert pow(5, d, p) == p-1
    assert (p+1)%r == 0
    assert (p+1)%q == 0
    assert (r+1)%q == 0
    print(f"PRIME_SUCCESSOR_TRIANGLE_EXCLUDES_ODD_MULTIPLES d={d} p={p} r={r} q={q}")
print("THREE_TRIANGLE_SEEDS_EXACT_INTEGER_CERTIFICATES_ACCEPTED")
