#!/usr/bin/env python3
"""Exact arithmetic checks for three dyadic successor-triangle exclusions."""
from math import isqrt

def prime(n):
    if n<2: return False
    return all(n%k for k in range(2,isqrt(n)+1))

for d,p,r,q in ((34,137,23,3),(86,173,29,3),(758,4549,13,7)):
    assert all(prime(v) for v in (p,r,q))
    assert all(v not in (2,5) for v in (p,r,q)) and p != r
    assert pow(2,d,p) == p-1
    assert (p+1)%r == (p+1)%q == (r+1)%q == 0
    print(f"DYADIC_EXPONENT_ODD_MULTIPLES_EXCLUDED d={d} p={p} r={r} q={q}")
print("THREE_TRIANGLE_DYADIC_SEEDS_EXACT_INTEGER_CERTIFICATES_ACCEPTED")
