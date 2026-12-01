#!/usr/bin/env python3
"""Independent exact certificates for four additional odd-exponent exclusions."""
from math import isqrt

def prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    for k in range(3, isqrt(n) + 1, 2):
        if n % k == 0: return False
    return True

witnesses = ((109, 19403, 11), (131, 263, 11),
             (173, 347, 29), (199, 2389, 239))
for d, q, r in witnesses:
    assert d % 2 == 1
    assert q not in (2, 5) and r not in (2, 5)
    assert prime(q) and prime(r)
    assert pow(5, d, q) == q - 1
    assert (q + 1) % r == 0
    assert r % 3 == 2
    print(f"EXCLUSION_SEED_ACCEPTED d={d} q={q} r={r}")
print("FOUR_NEW_ODD_FIVE_EXPONENT_CLASSES_CERTIFIED")
