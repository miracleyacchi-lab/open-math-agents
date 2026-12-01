#!/usr/bin/env python3
"""Reproducible exact congruence checks for two new Erdős 1052 H2 seeds.

This checks finite integer arithmetic only. The universal proof is in Lean.
"""
from math import isqrt

def prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    return all(n % k for k in range(3, isqrt(n) + 1, 2))

seeds = ((271, 1627, 11), (283, 28867, 1031))
for d, q, r in seeds:
    assert d % 2 == 1
    assert prime(d) and prime(q) and prime(r)
    assert q not in (2, 5) and r not in (2, 5)
    assert pow(5, d, q) == q - 1
    assert (q + 1) % r == 0
    assert r % 3 == 2
    # A separate congruence proof shows q cannot lie in the odd-e support.
    assert q % 3 == 1 and q % 8 == 3 and q % 5 != 4
    print(f"ODD_FIVE_FAMILY_EXCLUDED d={d} q={q} r={r}")
print("TWO_NEW_E271_E283_INTEGER_CERTIFICATES_ACCEPTED")
