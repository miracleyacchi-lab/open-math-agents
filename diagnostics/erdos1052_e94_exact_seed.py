#!/usr/bin/env python3
"""Independent exact arithmetic certificate for the even-e exponent 94.

All checks are performed with Python integer arithmetic and deterministic
trial division, not probabilistic primality. The mathematical obstruction
also uses the merged unitary-perfect prime-support and no-nine lemmas.
It is NOT a proof of the original H2 bound on v2(n).
"""
from math import isqrt

def prime_by_trial(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

q, r, exponent = 12409, 17, 94
FORBIDDEN = (5,6,7,8,10,12,13,14,16,19,20,
             22,26,28,29,31,32,34,37,38)

assert prime_by_trial(q)
assert prime_by_trial(r)
assert pow(5, exponent, q) == q - 1  # q | 5^94+1
assert (q + 1) % r == 0
assert (r + 1) % 9 == 0
assert exponent >= 41 and exponent % 8 != 0
assert all(exponent % (2*d) != d for d in FORBIDDEN)
assert all(exponent % x for x in (11497, 18013, 11071))

print("ERDOS1052_E94_EXACT_SEED_VERIFIED")
print("STEP1",f"{q} | 5^94+1")
print("STEP2",f"{r} | {q}+1")
print("STEP3",f"9 | {r}+1")
print("DIAGNOSTIC","e=94 passes the displayed H2 finite exponent residue filters")
print("MATHEMATICAL_CONSEQUENCE","e=94*t (t odd) is impossible for the unitary balance")
print("NOTICE","this is not a unitary-perfect existence claim or the full H2 proof")
