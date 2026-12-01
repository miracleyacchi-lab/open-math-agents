#!/usr/bin/env python3
"""Exact finite audit of MOD15_PATH_POTENTIAL.md; no Lean claim."""
from fractions import Fraction as F
from itertools import product

T = {1: F(1), 2: F(4, 7), 3: F(1, 7), 4: F(11, 14)}
EXPECTED_ZERO = {(1, 2, 1), (2, 2, 3), (3, 8, 3),
                 (3, 14, 1), (4, 2, 2)}
zero = set()
positive = []
cases = []
for c, d in product(range(1, 5), repeat=2):
    m = next(k for k in range(2, 32, 6) if (k * c - 1) % 5 == d)
    sigma = m * T[c] - 1 - T[d]
    assert sigma >= 0
    assert (1 + T[d]) / m <= T[c]
    if sigma == 0:
        zero.add((c, m, d))
    else:
        positive.append(sigma)
    # A larger m in this residue class adds 30k*T[c] to sigma.
    assert 30 * T[c] >= F(30, 7)
    cases.append((c, d, m, str(sigma)))
assert zero == EXPECTED_ZERO
assert min(positive) == F(15, 14)

# Congruence-valid integer paths suffice for these algebraic identities.
# They are deliberately NOT asserted to consist of primes or solve (E).
path_count = 0
for ell in (7, 13, 19, 31):
    for length in range(5):
        for multipliers in product((2, 8, 14, 20, 26, 32), repeat=length):
            q, A, theta, loss = ell, 1, F(0), F(0)
            direct_product = F(ell + 1, ell)
            valid = True
            for m in multipliers:
                p = m * q - 1
                if p % 5 == 0:
                    valid = False
                    break
                sigma = m * T[q % 5] - 1 - T[p % 5]
                A *= m
                theta += F(1, A)
                loss += sigma / A
                direct_product *= F(p + 1, p)
                q = p
            if not valid:
                continue
            assert q == A * (ell - theta)
            assert theta == T[ell % 5] - T[q % 5] / A - loss
            assert theta < T[ell % 5]
            assert direct_product == F(ell + 1) / (ell - theta)
            assert direct_product <= (
                F(ell + 1) / (ell - T[ell % 5]) * (1 - T[q % 5] / q)
            )
            path_count += 1

print("MOD15_POTENTIAL_EXACT_AUDIT_ACCEPTED")
print("minimal_transitions", len(cases))
print("zero_transitions", sorted(zero))
print("minimum_positive_slack", min(positive))
print("finite_relaxed_paths", path_count)
print("No Lean execution; no assertion of primality of the relaxed paths.")
