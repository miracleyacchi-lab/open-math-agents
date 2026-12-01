#!/usr/bin/env python3
"""Exact rational arithmetic for the all-parity boundary-parent estimate.

The deterministic C++ exact sieve, run separately, establishes:
for every P supported by the original unitary-perfect identity,
|P cap [1,10^7]| <= 26081, because at most one supported prime
is 2 modulo 3 and there are exactly 26080 individually eligible
3-or-1-mod-3 primes up to 10^7.

No shared odd prime successor => each external prime p>10^7
having a small odd successor can be injected into the small P.
This bounds only that EXTERNAL-PARENT portion of the tail.
"""
from fractions import Fraction
B=10_000_000
ELIGIBLE_3_OR_1_MOD3=26080
AT_MOST_ONE_BAD_MOD3=1
CAPACITY=ELIGIBLE_3_OR_1_MOD3+AT_MOST_ONE_BAD_MOD3
reciprocal=Fraction(CAPACITY,B+1)
product_geometric_upper=1/(1-reciprocal)
assert CAPACITY==26081
assert reciprocal==Fraction(26081,10000001)
assert reciprocal<Fraction(1,250)
assert product_geometric_upper==Fraction(10000001,9973920)
assert product_geometric_upper<Fraction(1003,1000)
print("ALL_PARITY_CROSS_BOUNDARY_RECIPROCAL_UPPER",reciprocal)
print("ALL_PARITY_CROSS_BOUNDARY_PRODUCT_UPPER",product_geometric_upper)
print("UNIFORM_EXTERNAL_PARENT_BOUND_EXACT_RATIONAL_ARITHMETIC_ACCEPTED")
print("LARGE_ONLY_PRIMES_ARE_NOT_BOUNDED; H2_UNSOLVED")
