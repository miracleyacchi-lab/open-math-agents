#!/usr/bin/env python3
"""Exact finite-prefix necessary product after sharp UNIFORM tail.

Original H2: e>=41, 8 not dividing e, previous independently
checked small-a exclusions imply a>=19 if an actual solution exists.
The original exact balance and the rigorous forest tail certificate give

 prod_{p in P,p<=10^8}(1+1/p)
     >= F(19,41)*(1-sharp_tail) > 39911/20000 = 1.99555.

An odd a or odd e permits only p=3 or p=1 mod3, and the
first FIFTEEN individually eligible primes have product below
1.99555. Thus >=16 supported primes must lie below 10^8.
Both-even: at most one p=2 mod3, and the six smallest
locally eligible primes have product below target; >=7 needed.

Necessary conditions, not proof of nonexistence or an upper bound on a.
"""
from fractions import Fraction
from math import prod

def product(primes):
    return prod(Fraction(p+1,p) for p in primes)

def ratio(a,e):
    return Fraction(2**(a+1),2**a+1)*Fraction(5**e,5**e+1)

B=100_000_000
SHARP=Fraction(1816920646113,819200000000000)
TARGET=Fraction(39911,20000)
LOWER=ratio(19,41)*(1-SHARP)
assert LOWER>TARGET
assert SHARP<Fraction(1,450)
assert ratio(19,41)*Fraction(449,450)>TARGET

odd15=(3,7,13,19,31,37,61,73,79,103,127,139,151,157,199)
both_even6=(3,7,11,13,19,31)
assert product(odd15)==Fraction(228492260147200000,114593338438909833)
assert product(odd15)<TARGET
assert product(both_even6)<TARGET

print("SHARP_UNIFORM_TAIL",SHARP)
print("H2_FINITE_PREFIX_PRODUCT_STRICTLY_EXCEEDS",TARGET)
print("EXACT_H2_FINITE_PREFIX_LOWER",LOWER)
print("IF_ODD_A_OR_ODD_E_AT_LEAST_16_SUPPORTED_PRIMES_BELOW_100M")
print("IF_BOTH_A_E_EVEN_AT_LEAST_7_SUPPORTED_PRIMES_BELOW_100M")
print("FINITE_PREFIX_REQUIRED_BOUNDS_EXACT_ARITHMETIC_ACCEPTED")
print("H2_UNIFORM_A_UPPER_BOUND_NOT_PROVED")
