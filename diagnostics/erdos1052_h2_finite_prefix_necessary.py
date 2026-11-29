#!/usr/bin/env python3
"""Exact finite-prefix consequence of uniform prime-tail bound in H2.

Under H2's e>=41, 8 not dividing e, and the independently verified
small-a exclusions, any actual a=v2(n) is >=19. The exact unitary
balance and the new total prime reciprocal tail bound beta yield:

  prod_{p in P, p<=10^8}(1+1/p)
     >= ratio(19,41)*(1-beta) > 19937/10000 = 1.9937.

In an odd-a or odd-e branch, all supported p!=3 are 1 mod 3.
The first 14 individually eligible primes have product BELOW
19937/10000, so at least 15 supported primes lie below 10^8.
In the both-even branch with at most one p=2 mod3,
the first 6 eligible primes likewise have product below it,
so at least 7 lie below 10^8.

This is a computer-assisted finite-prefix NECESSARY condition,
not proof that H2 has no solutions or an upper bound on a.
"""
from fractions import Fraction
from math import prod

def product(primes):
    return prod(Fraction(p+1,p) for p in primes)

def ratio(a,e):
    return Fraction(2**(a+1),2**a+1)*Fraction(5**e,5**e+1)

B=100_000_000
BETA=Fraction(10072229,3200000000)
TARGET=Fraction(19937,10000)
LOWER=ratio(19,41)*(1-BETA)
assert LOWER>TARGET
assert LOWER==Fraction(2640757106244564056396484375000000,
                       1324550188049518813689549764026523)

odd_14=(3,7,13,19,31,37,61,73,79,103,127,139,151,157)
all_6=(3,7,11,13,19,31)
assert product(odd_14)==Fraction(1142461300736000,575845921803567)
assert product(odd_14)<TARGET
assert product(all_6)<TARGET

print("FINITE_PREFIX_PRODUCT_MUST_EXCEED",TARGET)
print("EXACT_LOWER_BOUND_FOR_ANY_ACTUAL_H2_SUPPORT",LOWER)
print("IF_ODD_A_OR_ODD_E_AT_LEAST_15_SUPPORTED_PRIMES_BELOW_100M")
print("IF_BOTH_A_E_EVEN_AT_LEAST_7_SUPPORTED_PRIMES_BELOW_100M")
print("PREFIX_REQUIREMENTS_EXACT_ARITHMETIC_ACCEPTED")
print("H2_GLOBAL_A_UPPER_BOUND_NOT_ESTABLISHED")
