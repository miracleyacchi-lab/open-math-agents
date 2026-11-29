#!/usr/bin/env python3
"""Independent exact modular/rational checks for H2 odd-a/e-even branch.

The universal implications from the parent unitary-perfect balance are
proved in the accompanying research note. Finite numerical checks
validate stated modular identities and exact product inequality only.
NOT a Lean kernel certificate or the required upper bound on a.
"""
from fractions import Fraction
from math import isqrt, prod

def prime(n):
    return n>=2 and all(n%d != 0 for d in range(2,isqrt(n)+1))

eligible = [p for p in range(3,80)
            if prime(p) and p!=5 and (p==3 or p%3==1)]
assert eligible == [3,7,13,19,31,37,43,61,67,73,79]
U11 = prod(Fraction(p+1,p) for p in eligible)
assert U11 == Fraction(78433484800,39526435533)
L7 = Fraction(2**8,2**7+1) * Fraction(5**41,5**41+1)
assert L7 > U11

for a in range(7,200,6):
    assert a % 2 == 1 and a % 6 == 1
    assert pow(2,a,9)==2
    assert ((2**a+1)//3)%3==1
for e in range(42,200,2):
    assert (pow(5,e,6)+1)%6==2
    assert ((5**e+1)//2)%3==1

print("ODD_A_EVEN_E_MOD3_RESIDUES_EXACTLY_VERIFIED")
print("ALLOWED_FIRST_11_PRIMES", eligible)
print("SUPPORT_PRODUCT_U11",U11)
print("REQUIRED_PRODUCT_LOWER_BOUND_L7",L7)
print("U11_STRICTLY_BELOW_L7",L7>U11)
print("IF_A_ODD_AT_LEAST_7_E_EVEN_AT_LEAST_41_AND_H2: SUPPORT_CARD_AT_LEAST_12")
print("NO_UPPER_BOUND_FOR_A_CLAIMED")
