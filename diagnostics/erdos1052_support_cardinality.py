#!/usr/bin/env python3
"""Exact support-cardinality bounds after even-a finite exclusion.

Under the original unitary-perfect balance, for even a>=80,
e>=41 and 8∤e: odd e forces |P|>=12; even e forces |P|>=7.
This does not prove H2's required uniform upper bound on a.
"""
from fractions import Fraction
from math import isqrt

def isprime(n):
    return n>=2 and (n==2 or (n%2 and all(n%d for d in range(3,isqrt(n)+1,2))))

def prod(xs):
    z=Fraction(1)
    for p in xs:
        assert isprime(p)
        z*=Fraction(p+1,p)
    return z

odd11=[3,7,13,19,31,37,43,61,67,73,79]
even6=[3,7,11,13,17,19]
assert [p for p in range(3,80) if isprime(p) and p!=5 and (p==3 or p%3==1)]==odd11
assert [p for p in range(3,20) if isprime(p) and p!=5]==even6
u_odd=prod(odd11)
u_even=prod(even6)
assert u_odd==Fraction(78433484800,39526435533)
assert u_even==Fraction(92160,46189)
L=Fraction(2**81*5**41,(2**80+1)*(5**41+1))
assert L>u_odd and L>u_even
print("ODD_E_P_SUPPORT_CARD_AT_LEAST_12_CONDITIONAL",u_odd)
print("EVEN_E_P_SUPPORT_CARD_AT_LEAST_7_CONDITIONAL",u_even)
print("SUPPORT_CARDINALITY_PRODUCT_BOUNDS_EXACTLY_ACCEPTED")
