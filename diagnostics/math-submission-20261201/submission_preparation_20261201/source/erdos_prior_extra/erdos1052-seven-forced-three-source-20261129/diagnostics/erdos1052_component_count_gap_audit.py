#!/usr/bin/env python3
"""Exact arithmetic controls for global component-count ⇔ dyadic bound.

The universal theorem is proved by finite-coordinate subsequences
in ERDOS1052_H2_BOUNDED_COMPONENTS_IFF_DYADIC_BOUND_20261129.md.
This program certifies only the explicit small-K bounds (K<=6)
for e>=41 by rational products over the six smallest allowed
ordinary odd primes other than 5.

No SymPy, probabilistic primality, floating-point comparisons or
claim to have proved an unconditional upper bound on a=v2(n).
"""
from fractions import Fraction
from math import prod

FIRST_SIX=(3,7,11,13,17,19)
EXPECTED=(0,1,1,2,3,4,8)

def normalized(a:int)->Fraction:
    return Fraction(2**(a+1),2**a+1)

def max_support_product(k:int)->Fraction:
    assert 0<=k<=6
    return Fraction(5**41+1,5**41)*prod(
        (Fraction(p+1,p) for p in FIRST_SIX[:k]),start=Fraction(1)
    )

def main():
    assert len(FIRST_SIX)==len(set(FIRST_SIX))==6
    for k,expected in enumerate(EXPECTED):
        bound=max_support_product(k)
        if expected==0:
            assert bound<normalized(1)
        else:
            assert normalized(expected)<=bound<normalized(expected+1)
        assert bound<2
        print("EXACT_COMPONENT_COUNT_DYADIC_BOUND",k,expected,
              "max_possible_normalized_abundance",bound)

    exact=max_support_product(6)
    assert exact==Fraction(
        838190317153930664062500000018432,
        420086507801897823810577392578125
    )
    assert exact<Fraction(1024,513)
    # Genuine unitary-perfect solutions must satisfy
    # (1+5^-e)*prod(1+1/p)=normalized(a). Every other
    # allowed prime is >= the corresponding element of FIRST_SIX.
    # Hence e>=41 and |P|<=6 forces a<=8.
    print("IF_FIVE_EXPONENT_AT_LEAST_41_AND_SUPPORT_CARDINALITY_AT_MOST_6_THEN_A_AT_MOST_8")
    print("COMPONENT_COUNT_SMALL_K_EXACT_RATIONAL_CONTROLS_ACCEPTED")
    print("GLOBAL_COMPONENT_COUNT_UPPER_BOUND_K_FOR_ALL_H2_NOT_ESTABLISHED")

if __name__=="__main__":
    main()
