#!/usr/bin/env python3
"""Exact integer audit of the factorial component bound for Erdős 1052 H2.
The proof in ERDOS1052_FACTORIAL_COMPONENT_BOUND_20261129.md is infinite.
This script is finite regression only; the original H2 remains open.
"""
from fractions import Fraction
from math import factorial

def denominator_table(k_max=6):
    assert k_max >= 1
    D = 100
    for k in range(1, k_max + 1):
        if k > 1:
            D = 4 * (4 * D) ** (2 * k)
        A = (2 * D - 1).bit_length() - 1
        coarse = 5 * (2**k) * factorial(k)
        assert A <= coarse
        assert D.bit_length() <= coarse  # D < 2**coarse
        yield k, D.bit_length(), A, coarse

def check():
    d0 = Fraction(4, 5)
    M1 = (4*d0.denominator + d0.numerator - 1)//d0.numerator
    assert (M1, min(d0/2, Fraction(1,4*M1*M1))) == (5, Fraction(1,100))
    assert 100**3 < 2**20
    assert Fraction(3,2)+Fraction(1,8)+Fraction(1,42) == Fraction(277,168)
    assert Fraction(277,168) < Fraction(5,3)
    for j in range(3,50):
        assert Fraction(1,2*(j+1)) <= Fraction(1,8)
    for k,bits,a,coarse in denominator_table():
        print(f"K={k} D_bits={bits} exact_A={a} factorial_A={coarse}")
    print("FACTORIAL_COMPONENT_BOUND_EXACT_CERTIFICATES_ACCEPTED")

if __name__ == "__main__":
    check()
