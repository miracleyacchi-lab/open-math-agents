#!/usr/bin/env python3
"""Exact normalized-gap equivalence and finite-prefix criteria for Erdős1052 H2.

Mathematical identity from the UNCHANGED unitary-perfect balance:
  H(P,e) := (1+5^(-e))*prod_{p in P}(1+1/p)
           = 2^(a+1)/(2^a+1)
           = 2-2/(2^a+1).
Thus bounded a <=> a uniform positive gap for H(P,e) below 2.

Given a rigorously uniform prime-tail reciprocal bound beta<1 for
p>B, H_B=(1+5^(-e))*prod_{p<=B}(1+1/p) and
H_B<=2*(1-beta)-eps imply
  2^a <= 2*(1-beta)/eps-1.
These are CONDITIONAL sufficient statements. The finite-prefix gap
itself is UNPROVED. This script checks exact fractions and low-a
arithmetic certificates; it does NOT prove H2.

All arithmetics exact: standard library, trial-division primality.
"""
from fractions import Fraction
from math import isqrt, prod

B=100_000_000
BETA=Fraction(1816920646113,819200000000000)
assert Fraction(0)<BETA<Fraction(1,450)
PREFIX_THRESHOLD=2*(1-BETA)
assert PREFIX_THRESHOLD==Fraction(817383079353887,409600000000000)

def required_normalized(a):
    assert a>=0
    return Fraction(2**(a+1),2**a+1)

def source_ratio(a,e):
    assert a>0 and e>0
    return Fraction(2**(a+1),2**a+1)*Fraction(5**e,5**e+1)

def is_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def a_upper_from_epsilon(eps):
    assert eps>0 and eps<2*(1-BETA)
    limit=2*(1-BETA)/eps-1
    a=0
    while 2**(a+1)<=limit:
        a+=1
    assert 2**a<=limit<2**(a+1)
    return a,limit

def low_odd_a_certificates():
    # With original H2 congruences, odd a<=27 can be
    # only 1,7,13,19,25.
    odd=[a for a in range(1,28,2) if a%6 not in (3,5)]
    assert odd==[1,7,13,19,25]
    # a=1: source prime 3, whose successor factor 4 spends
    # v2=2 > a=1.
    assert 2**1+1==3
    # a=7: sources 3 and 43; 43->11 and 11->3
    assert 2**7+1==3*43
    assert is_prime(43) and is_prime(11)
    assert (43+1)%11==0 and (11+1)%3==0
    # a=13: 2731->683, and 3^2 divides 683+1.
    assert 2**13+1==3*2731
    assert is_prime(2731) and is_prime(683)
    assert (2731+1)%683==0 and (683+1)%9==0
    # NEW a=19 seed: 174763->43691, 43691=2 mod3.
    # The source 2^a+1 also contains 3, so the 3 factor
    # in 43691+1 is a second occurrence.
    assert 2**19+1==3*174763
    assert is_prime(174763) and is_prime(43691)
    assert (174763+1)%43691==0 and 43691%3==2
    assert (43691+1)%3==0
    # a=25: 11 is 2 mod3 and divides 2^25+1;
    # it creates a second factor 3 via 11+1.
    assert is_prime(11) and pow(2,25,11)==10
    assert 25%2==1
    for a in odd:
        assert (2**a+1)%3==0
    print("ALL_ODD_H2_DYADIC_EXPONENTS_UP_TO_27_EXCLUDED_BY_EXACT_CERTIFICATES",odd)

def main():
    assert Fraction(0)<BETA<1
    for a,e in ((1,1),(2,1),(6,1),(18,4),(95,41)):
        # exact algebraic identity: H=(1+5^-e)*F(a,e)
        normalized=(1+Fraction(1,5**e))*source_ratio(a,e)
        assert normalized==required_normalized(a)
        assert 2-normalized==Fraction(2,2**a+1)
    print("NORMALIZED_SUPPORT_GAP_EXACT_IDENTITY_ACCEPTED")
    print("TAIL_BOUND_BETA",BETA)
    print("FINITE_PREFIX_CRITICAL_THRESHOLD",PREFIX_THRESHOLD)
    for eps,expect in ((Fraction(1,10**6),20),
                       (Fraction(1,10**8),27)):
        A,limit=a_upper_from_epsilon(eps)
        assert A==expect
        assert required_normalized(A)<=2-eps/(1-BETA)
        assert required_normalized(A+1)>2-eps/(1-BETA)
        print(f"CONDITIONAL_PREFIX_GAP_EPS={eps}_FORCES_DYADIC_A_AT_MOST_{A}")
    low_odd_a_certificates()
    # The two new proofs also apply to all ODD multiples of 19 or 25.
    # This finite regression verifies small multiples; the universal
    # lifting statement x^d+1 | x^(d*t)+1 for odd t is mathematical.
    for t in (1,3,5,7,11):
        assert t%2==1
        assert pow(2,19*t,174763)==174762
        assert (174763+1)%43691==0 and 43691%3==2
        assert pow(2,25*t,11)==10 and 11%3==2
    print("ODD_MULTIPLE_19_AND_25_EXACT_MODULAR_REGRESSION_ACCEPTED")
    print("UNPROVED_PREFIX_GAP_1E_MINUS_8_WOULD_MAKE_ORIGINAL_H2_EMPTY")
    print("NO_UNCONDITIONAL_UPPER_BOUND_FOR_A_HAS_BEEN_PROVED")

if __name__=="__main__":
    main()
