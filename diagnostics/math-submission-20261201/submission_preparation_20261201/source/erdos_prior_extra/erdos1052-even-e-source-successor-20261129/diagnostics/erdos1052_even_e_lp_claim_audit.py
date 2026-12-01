#!/usr/bin/env python3
"""Exact arithmetic audit for the proper H2 five-exponent parity classes,
correcting an incorrectly claimed "13 divides 5^e+1 for ALL even e".

Original published residual H2 has 8 not dividing e.
Consequently e falls into exactly one of:
  e odd:             3 | 5^e+1
  e = 2*(odd):      13 | 5^e+1, 13 -> 7
  e = 4*(odd):     313 | 5^e+1, 313 -> 157 -> 79
These source primes already occupy their q-budget: q cannot
occur a second time in any successor factor.

Two NEW even-a infinite families:
  e=2*(odd), a=258*(odd): 17029|2^258+1, 13|17030.
  e=4*(odd), a=714*(odd): 45697|2^714+1, 313|45698.
The collision makes both impossible under the unchanged balance.
The exact finite checks are NOT a Lean-kernel verdict or H2 proof.

An external pasted LP calculation is also audited for two gaps:
  * It applies p==3 or p==1(mod3) to ALL e-even, erroneously
    excluding the genuine known fifth unitary perfect number.
  * The 1e6 LP result is floating point, has no exact dual,
    and its supplied code never actually sets q=13 budget to ZERO.
  * The unbounded p>1e6 tail is too large by the CURRENT known
    uniform bound to deduce the asserted 1.995564 prefix criterion.
No numerical LP optimum is treated as a proved upper bound.
"""
from fractions import Fraction
from math import isqrt, prod

def prime(n):
    return n>=2 and all(n % d != 0 for d in range(2,isqrt(n)+1))

def check_cycles():
    for e in range(1,513):
        assert (pow(5,e,3)==2) == (e%2==1)
        assert (pow(5,e,13)==12) == (e%4==2)
        assert (pow(5,e,313)==312) == (e%8==4)
    assert 5**4+1==626 and (5**4+1)%13==2
    assert (5**4+1)%313==0
    print("FIVE_EXPONENT_SOURCE_CLASSES_EXACT_MODULAR_AUDIT_ACCEPTED")

def check_families():
    certs=((258,17029,2,13),(714,45697,4,313))
    for d,p,f,q in certs:
        assert prime(p) and prime(q) and p not in (2,5) and q not in (2,5)
        assert p!=q and p%3==1
        assert pow(2,d,p)==p-1
        assert pow(5,f,q)==q-1
        assert (p+1)%q==0
        for t in (1,3,5,7,9,11):
            for u in (1,3,5,7,9,11):
                assert pow(2,d*t,p)==p-1
                assert pow(5,f*u,q)==q-1
        print("EVEN_FIVE_SOURCE_COLLISION_ODD_MULTIPLES",
              "a_seed",d,"e_seed",f,"source_p",p,"source_q",q)
    # Show examples are NOT excluded by the DISPLAYED exponent-only H2 conditions.
    D={5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}
    R={2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
       21,22,23,25,26,27,28,29,30,31,32}
    for a,e in ((258,46),(714,44)):
        assert e>=41 and e%8!=0
        assert all(e%(2*d)!=d for d in D)
        assert all(e%l for l in (11071,11497,18013))
        assert a%6 not in (3,5) and a%10!=5 and a%14!=7
        assert all(a%(2**(r+1))!=2**r for r in R)
        print("DISPLAYED_H2_EXPONENT_FILTER_SURVIVOR_EXCLUDED_BY_COLLISION",a,e)

def verify_known_even_even():
    a,e=18,4
    P=(3,7,11,13,19,37,79,109,157,313)
    assert all(prime(p) for p in P)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    assert 11 in P and 11%3==2
    assert 313 in P and (5**e+1)%313==0
    assert (5**e+1)%13!=0
    print("KNOWN_FIFTH_UNITARY_PERFECT_EVEN_EVEN_CONTROL_ACCEPTED")

def bound_tail_B_one_million():
    B=1_000_000
    # From the independently audited full-parity sieve:
    # at most 6005 eligible good-mod3 primes + one bad prime.
    cap=6006
    fifth=1
    smooth=Fraction(0)
    while fifth<=B:
        k_min=max(1,(B//fifth).bit_length())
        smooth+=Fraction(8,2**k_min*fifth)
        fifth*=5
    smooth+=Fraction(5,fifth)
    beta=Fraction(2*cap,B)+smooth
    assert beta==Fraction(617869221,51200000000)
    # The decimal below is the PASTED MODEL OUTPUT, not an exact
    # certificate of the numerical optimizer's correctness.
    reported_lp_decimal=Fraction(19817661920,10**10)
    target=Fraction(817383079353887,409600000000000)
    # Even granting the reported approximate LP value as a rigorous
    # bound (which it is NOT), the currently proved 1e6-tail estimate
    # does NOT imply a product below the H2 1e8-prefix threshold.
    assert reported_lp_decimal/(1-beta)>target
    print("EXACT_1M_UNIFORM_TAIL_RECIPROCAL_BOUND",beta)
    print("PASTED_LP_DECIMAL_COMBINED_WITH_PROVED_TAIL_NOT_SUFFICIENT")
    print("NO_UNCONDITIONAL_H2_UPPER_BOUND_FROM_THIS_LP")

if __name__=="__main__":
    check_cycles()
    check_families()
    verify_known_even_even()
    bound_tail_B_one_million()
    print("EVEN_E_H2_SOURCE_CLASS_AND_NEW_COLLISION_FAMILIES_ACCEPTED")
