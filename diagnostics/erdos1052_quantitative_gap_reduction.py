#!/usr/bin/env python3
"""Exact rational quantitative targets for proving the ORIGINAL H2 upper bound.

Logical reductions, not unconditional theorems of Erdős 1052:
 (1) If e>=41 and a>=18, exact support-product ratio is >199999/100000.
 (2) If small support product <=1991/1000 and tail sum(1/p)<=1/250,
     then full product <199999/100000.
 (3) The original residual H2 conditions and exact small-a certificates
     rule out all 1<=a<=17.

Therefore proving BOTH missing uniform small-prime and unbounded-tail
bounds would give H2 empty (thus H2 trivially bounded).

All checks are exact fractions. Finite MILP optima are NOT used as proofs.
"""
from fractions import Fraction
from math import isqrt

def ratio(a,e):
    return Fraction(2**(a+1),2**a+1)*Fraction(5**e,5**e+1)

GAP=Fraction(199999,100000)
SMALL=Fraction(1991,1000)
TAIL=Fraction(1,250)
# exp(x) <= 1/(1-x) for 0 <= x < 1.
TAIL_FACTOR=1/(1-TAIL)
assert SMALL*TAIL_FACTOR==Fraction(1991,996)
assert SMALL*TAIL_FACTOR<GAP
assert ratio(17,41)<GAP<ratio(18,41)
assert (ratio(18,41)-GAP)>0

# Even a tiny uniform gap suffices for a finite upper bound:
# for e>=41, ratio(a,e) increases in a and e.
# A bound 2 - 10^(-27) would imply a<=90, since a=91
# is already impossible under that hypothetical envelope.
WEAK_GAP=Fraction(2)-Fraction(1,10**27)
assert ratio(90,41)<WEAK_GAP<ratio(91,41)
VERY_WEAK_GAP=Fraction(2)-Fraction(1,10**28)
assert ratio(94,41)<VERY_WEAK_GAP<ratio(95,41)
# Threshold analysis: any delta>2/(5^41+1) implies
# an explicit upper bound, whereas smaller delta by itself
# cannot exclude the limiting ratio for fixed e=41.
CRITICAL_DELTA=Fraction(2,5**41+1)
assert Fraction(1,10**28)>CRITICAL_DELTA>Fraction(1,10**29)
assert Fraction(1,10**27)>CRITICAL_DELTA


# All odd a<=17 allowed by H2 modulo-6 are 1,7,13.
odd=[a for a in range(1,18,2) if a%6 not in (3,5)]
assert odd==[1,7,13]
# a=1 -> 3 belongs to P and v2(3+1)=2>a.
assert 3==(2**1+1)
assert 4%4==0
# a=7: 3,43 divide 2^7+1 and 11|43+1, 3|11+1.
assert (2**7+1)==3*43 and 43%2==1
assert 44%11==0 and 12%3==0
# a=13: 3,2731 divide 2^13+1, 683|2732, 9|684.
assert 2**13+1==3*2731
assert 2732%683==0 and 684%9==0
for p in (3,43,11,2731,683):
    assert p>1 and all(p%d for d in range(2,isqrt(p)+1))

# a even and <=17 is already eliminated under e>=5 and 8 not dividing e
# by diagnostics/erdos1052_exact_finite_a_2_to_78.py and
# diagnostics/erdos1052_a22_product_bound.py. This assertion checks the
# list of exponents, NOT their proofs (execute those scripts separately).
assert list(range(2,18,2))==[2,4,6,8,10,12,14,16]

print("RATIO_A18_E41_STRICTLY_ABOVE_199999_OVER_100000",ratio(18,41))
print("RATIO_A17_E41_BELOW_199999_OVER_100000",ratio(17,41))
print("WEAKER_GAP_2_MINUS_1E_MINUS_27_IMPLIES_A_AT_MOST_90",WEAK_GAP)
print("CRITICAL_POSITIVE_GAP_DELTA_EXCEEDS",CRITICAL_DELTA)
print("CANDIDATE_UPPER_ENVELOPE",SMALL*TAIL_FACTOR,"<",GAP)
print("H2_ODD_DYADIC_EXPONENTS_UP_TO_17_EXCLUDED_BY_EXACT_SOURCE_CHAINS")
print("CONDITIONAL_H2_EMPTY_IF_BOTH_SMALL_AND_TAIL_LEMMAS_PROVED")
print("NO_UNCONDITIONAL_H2_UPPER_BOUND_CLAIMED")
