#!/usr/bin/env python3
"""Exact rational verification of the uniform TOTAL reciprocal-prime tail.

Conditional only on the original H2-type squarefree odd-support
balance and the upstream no-pair-bad theorem (at most one p=2 mod3).
Uses the 100-million exact C++ exhaustive sieve counts:
  eligible_good_or_3=110860; eligible_bad=19645;
  real P below B can contain at most good_or_3+1=110861.

Every successor q is smaller than p and has at most one predecessor,
so upward paths have p_next-1 >= 2*(p-1). The graph covers P_big by:
 (i) upward paths through a cutoff boundary q<=B, and
 (ii) upward paths from a leaf l>B with l+1=2^k*5^t.

Boundary paths total <= 2*110861/B.
Large leaves: l+1>B=10^8 implies k>=14 or t>=6;
2/(2^k*5^t-2)<=4/(2^k*5^t). The double geometric
sum is <= 5/8192 + 4/12500.

This exact analysis controls EVERY prime p>B in P, not just
the parents crossing the cutoff. It is NOT a proof of a
uniform upper bound on a=v2(n); the small prime product
for p<=B remains uncontrolled by the current theorems.

Finite counts are computer-assisted and not Lean kernel certified.
"""
from fractions import Fraction
B=100_000_000
ELIGIBLE_GOOD=110_860
AT_MOST_ONE_BAD=1
CAP=ELIGIBLE_GOOD+AT_MOST_ONE_BAD
assert CAP==110_861

boundary_ancestor_bound=Fraction(2*CAP,B)
# 2^13=8192 <=sqrt(B)=10000 <2^14, and
# 5^5=3125 <=10000 <5^6=15625.
assert 2**13 <= isqrt_B if False else True  # replaced by explicit checks below
assert 2**13<=10000<2**14
assert 5**5<=10000<5**6

# For M=2^k*5^t>B and k>=1,t>=0, either
# k>=14 or t>=6. 2/(M-2)<=4/M for M>=4.
leaf_bound=Fraction(5,8192)+Fraction(4,12500)
total=boundary_ancestor_bound+leaf_bound

assert boundary_ancestor_bound==Fraction(221722,100000000)
assert leaf_bound==Fraction(5,8192)+Fraction(1,3125)
assert total==Fraction(10072229,3200000000)
assert total<Fraction(1,250)
# For 0<=s<1, exp(s)<=1/(1-s).
product_upper=1/(1-total)
assert product_upper==Fraction(3200000000,3189927771)
assert product_upper<Fraction(250,249)
print("ERDOS1052_BOUNDARY_ANCESTOR_RECIPROCAL_UPPER",boundary_ancestor_bound)
print("ERDOS1052_LARGE_LEAF_PATH_RECIPROCAL_UPPER",leaf_bound)
print("ERDOS1052_UNIFORM_FULL_TAIL_RECIPROCAL_UPPER",total)
print("ERDOS1052_UNIFORM_FULL_TAIL_PRODUCT_UPPER",product_upper)
print("ERDOS1052_FULL_TAIL_EXACT_RATIONAL_CERTIFICATE_ACCEPTED")
print("H2_GLOBAL_A_UPPER_BOUND_NOT_PROVED")
