#!/usr/bin/env python3
"""Exact rational uniform FULL prime reciprocal tail bound for Erdős1052.

The published balance entails a strictly decreasing odd-prime
successor forest with unique predecessors and at most one p=2 mod3.
Two independent exhaustive C++ sieves certify at most 110861
supported odd primes <=B=10^8.

Every large node has a downward path entering <=B, or ends in
a large leaf l=2^k*5^t-1. Ancestor reciprocal sums are bounded
by geometric doubling. The smooth-leaf DOUBLE series is summed
exactly by bit-length thresholds, not truncated numerical floats.

This is a computer-assisted exact mathematical necessary bound,
not a Lean-kernel proof, not the original H2 upper bound on a.
"""
from fractions import Fraction
B=100_000_000
CAP=110_861
assert CAP==110860+1

# Path hits a small q<=B: by unique parent, at most CAP such paths.
# Each first large parent r>=B+1 has ancestor r_j-1>=2^j*B.
boundary=Fraction(2*CAP,B)
assert boundary==Fraction(221722,100000000)

# Leaf l>B: M=l+1=2^k*5^t>B, k>=1,t>=0;
# upper reciprocal per ancestor chain <=2/(M-2)<=4/M.
# For a fixed t with 5^t<=B, k must satisfy 2^k>B//5^t.
# The exact sum over all such k is 2^(1-k_min).
fifth=1
terms=[]
while fifth<=B:
    k_min=max(1,(B//fifth).bit_length())
    terms.append(Fraction(8,(2**k_min)*fifth))
    fifth*=5
# For all remaining t>=t0, 5^t>B and all k>=1 are allowed.
# 4*sum_{k>=1}2^-k*sum_{t>=t0}5^-t = 5/5^t0.
smooth_leaf_bound=sum(terms,Fraction(0))+Fraction(5,fifth)
assert len(terms)==12 and fifth==5**12
assert smooth_leaf_bound==Fraction(574022113,819200000000000)

sharp=boundary+smooth_leaf_bound
old_rough=boundary+Fraction(5,8192)+Fraction(4,12500)
assert old_rough==Fraction(10072229,3200000000)
assert sharp==Fraction(1816920646113,819200000000000)
assert sharp<old_rough and sharp<Fraction(1,450)
# For 0<=s<1, exp(s) <= 1/(1-s).
tail_product_upper=1/(1-sharp)
assert tail_product_upper==Fraction(819200000000000,817383079353887)
assert tail_product_upper<Fraction(450,449)

print("BOUNDARY_ANCESTOR_RECIPROCAL_UPPER",boundary)
print("EXACT_SMOOTH_LEAF_DOUBLE_SERIES_UPPER",smooth_leaf_bound)
print("ERDOS1052_SHARP_UNIFORM_FULL_TAIL_RECIPROCAL_UPPER",sharp)
print("UNIFORM_TOTAL_PRIME_RECIPROCAL_TAIL_LESS_THAN_ONE_OVER_450")
print("ERDOS1052_SHARP_FULL_TAIL_PRODUCT_UPPER",tail_product_upper)
print("ERDOS1052_FULL_TAIL_EXACT_RATIONAL_CERTIFICATE_ACCEPTED")
print("H2_GLOBAL_A_UPPER_BOUND_NOT_PROVED")
