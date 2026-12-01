#!/usr/bin/env python3
"""Exact counterexamples to the proposed EVEN-e truncated local LP bound.

TWO fully explicit integer (0/1) feasible support sets for strengthened
local relaxations at B=10^6, both with product > 2. No optimizer is
needed to verify these COUNTERMODELS.

Countermodel A (e=4*odd, a odd): 66 primes, 3 and 313 forced SOURCE
primes, all other primes 1 mod3, all child factors in P with no square
or duplicate parent. Exact support product >2.

Countermodel B (e=2*odd, a even): 70 primes, 13 forced SOURCE,
3 in P, unique bad-mod3 prime b=11 whose successor supplies 3.
All children and uniqueness conditions hold. Product >2.

Neither set is a unitary-perfect solution: the actual two huge source
factors and their prime multiplicities/2,5-adic budgets are NOT
satisfied, and product>2 already contradicts the unitary-perfect
identity. They prove only that the stated LOCAL LP/MILP constraints,
even with corrected 13/313 forcing, cannot guarantee product<2.

All primality via deterministic trial division, all factors
verified in exact integers, and full product via Fraction.
"""
from fractions import Fraction
from math import isqrt, prod
from collections import defaultdict

E4_ODD_A = (
    3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,
    823,997,1249,1279,1459,1993,1999,2539,2557,2917,4999,5077,
    5113,5119,8191,9739,12703,12799,15991,16381,19477,20479,
    24979,31249,31981,38953,40903,41149,49957,49999,51199,
    62497,79999,81919,102397,131071,199999,204793,255847,
    327619,329191,409579,524287,635149,639949,655351,799999,
    819157,999979,
)
E2_EVEN_A = (
    3,7,11,13,19,31,37,43,61,73,79,127,157,199,313,397,487,
    499,859,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,
    4999,5077,5113,5119,6871,8191,9739,12703,12799,15991,
    16381,19477,20023,20479,24979,31249,31981,38953,40903,
    49957,49999,51199,62497,79999,81919,102397,131071,
    160183,199999,204793,219871,255847,327619,409579,
    524287,635149,639949,655351,799999,819157,999979,
)

E4_RATIO = Fraction(
    7662477704329444291791735135751545918093695610918010880000000000000000000000000000000000000000000000000000000000000000,
    3826302658929744754638461529999513427159716604299903463887056142660527880448550967423162190105323914851414107992734173,
)
E2_RATIO = Fraction(
    12554203470773361527671578846415332832204710888928069025792000000000000000000000000000000000000000000000000000000000000000,
    5667525739245270363987006421365470416787444735381991847353328139973268494813101101853872341487786304239097296721478478693,
)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factors(n):
    original=n;out=[];d=2
    while d*d<=n:
        if n%d:d+=1;continue
        k=0
        while n%d==0:n//=d;k+=1
        out.append((d,k));d+=1
    if n>1:out.append((n,1))
    assert prod(q**k for q,k in out)==original
    assert all(prime(q) for q,k in out)
    return out

def check(S,source,a_odd,expected_ratio):
    assert len(S)==len(set(S)) and len(S) in (66,70)
    assert S==tuple(sorted(S)) and all(p<=1_000_000 for p in S)
    assert all(prime(p) and p not in (2,5) for p in S)
    assert 3 in S and source in S
    parents=defaultdict(list)
    for p in S:
        for q,k in factors(p+1):
            if q in (2,5):continue
            assert k==1 and q in S and q<p,(p,q,k)
            parents[q].append(p)
            assert len(parents[q])==1,(q,parents[q])
    assert not parents[source],(source,parents[source])
    if a_odd:
        assert not parents[3]
        assert all(p==3 or p%3==1 for p in S)
        assert source==313 and len(S)==66
    else:
        bad=[p for p in S if p%3==2]
        assert bad==[11]
        assert parents[3]==[11]
        assert source==13 and len(S)==70
    actual=prod(Fraction(p+1,p) for p in S)
    assert actual==expected_ratio and actual>2
    print("EXACT_LOCAL_LP_BINARY_FEASIBLE_FOREST",source,a_odd,len(S))
    print("SUPPORT_PRODUCT_EXACT_GREATER_THAN_TWO",actual.numerator,actual.denominator)

def main():
    check(E4_ODD_A,313,True,E4_RATIO)
    check(E2_EVEN_A,13,False,E2_RATIO)
    print("TWO_EVEN_E_SOURCE_AWARE_LOCAL_LP_COUNTERMODELS_ACCEPTED")
    print("NEITHER_FOREST_IS_UNITARY_PERFECT_OR_AN_H2_SOLUTION")

if __name__=="__main__":
    main()
