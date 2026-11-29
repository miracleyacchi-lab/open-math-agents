#!/usr/bin/env python3
"""Exact finite countermodel to weak Erdős1052 H2 root-order constraints.

The explicit 40-prime set satisfies all LOCAL odd-e prime-support
constraints, and each root individually can originate in 2^a+1
for an a=2*(odd), or 5^e+1 for an odd e with 3 not dividing e.

Its exact product of (1+1/p) is > 2. THIS IS NOT AN ACTUAL
UNITARY-PERFECT NUMBER: root 313 would force a=78*odd (already excluded
by a pinned Lean auxiliary lemma), and root 12703 would force 29|e
(forbidden in H2). A single source exponent must serve ALL roots;
individual order admissibility is not sufficient.

No external libraries, no floating-point inequality, no probable
primality. Factorization and multiplicative orders are exact.
"""
from math import isqrt, prod
from fractions import Fraction
from collections import defaultdict

P = (
    3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,
    499,823,997,1249,1279,1459,1993,1999,2539,2557,2917,5077,
    8191,9739,12703,15991,16381,19477,24979,31249,31981,
    38953,41149,49957,
)
EXPECTED_ROOTS = (
    3,313,1993,2557,2917,5077,12703,16381,31249,31981,
    38953,41149,49957,
)
EXACT_RATIO = Fraction(
    2361183241434822606848000000000000000000000000000,
    1180099510157067414095288865830460908382172055793,
)

def prime(n):
    if n < 2: return False
    return all(n % d for d in range(2, isqrt(n)+1))

def factor(n):
    original = n; out = []; k=2
    while k*k<=n:
        if n%k:
            k += 1; continue
        power=0
        while n%k==0:
            n//=k;power+=1
        out.append((k,power))
        k+=1
    if n>1:out.append((n,1))
    assert original == prod(p**e for p,e in out)
    assert all(prime(p) for p,_ in out)
    return out

def order(base, p):
    assert prime(p) and p != base
    n=p-1
    for q, e in factor(n):
        while n%q==0 and pow(base,n//q,p)==1:
            n//=q
    assert pow(base,n,p)==1
    assert all(pow(base,n//q,p)!=1 for q,e in factor(n))
    return n

def v2(n):
    assert n>0
    count=0
    while n%2==0:
        n//=2;count+=1
    return count

def main():
    assert len(P)==len(set(P))==40 and 3 in P and 5 not in P
    assert all(prime(p) and (p==3 or p%3==1) for p in P)
    pred=defaultdict(list)
    for p in P:
        for q,multiplicity in factor(p+1):
            if q in (2,5):
                continue
            assert multiplicity==1
            assert q in P and q<p
            pred[q].append(p)
            assert len(pred[q])==1, (q,p,pred[q])
    roots=tuple(p for p in P if not pred[p])
    assert roots==EXPECTED_ROOTS
    for q in roots:
        o2=order(2,q)
        o5=order(5,q)
        possible_two = v2(o2)==2
        possible_five = v2(o5)==1 and (o5//2)%3!=0
        assert possible_two or possible_five, (q,o2,o5)
    product=prod(Fraction(p+1,p) for p in P)
    assert product==EXACT_RATIO and product>2
    assert pred[1999]==[15991]
    assert 1999 < 10_000 < 15991
    assert 15991+1 == 8*1999
    assert pow(2,333,1999)==1 and pow(5,999,1999)==1
    print("CUTOFF_BOUNDARY_EXTERNAL_PARENT_ACCEPTED q=1999 cutoff=10000 p=15991")
    print("EXACT_40_PRIME_LOCAL_ORDER_COMPATIBLE_FOREST_ACCEPTED")
    print("EXACT_PRODUCT_GREATER_THAN_TWO",product.numerator,product.denominator)
    # p=313 has no predecessor, ord313(2)=156 and ord313(5)=8.
    # In odd-e case it must be a 2-source and any a=78*(odd).
    assert not pred[313] and order(2,313)==156 and order(5,313)==8
    # a=78*(odd) is already eliminated by owner-kernel-accepted
    # no_odd_two_multiple_78 in SourceSuccessorCollision.
    # p=12703 has no predecessor; ord(2) odd and ord(5)=4234.
    # Hence e is an odd multiple of 2117=29*73, forbidden by H2.
    assert not pred[12703]
    assert order(2,12703)==2117 and order(5,12703)==4234
    assert 2117==29*73
    print("ROOT_313_FORCES_FORBIDDEN_A_ODD_MULTIPLE_OF_78")
    print("ROOT_12703_FORCES_FORBIDDEN_E_DIVISIBLE_BY_29")
    print("NO_UNCONDITIONAL_UPPER_BOUND_ON_A_PROVED")

if __name__=="__main__":
    main()
