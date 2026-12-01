#!/usr/bin/env python3
"""Exact independent arithmetic certificates excluding a=750*t and a=778*t
for ANY even e not divisible by 8, with t odd, under the immutable
Erdős 1052 sole-repeated-five unitary-perfect balance.

Under 8∤e and e even, exactly:
  e=2*u, u odd: 13 | 5^e+1.
  e=4*u, u odd: 313 | 5^e+1, 157 | 313+1, 79 | 157+1.

For a=750*t (t odd), 13|2^a+1, causing cross-SOURCE collision
in e=2*u. For e=4*u, p=3001|2^a+1 and 79|3001+1,
so 79 occurs also in the forced 157+1 successor.

For a=778*t, p=51349|2^a+1; 13|p+1 and 79|p+1.
Thus e=2*u causes 13 SOURCE/SUCCESSOR overlap;
e=4*u causes the shared successor 79 of 51349 and 157.

All small primes are trial-proven; all residue arithmetic uses exact
pow(...,mod). Proof for all odd t,u is elementary odd-power lifting.
This is NOT a proof of the original H2 upper bound on a.
"""
from math import isqrt

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
R=(2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
   21,22,23,25,26,27,28,29,30,31,32)

def h2_displayed_exponent_filters(a,e):
    return (
        e>=41 and e%8!=0
        and (e%2==0 or e%6==1)
        and all(e%(2*d)!=d for d in D)
        and all(e%l!=0 for l in (11071,11497,18013))
        and a%6 not in (3,5) and a%10!=5 and a%14!=7
        and all(a%(2**(r+1))!=2**r for r in R)
    )

def main():
    assert all(prime(p) for p in (3,7,13,19,79,157,313,3001,51349))
    assert 5**2+1==26 and 5**4+1==626
    assert (5**2+1)%13==0 and (5**4+1)%313==0
    assert (313+1)%157==0 and (157+1)%79==0
    assert (3001+1)%79==0
    assert (51349+1)%13==0 and (51349+1)%79==0
    assert pow(2,750,13)==12
    assert pow(2,750,3001)==3000
    assert pow(2,778,51349)==51348
    # Independent finite regression of arbitrary odd-power lifting.
    for t in (1,3,5,7,9,11,19):
        assert pow(2,750*t,13)==12
        assert pow(2,750*t,3001)==3000
        assert pow(2,778*t,51349)==51348
        for u in (1,3,5,7,9,11):
            assert pow(5,2*u,13)==12
            assert pow(5,4*u,313)==312
    assert h2_displayed_exponent_filters(750,44)
    assert h2_displayed_exponent_filters(750,46)
    assert h2_displayed_exponent_filters(778,44)
    assert h2_displayed_exponent_filters(778,46)
    assert not h2_displayed_exponent_filters(750,42)
    for a in (750,778):
        for e in (44,46):
            print(f"EXACT_ORIGINAL_H2_EXPONENT_SURVIVOR_NOW_EXCLUDED a={a} e={e}")
    print("A750_E2ODD_13_CROSS_SOURCE_COLLISION_ACCEPTED")
    print("A750_E4ODD_79_SHARED_SUCCESSOR_COLLISION_ACCEPTED")
    print("A778_E2ODD_13_SOURCE_SUCCESSOR_COLLISION_ACCEPTED")
    print("A778_E4ODD_79_SHARED_SUCCESSOR_COLLISION_ACCEPTED")
    print("ALL_EVEN_E_NOT_DIVISIBLE_BY_EIGHT_A750_A778_ODD_MULTIPLES_EXCLUDED")
    print("ORIGINAL_ERDOS1052_H2_UNIFORM_UPPER_BOUND_STILL_OPEN")

if __name__=="__main__":
    main()
