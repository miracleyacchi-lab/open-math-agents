#!/usr/bin/env python3
"""Exact small-prime diagnostics for the unitary-perfect odd-five branch.

The outputs are necessary exponent restrictions under the *proved*
unitary balance; they are NOT unitary-perfect number counterexamples
or a bound on the dyadic exponent. No numerical truncation establishes
the universal congruence theorem; see Erdos1052OddFiveTwoAdic.lean.
"""
from math import isqrt

def isprime(n):
    if n < 2:
        return False
    for d in range(2,isqrt(n)+1):
        if n%d==0:
            return False
    return True

def prime_factorization(n):
    result=[]
    d=2
    while d*d<=n:
        count=0
        while n%d==0:
            count+=1
            n//=d
        if count:result.append((d,count))
        d+=1
    if n>1:result.append((n,1))
    return result

def check_seed(d,q):
    assert isprime(q) and q not in (2,5) and q%3==2
    assert pow(2,d,q)==q-1
    return True

for d,q in [(10,41),(14,29),(26,53),(34,137),(46,1013),(86,173)]:
    assert check_seed(d,q)
    print(f"EXCLUDED_ODD_MULTIPLES_OF_{d}: prime={q}, q_mod3={q%3}")

# These a values are not excluded by the odd-five/2-mod-4 lemma
# or by these six prime seeds. This is a rigorous negative diagnostic:
# infinitely many a=4k+2 remain at the congruence level.
for a in [2,6,18,22,38,54]:
    assert a%4==2
    witnesses=[(d,q) for d,q in [(10,41),(14,29),(26,53),(34,137),(46,1013),(86,173)]
               if a%d==0 and (a//d)%2==1]
    assert not witnesses
    if a<=54:
        factors=prime_factorization(2**a+1)
        bad=[p for p,v in factors if p not in (2,5) and p%3==2]
        print("UNRESOLVED_EXPONENT_PATTERN",a,"factorization",factors,
              "bad_2mod3",bad)

assert pow(5,43,3)==2
for k in range(2,80):
    # 2^(2^k)+1 is 2 mod 15, so it has a prime q != 2,5
    # with q % 3 = 2; such q contradicts the existing support lemma.
    exponent=2**k
    assert (pow(2,exponent,15)+1)%15==2
print("POW2_FAMILY_EXCLUDED_FOR_ODD_E: k>=2 (checked first 78, proved symbolically by congruence)")
