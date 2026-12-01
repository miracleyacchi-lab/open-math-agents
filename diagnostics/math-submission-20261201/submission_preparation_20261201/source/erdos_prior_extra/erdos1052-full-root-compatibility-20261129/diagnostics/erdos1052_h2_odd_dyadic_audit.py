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

# These examples are not excluded by the initial direct prime-seed test.
# In contrast, 26, 30 and 34 ARE excluded by d=26, 10, 34 respectively.
# They remain candidates only at this *limited* local sieve level;
# the successor-closure check below may eliminate additional examples.
# This is not a construction of unitary perfect numbers.
for a in [2,6,22]:
    assert a%4==2
    witnesses=[(d,q) for d,q in [(10,41),(14,29),(26,53),(34,137),(46,1013),(86,173)]
               if a%d==0 and (a//d)%2==1]
    assert not witnesses
    if a<=54:
        factors=prime_factorization(2**a+1)
        bad=[p for p,v in factors if p not in (2,5) and p%3==2]
        print("UNRESOLVED_EXPONENT_PATTERN",a,"factorization",factors,
              "bad_2mod3",bad)

# Successor-prime closure: if q is a simple odd support prime,
# every odd prime r|q+1 other than 5 is forced into the support;
# when e is odd, r%3=2 is disallowed.
FIVE_E_SEEDS = [
    (11, 67, 17), (43, 9547, 11), (61, 367, 23),
    (97, 29683, 41), (107, 643, 23), (127, 2287, 11),
]
TWO_A_SEEDS = [
    (18, 109, 11), (38, 229, 23), (42, 1429, 11),
    (62, 49477, 11), (86, 101653, 53),
    (102, 409, 41), (118, 3541, 11),
]
for name,base,seeds in (("E",5,FIVE_E_SEEDS),("A",2,TWO_A_SEEDS)):
    for d,q,r in seeds:
        assert isprime(q) and isprime(r)
        assert q not in (2,5) and r not in (2,5)
        assert q%3==1 and r%3==2
        assert pow(base,d,q)==q-1
        assert (q+1)%r==0
        print(f"SECOND_GENERATION_EXCLUSION {name} odd multiple of {d}",
              f"q={q}, successor prime r={r}")
assert any(d==43 and q==9547 and r==11 for d,q,r in FIVE_E_SEEDS)

# Regression check: the earlier examples 26,30,34 are actually excluded
# by the existing first-generation exponent obstruction.
for a,d in [(26,26),(30,10),(34,34)]:
    assert a%d==0 and (a//d)%2==1

assert pow(5,43,3)==2
for k in range(2,80):
    # 2^(2^k)+1 is 2 mod 15, so it has a prime q != 2,5
    # with q % 3 = 2; such q contradicts the existing support lemma.
    exponent=2**k
    assert (pow(2,exponent,15)+1)%15==2
print("POW2_FAMILY_EXCLUDED_FOR_ODD_E: k>=2 (checked first 78, proved symbolically by congruence)")
