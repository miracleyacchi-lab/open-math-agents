#!/usr/bin/env python3
"""Exact all-even-e source-prime residue sieve for Erdős1052 H2.

UNIVERSAL theorem under the original squarefree odd-support balance:
if e even and 8 does not divide e, NO ordinary prime p dividing
2^a+1 may satisfy 1027=13*79 | p+1.

Proof: e=2*odd -> 13 is a five-source prime, colliding with p+1;
e=4*odd -> 313 forces 313->157->79 while 79 also divides p+1.
All proper odd source primes and the shared 79 have exponent at most
one on the left of the unchanged unitary-perfect balance.

Find ALL prime p=1027*k-1 <=10^6 by deterministic trial division.
For each p with EVEN ord_p(2), d=ord_p(2)/2 satisfies p|2^d+1
and eliminates the INFINITE dyadic exponent family a=d*(odd)
in the EVEN-e original H2 branch, by odd-power divisibility.

The finite scan discovers candidates; it is NOT a global upper bound
on a or a complete scan of unbounded source primes. Exact arithmetic
and no external dependencies, floats or probable-prime claims.
"""
from math import isqrt, prod
MODULUS=1027
LIMIT=1_000_000
# Original pinned H2 exponent-only displayed restrictions.
R=(2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
   21,22,23,25,26,27,28,29,30,31,32)
D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def factor(n):
    original=n
    out=[]
    d=2
    while d*d<=n:
        if n%d:d+=1;continue
        power=0
        while n%d==0:n//=d;power+=1
        out.append((d,power))
        d+=1
    if n>1:out.append((n,1))
    assert prod(q**e for q,e in out)==original
    assert all(prime(q) for q,e in out)
    return tuple(out)

def mult_order(base,p):
    assert prime(p) and p!=base
    n=p-1
    for q,_ in factor(n):
        while n%q==0 and pow(base,n//q,p)==1:
            n//=q
    assert pow(base,n,p)==1
    assert all(pow(base,n//q,p)!=1 for q,_ in factor(n))
    return n

def original_displayed_exponents_allow(a,e):
    return (
        e>=41 and e%8!=0 and (e%2==0 or e%6==1)
        and all(e%(2*d)!=d for d in D)
        and all(e%u!=0 for u in (11071,11497,18013))
        and a%6 not in (3,5) and a%10!=5 and a%14!=7
        and all(a%(2**(t+1))!=2**t for t in R)
    )

def main():
    assert MODULUS==13*79
    primes=[]
    seeds=[]
    for k in range(1,(LIMIT+1)//MODULUS+1):
        p=MODULUS*k-1
        if p>LIMIT or not prime(p):continue
        primes.append(p)
        o=mult_order(2,p)
        if o%2:continue
        d=o//2
        assert pow(2,d,p)==p-1
        assert (p+1)%13==0 and (p+1)%79==0
        for t in (1,3,5,7,11):
            assert pow(2,d*t,p)==p-1
        seeds.append((d,p))
    assert len(primes)==99,(len(primes),primes)
    assert len(seeds)==63,(len(seeds),seeds)
    eligible=[(d,p) for d,p in seeds
              if original_displayed_exponents_allow(d,44)
              and original_displayed_exponents_allow(d,46)]
    assert len(eligible)==30,(len(eligible),eligible)
    assert (1026,2053) in eligible
    assert (778,51349) in eligible
    assert (7702,30809) in eligible
    assert len(set(d for d,p in seeds))==len(seeds)
    # The actual H2 mathematical exclusion is not restricted to
    # a=d: every odd t is excluded and a may exceed ANY fixed bound.
    print("ODD_PRIME_CANDIDATES_MOD1027_UP_TO_ONE_MILLION",len(primes))
    print("EXACT_EVEN_MULTIPLICATIVE_ORDER_SEEDS",len(seeds))
    print("DISPLAYED_H2_EXPONENT_ADMISSIBLE_SEEDS",len(eligible))
    print("FIRST_ADMISSIBLE_SEEDS",eligible[:10])
    print("EXACT_SOURCE_PRIME_1027_RESIDUE_ARITHMETIC_ACCEPTED")
    print("NO_UNIFORM_A_UPPER_BOUND_OR_ORIGINAL_H2_PROOF_CLAIMED")

if __name__=="__main__":
    main()
