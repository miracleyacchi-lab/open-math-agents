#!/usr/bin/env python3
"""Exact two-valuation-budget characterization for FIXED exponent pairs.

For fixed a>=1,e>=1, form P by recursively closing all odd primes
q!=5 in 2^a+1 and 5^e+1 under odd q!=5 dividing p+1.
If each such prime occurs EXACTLY ONCE across both source factors
and all successor factors, all non-{2,5} prime powers agree
on the two sides of the original unitary-perfect identity.

Under that FULL source/child exhaustion and uniqueness assumption,
the original unitary-perfect balance is equivalent to JUST:
  sum_{p in P} v2(p+1) = a,
  v5(2^a+1)+sum_{p in P} v5(p+1) = e.

This uses elementary uniqueness of prime factorization and does
NOT imply a uniform bound on a or resolve the original H2.
160 fixed exponent pairs are independently checked with exact ints.
"""
from collections import Counter,deque
from functools import lru_cache
from math import prod

@lru_cache(None)
def factor(n):
    assert n>0
    original=n;out=[];d=2
    while d*d<=n:
        if n%d:d+=1;continue
        k=0
        while n%d==0:n//=d;k+=1
        out.append((d,k));d+=1
    if n>1:out.append((n,1))
    assert original==prod(p**k for p,k in out)
    return tuple(out)

def vp(n,p):
    j=0
    while n%p==0:n//=p;j+=1
    return j

def candidate(a,e):
    A,B=2**a+1,5**e+1
    queue=deque()
    owner_count=Counter()
    for source in (A,B):
        for q,k in factor(source):
            if q in (2,5):continue
            owner_count[q]+=k;queue.append(q)
    P=set()
    while queue:
        p=queue.popleft()
        if p in P:continue
        P.add(p)
        for q,k in factor(p+1):
            if q in (2,5):continue
            owner_count[q]+=k;queue.append(q)
    unique=all(k==1 for k in owner_count.values())
    two=sum(vp(p+1,2) for p in P)
    five=vp(A,5)+sum(vp(p+1,5) for p in P)
    budgets=(two==a and five==e)
    lhs=A*B*prod(p+1 for p in P)
    rhs=2**(a+1)*5**e*prod(P)
    assert (lhs==rhs)==(unique and budgets),(a,e,unique,two,five,len(P))
    return unique,budgets,lhs==rhs,tuple(sorted(P))

def main():
    solutions=[];unique_count=0;budgets_count=0
    for a in range(1,21):
        for e in range(1,9):
            unique,budgets,valid,P=candidate(a,e)
            unique_count+=int(unique)
            budgets_count+=int(budgets)
            if valid:solutions.append((a,e,2**a*5**e*prod(P)))
    expected=[(2,1,60),(6,1,87360),
              (18,4,146361946186458562560000)]
    assert solutions==expected
    print("EXACT_FIXED_EXPONENT_PAIRS_CHECKED",160)
    print("PRIME_OWNERSHIP_UNIQUE_CASES",unique_count)
    print("TWO_ADIC_AND_FIVE_ADIC_BUDGET_MATCHES",budgets_count)
    print("KNOWN_UNITARY_PERFECT_POSITIVE_CONTROLS",solutions)
    print("EXACT_TWO_VALUATION_BUDGET_EQUIVALENCE_160_PAIRS_ACCEPTED")
    print("ORIGINAL_H2_UNIFORM_A_UPPER_BOUND_UNPROVED")

if __name__=="__main__":
    main()
