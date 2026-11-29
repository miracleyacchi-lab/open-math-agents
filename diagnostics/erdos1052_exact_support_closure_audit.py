#!/usr/bin/env python3
"""Exact prime-support closure for fixed exponent pairs in Erdős 1052.

Under (2^a+1)(5^e+1) product(p+1) = 2^(a+1)5^e product(p),
the odd-prime support P (excluding 5) is uniquely determined by
the source factors 2^a+1 and 5^e+1 and iterated successors p+1.
This is an integer-only demonstration; the mathematical uniqueness
proof is in ERDOS1052_EXACT_SUPPORT_GENERATION_20261129.md.
Does NOT prove any uniform bound on a, nor Erdős 1052 finiteness.
"""
from collections import deque
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod

@lru_cache(maxsize=None)
def factors(n):
    assert n >= 1
    t=n; out=[]
    d=2
    while d*d <= n:
        if n%d:
            d=3 if d==2 else d+2
            continue
        k=0
        while n%d==0:
            n//=d;k+=1
        out.append((d,k))
        d=3 if d==2 else d+2
    if n>1:out.append((n,1))
    assert prod(q**k for q,k in out)==t
    return tuple(out)

def closure(a,e):
    assert a>=1 and e>=1
    q=deque()
    for source,v in (("two", 2**a+1), ("five",5**e+1)):
        q.extend((p,source,k) for p,k in factors(v) if p not in (2,5))
    P=set(); owners={}; conflicts=[]
    while q:
        p,origin,k=q.popleft()
        if p in owners:
            conflicts.append((p,origin,owners[p]))
            continue
        owners[p]=origin
        if k>1:
            conflicts.append((p,origin,"source_or_successor_square"))
        P.add(p)
        for r,power in factors(p+1):
            if r in (2,5):continue
            assert r<p, (r,p)
            q.append((r,f"successor_of_{p}",power))
    lhs=(2**a+1)*(5**e+1)*prod(p+1 for p in P)
    rhs=2**(a+1)*5**e*prod(P)
    n=2**a*5**e*prod(P)
    return (tuple(sorted(P)), conflicts, lhs==rhs, n, lhs, rhs)

def exhaustive_small_support():
    # Verify uniqueness independently of closure for a finite sample:
    # every P subset of {3,7,11,13,17,19,23}, all a<=5 and e<=3.
    Q=(3,7,11,13,17,19,23)
    checked=0; solutions=[]
    for a in range(1,6):
        for e in range(1,4):
            P0,conflicts,_,_,_,_=closure(a,e)
            for k in range(len(Q)+1):
                for P in combinations(Q,k):
                    checked+=1
                    lhs=(2**a+1)*(5**e+1)*prod(p+1 for p in P)
                    rhs=2**(a+1)*5**e*prod(P)
                    if lhs==rhs:
                        assert set(P)==set(P0)
                        assert not conflicts
                        solutions.append((a,e,P))
    return checked,solutions

def main():
    solutions=[]; conflicts=0
    for a in range(1,21):
        for e in range(1,9):
            P,bad,valid,n,lhs,rhs=closure(a,e)
            if bad: conflicts+=1
            if valid:
                assert not bad and lhs==2*n and rhs==2*n
                solutions.append((a,e,P,n))
    expected=(60,87360,146361946186458562560000)
    assert tuple(x[3] for x in solutions)==expected,solutions
    assert [(a,e) for a,e,_,_ in solutions]==[(2,1),(6,1),(18,4)]
    total,small=exhaustive_small_support()
    assert total==1920
    assert small==[(2,1,(3,))]
    print("SUPPORT_CLOSURE_DETERMINISTIC_INTEGER_CHECK_ACCEPTED")
    print(f"CHECKED_PAIRS=160; COLLISION_PAIRS={conflicts}; BALANCE_MATCHES={len(solutions)}")
    for a,e,P,n in solutions:
        print(f"KNOWN_UNITARY_PERFECT_EXAMPLE n={n} a={a} e={e} P={P}")
    print(f"INDEPENDENT_SMALL_SUPPORT_SUBSETS={total}; MATCHES={small}")
    print("NOT_A_GLOBAL_FINITENESS_PROOF")

if __name__=="__main__":
    main()
