#!/usr/bin/env python3
"""Exact finite dyadic exponent certificates, standard library only.

UNDER the published Erdos1052 sole-repeated-five unitary-perfect balance:
if a=v2(n) is even, 2<=a<=78, e=v5(n)>=41, and 8 does not divide e,
then a=22 is NECESSARY, not sufficient.

Uses certified parent implications: odd q!=5 from sources/successors
must lie in squarefree P; no duplicate q across the entire LHS;
odd e forbids p%3==2 in P; sum_{p in P} v2(p+1) = a.
If forced support saturates budget, v5 of the balance fixes e.

No factorization library or probable-prime tests. The finite arithmetic
certificate is NOT a pinned Lean kernel proof and NOT a solution of H2.
"""
from functools import lru_cache
from math import isqrt, prod
from collections import deque

# (a, roots for e odd, roots for e=2*odd, roots for e=4*odd).
# Roots are primes dividing 2^a+1; None signifies no exclusion found.
CERTIFICATES = (
(2, (), (), ()),
(4, (17,), (), ()),
(6, (13,), (13,), ()),
(8, (257,), (257,), (257,)),
(10, (41,), (41,), (41,)),
(12, (17,), (17,), (17,)),
(14, (29,), (29, 113), (29, 113)),
(16, (65537,), (65537,), (65537,)),
(18, (109,), (13,), (13, 37, 109)),
(20, (17,), (17,), (17,)),
(22, None, (2113,), None),
(24, (97,), (97,), (97,)),
(26, (53,), (53,), (53,)),
(28, (17,), (17,), (17,)),
(30, (41,), (13,), (13, 41)),
(32, (641,), (641,), (641,)),
(34, (137,), (137,), (137,)),
(36, (17,), (17,), (17,)),
(38, (229,), (525313,), (525313,)),
(40, (257,), (257,), (257,)),
(42, (29,), (13,), (14449,)),
(44, (17,), (17,), (17,)),
(46, (1013,), (277,), (1013,)),
(48, (193,), (193,), (193,)),
(50, (41,), (41,), (101,)),
(52, (17,), (17,), (17,)),
(54, (109,), (13,), (279073,)),
(56, (257,), (257,), (257,)),
(58, (107367629,), (107367629,), (107367629,)),
(60, (17,), (17,), (17,)),
(62, (8681,), (5581,), (8681,)),
(64, (274177,), (274177,), (274177,)),
(66, (312709,), (13,), (312709,)),
(68, (17,), (17,), (17,)),
(70, (29,), (41,), (7416361,)),
(72, (97,), (97,), (97,)),
(74, (149,), (593,), (593,)),
(76, (17,), (17,), (17,)),
(78, (53,), (13,), (53,)),
)
CASES = (("odd",3,1),("e2",13,2),("e4",313,4))

@lru_cache(None)
def prime(n: int) -> bool:
    if n<2: return False
    if n==2: return True
    if n%2==0: return False
    return all(n%d for d in range(3,isqrt(n)+1,2))

@lru_cache(None)
def factors(n: int):
    assert n>0
    t=n; arr=[]; d=2
    while d*d<=t:
        if t%d:
            d=3 if d==2 else d+2
            continue
        k=0
        while t%d==0: t//=d; k+=1
        arr.append((d,k))
        d=3 if d==2 else d+2
    if t>1: arr.append((t,1))
    assert n==prod(p**k for p,k in arr)
    assert all(prime(p) for p,k in arr)
    return tuple(arr)

def vp(n:int,p:int) -> int:
    assert n>0
    j=0
    while n%p==0: n//=p; j+=1
    return j

def verify(a, case, seed, d, roots):
    assert a>0 and a%2==0
    assert prime(seed) and seed not in (2,5)
    assert d in (1,2,4) and pow(5,d,seed)==seed-1
    origin={seed:[("five",d)]}
    Q=deque([seed])
    for p in roots:
        assert prime(p) and p not in (2,5) and pow(2,a,p)==p-1
        if pow(2,a,p*p)==p*p-1: return "SOURCE_SQUARE"
        origin.setdefault(p,[]).append(("two",a))
        Q.append(p)
    seen=set()
    while Q:
        p=Q.popleft()
        if len(origin[p])>1: return "REPEATED_PRIME"
        if p in seen: continue
        seen.add(p)
        assert prime(p) and p not in (2,5)
        if case=="odd" and p%3==2: return "ODD_E_BAD_MOD3"
        for q,k in factors(p+1):
            if q in (2,5):continue
            if k>1:return "SUCCESSOR_SQUARE"
            origin.setdefault(q,[]).append(("successor",p))
            if len(origin[q])>1:return "REPEATED_PRIME"
            Q.append(q)
    budget=sum(vp(p+1,2) for p in seen)
    if budget>a:return "DYADIC_BUDGET_EXCEEDED"
    if budget==a:
        forced_e=vp((1<<a)+1,5)+sum(vp(p+1,5) for p in seen)
        if forced_e<41:return "SATURATION_FORCES_E_BELOW_41"
    return "UNRESOLVED"

def main():
    covered={case:[] for case,_,_ in CASES}
    reasons={}
    for a,*roots_by_case in CERTIFICATES:
        for (case,seed,d), roots in zip(CASES,roots_by_case):
            if roots is None:continue
            reason=verify(a,case,seed,d,roots)
            assert reason!="UNRESOLVED",(a,case,roots)
            covered[case].append(a)
            reasons[(a,case)]=reason
    assert [row[0] for row in CERTIFICATES]==list(range(2,79,2))
    assert [len(covered[k]) for k,_,_ in CASES]==[38,39,38]
    assert covered["e2"]==list(range(2,79,2))
    assert [a for a,*_ in CERTIFICATES if a not in covered["odd"]]==[22]
    assert [a for a,*_ in CERTIFICATES if a not in covered["e4"]]==[22]
    assert len(reasons)==115
    for case,_,_ in CASES:
        print(f"CLASS={case} EXCLUDED={len(covered[case])}/39")
    print("ONLY_REMAINING_A_IN_TESTED_EVEN_RANGE=22")
    print("COVERED_COMBINATIONS=115 OF 117")
    print("CONDITIONAL_FINITE_RESULT: even 2<=a<=78 and e>=41 and 8-not-dividing-e => a=22")
    print("EXACT_FINITE_A_CERTIFICATES_ACCEPTED")

if __name__=="__main__": main()
