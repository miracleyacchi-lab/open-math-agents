#!/usr/bin/env python3
"""Finite research audit for OEIS A153330 conjecture 3, NOT a proof.

Source: FormalConjectures/OEIS/153330.lean at pinned 9097e2f.
The question concerns a(n)=steps(n+1)-steps(n), where steps(n) is
the Collatz total stopping time. For a fixed finite cutoff, compute
each stopping time exactly via integer iteration, reject any detected
cycle or excessive orbit length instead of silently assuming convergence,
and compare |a(n)| to the numerical semigroup 5*N+8*N.

All integers >= 28 lie in this semigroup, by an explicit residue proof.
Below 28 the nonrepresentable values are exactly
{1,2,3,4,6,7,9,11,12,14,17,19,22,27}.
The original conjecture specifically exempts positive values 1,3,6.
WARNING: the pinned Lean hypothesis uses v != 1,3,6, rather than
|v| != 1,3,6, so it is slightly stronger than the explanatory prose
at negative values -1,-3,-6. Verify definitions before any claim.
"""
from __future__ import annotations
from collections import Counter
import argparse

HOLES = (1,2,3,4,6,7,9,11,12,14,17,19,22,27)
EXCLUDED_POSITIVE = {1,3,6}

def representable(n: int) -> bool:
    if n < 0:
        return False
    return any((n-8*y)%5 == 0 for y in range(min(n//8,4)+1))

def verify_semigroup():
    holes = tuple(n for n in range(28) if not representable(n))
    assert holes == HOLES, holes
    residue_choice = (0,2,4,1,3)
    for r, y in enumerate(residue_choice):
        assert 8*y % 5 == r
        first = next(n for n in range(28,33) if n%5==r)
        assert first >= 8*y
    for n in range(28,1001):
        assert representable(n), n

def steps(n:int,cache:dict[int,int],max_orbit:int=1000000)->int:
    assert n>=1
    sequence=[]
    seen=set()
    q=n
    while q not in cache:
        if q in seen:
            raise RuntimeError("Observed Collatz cycle outside cached terminal path")
        if len(sequence) >= max_orbit:
            raise RuntimeError("Orbit exceeded explicit cap; no convergence claim")
        sequence.append(q)
        seen.add(q)
        q=(q//2) if q%2==0 else (3*q+1)
    total=cache[q]
    for node in reversed(sequence):
        total+=1
        cache[node]=total
    return cache[n]

def audit(limit:int):
    verify_semigroup()
    cache={1:0}
    exceptions=Counter()
    bad=[]
    for n in range(1,limit+1):
        delta=steps(n+1,cache)-steps(n,cache)
        if abs(delta) in HOLES:
            exceptions[delta]+=1
        if delta not in EXCLUDED_POSITIVE and not representable(abs(delta)):
            bad.append((n,delta))
    assert limit>=5
    assert [steps(n+1,cache)-steps(n,cache) for n in (1,2,3,4,5)] == [1,6,-5,3,3]
    print("SEARCH_LIMIT",limit)
    print("MISSING_5x_8y_BELOW_28",HOLES)
    print("EXCEPTIONAL_VALUES_OBSERVED",sorted(exceptions.items()))
    print("FORMALIZED_A153330_CONJECTURE3_COUNTEREXAMPLES",len(bad),bad[:15])
    print("FINITE_AUDIT_ONLY_NO_UNBOUNDED_CONCLUSION")
    return not bad

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--limit",type=int,default=100000)
    args=parser.parse_args()
    if not (5<=args.limit<=1000000):
        raise SystemExit("Use 5<=limit<=1,000,000")
    raise SystemExit(0 if audit(args.limit) else 1)
