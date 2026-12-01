#!/usr/bin/env python3
"""Finite chain separation certificate. All tests exact integer/rational.
A node consists of a prefix forest, its currently unparented roots, and the
remaining charge. New labels above cutoff must form one ancestor path.
A resource-limited search is OPEN, never a proof of separation.
"""
from fractions import Fraction as Q
from math import prod,isqrt
import json,sys
from functools import lru_cache

@lru_cache(None)
def prime(p):
    if p<2: return False
    if p%2==0: return p==2
    return all(p%d for d in range(3,isqrt(p)+1,2))

def smooth_factors(n):
    h=t=0
    while n%2==0: h+=1;n//=2
    while n%5==0: t+=1;n//=5
    return h,t,n

def subsets(roots):
    out=[(1,())]
    for p in roots: out += [(m*p,c+(p,)) for m,c in out]
    return out

def ratio(w):
    n=5**w;return Q(n,2**(n.bit_length()-1))

def choices(R,last,cap,budget,mandatory):
    for m,C in subsets(R):
        if mandatory and last not in C:continue
        for t in range(budget+1):
            z=2*5**t*m
            while z-1<=cap:
                p=z-1;z*=2
                if p>last and p!=5 and prime(p):yield p,C,t

def prefix_forests(H,W):
    # Complete lower prefix. No ordinary prime may be supplied twice.
    # Exclude 2,5; p+1 factors completely over 2,5 and selected roots.
    states=[((),(),0,Q(1))]
    for p in range(3,H+1,2):
        if p==5 or not prime(p):continue
        h,t,m=smooth_factors(p+1)
        for S,R,used,F in states[:]:
            if used+t>W:continue
            child=tuple(r for r in R if m%r==0)
            if prod(child)!=m:continue
            states.append((S+(p,),tuple(r for r in R if r not in child)+(p,),used+t,F*Q(p+1,p)))
    return states

def solve(H,W,limit=100000,label_limit=10**9):
    T=ratio(W); initial=prefix_forests(H,W); visited=0; checked=0; mx=0; gap=None; depth=0; reason=None
    todo=[(R,0,W-used,F,0) for S,R,used,F in initial]
    while todo:
        R,last,budget,F,d=todo.pop();visited+=1;depth=max(depth,d)
        if F==T: raise AssertionError('odd denominator cannot equal T')
        delta=abs(T-F)/2
        gap=delta if gap is None else min(gap,delta)
        if F>T:continue
        # If F_final within delta of T then next high p <=1+4F/(T-F)
        cap=int(1+4*F/(T-F));mx=max(mx,cap)
        if visited>limit or cap>label_limit:
            reason='resource limit';break
        # last=0 denotes no high vertex yet; require p>H.
        for p,C,t in choices(R,max(H,last),cap,budget,last!=0):
            checked+=1
            todo.append((tuple(r for r in R if r not in C)+(p,),p,budget-t,F*Q(p+1,p),d+1))
    # finite completed tree -> all tails at distance >= minimum delta
    # For half source R_s=1 +/-2^-m+2^-(2m+1), m>=1,
    # |T/R_s-T| <= 4*2^-m. Choose m so 4*2^-m < gap.
    mcap=None
    if reason is None:
        mcap=1
        while Q(4,2**mcap)>=gap:mcap+=1
    return dict(H=H,W=W,T=str(T),prefixes=len(initial),nodes=visited,edges=checked,max_bound=mx,max_depth=depth,status='CLOSED' if reason is None else 'OPEN',gap=str(gap) if reason is None else None,m_excluded_from=mcap,reason=reason)

if __name__=='__main__':
    rows=[solve(H,W) for H in (3,7,13,19,31,43,61) for W in range(1,21)]
    print(json.dumps(rows,indent=2,sort_keys=True))
