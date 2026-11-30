#!/usr/bin/env python3
"""Exact prefix test. See ERDOS1052_SINGLE_RAY_IRRATIONALITY_20261130.md."""
from fractions import Fraction as Q
from math import isqrt
import argparse

def spf_table(n):
    s=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if s[p]==p:
            for k in range(p*p,n+1,p):
                if s[k]==k:s[k]=p
    return s

def factors(n,s):
    out={}
    while n>1:
        p=s[n];out[p]=out.get(p,0)+1;n//=p
    return out

def graph(B):
    s=spf_table(B+1);cl={};depth={};prod={};five={}
    for p in range(3,B+1,2):
        if p==5 or s[p]!=p:continue
        c={p};d=1;f=Q(p+1,p);v=int((p+1)%5==0)
        for q,m in factors(p+1,s).items():
            if q in (2,5):continue
            if m!=1 or q not in cl or not c.isdisjoint(cl[q]):break
            c.update(cl[q]);d=max(d,depth[q]+1);f*=prod[q];v+=five[q]
        else:
            cl[p]=frozenset(c);depth[p]=d;prod[p]=f;five[p]=v
    return cl,depth,prod,five

def upper_target(e):return Q(2*5**e,5**e+1)
def lower_target(a,e):return Q(2**a,2**a+1)*upper_target(e)

def intervals(B,min_e):
    cut=max(B,min_e)
    return [(lower_target(B,e),upper_target(e),e) for e in range(min_e,cut)]+[(lower_target(B,cut),Q(2),f'>={cut}')]

def prefix_search(B,K,M,min_e=1):
    g=Q(K+2,B)
    if g>=1:raise ValueError('cutoff must exceed K+2')
    cl,depth,prod,five=graph(B)
    keys=[p for p in cl if len(cl[p])-depth[p]<=K and five[p]<=M and prod[p]<=2]
    ranges=[(lo*(1-g),hi,e) for lo,hi,e in intervals(B,min_e)]
    count=0
    def dfs(i,roots,S,d,F,v):
        nonlocal count
        count+=1
        for lo,hi,e in ranges:
            if lo<=F<=hi:
                return dict(roots=roots,primes=sorted(S),depth=d,product=str(F),possible_e=e,examined=count)
        if len(roots)>=K+1:return None
        for j in range(i,len(keys)):
            p=keys[j]
            if not S.isdisjoint(cl[p]) or v+five[p]>M:continue
            nd=max(d,depth[p]);ns=S|cl[p]
            if len(ns)-nd>K:continue
            nf=F*prod[p]
            if nf>2:continue
            r=dfs(j+1,roots+[p],ns,nd,nf,v+five[p])
            if r is not None:return r
        return None
    witness=dfs(0,[],frozenset(),0,Q(1),0)
    return witness,count,len(keys)

def find_bound(K,M,min_e=1,start=32,max_B=None):
    B=max(start,K+3)
    while max_B is None or B<=max_B:
        w,count,eligible=prefix_search(B,K,M,min_e)
        print(f'B={B} K={K} M={M} min_e={min_e} eligible_roots={eligible} examined={count} witness={w}',flush=True)
        if w is None:
            print(f'EXACT_CONDITIONAL_BOUND a <= {B-1}',flush=True)
            return B-1
        B*=2
    print('NO_BOUND_WITHIN_REQUESTED_CUTOFFS',flush=True)
    return None

def self_test():
    examples=[(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]
    for a,e,P in examples:
        F=Q(1)
        for p in P:F*=Q(p+1,p)
        assert F==lower_target(a,e)
        full_depth=graph(max(P))[1]
        K=len(P)-max(full_depth[p] for p in P)
        for B in (5,16,32,128,512):
            S={p for p in P if p<=B};cl,depth,prod,five=graph(B)
            assert all(p in cl and cl[p]<=S for p in S)
            d=max((depth[p] for p in S),default=0)
            F0=Q(1)
            for p in S:F0*=Q(p+1,p)
            if Q(K+2,B)<1:assert F<=F0/(1-Q(K+2,B))
            assert len(S)-d<=K
    for p in (3,7,11,13,19,31):
        for hs in ((1,),(2,),(1,2),(3,1,2),(2,4,1,3)):
            x=0
            for i in range(1,p+1):
                for h in hs:x=(2**h*x-1)%p
                if x==0:break
            else:raise AssertionError((p,hs))
    print('EXACT_REGRESSION_ACCEPTED')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--K',type=int,default=0)
    parser.add_argument('--M',type=int,default=1)
    parser.add_argument('--min-e',type=int,default=1)
    parser.add_argument('--start',type=int,default=32)
    parser.add_argument('--max-B',type=int,default=4096)
    parser.add_argument('--self-test',action='store_true')
    args=parser.parse_args()
    assert args.K>=0 and args.M>=0 and args.min_e>=1
    if args.self_test:self_test()
    else:find_bound(args.K,args.M,args.min_e,args.start,args.max_B or None)
