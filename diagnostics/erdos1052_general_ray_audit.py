#!/usr/bin/env python3
"""Exact regression + terminating search for off-ray bounded supports.
The all-denominator theorem is mathematical; finite checks only regression.
"""
from fractions import Fraction as Q
from math import gcd, prod
from argparse import ArgumentParser
from erdos1052_unbounded_five_prefix import graph

def strip(n, smooth=(2,5)):
    for p in smooth:
        while n%p==0:
            n//=p
    return n

def smooth_multipliers(B):
    a=2
    while a<=B:
        m=a
        while m<=B:
            yield m
            m*=5
        a*=2

def reverse_audit(max_D=1000):
    vertices=edges=0
    for D in range(1,max_D+1):
        Z={z for z in range(1,D+1) if gcd(z,10)==1}
        incoming={}
        for m in smooth_multipliers(2*D):
            for z in range(D//m+1,2*D//m+1):
                w=m*z-D
                if z not in Z or w not in Z:continue
                assert strip(w+D)==z
                assert (w+D)//strip(w+D)==m
                assert w not in incoming,(D,w,z,m,incoming.get(w))
                incoming[w]=(z,m)
                edges+=1
        vertices+=len(Z)
    print('REVERSE_UNIQUENESS_REGRESSION',max_D,vertices,edges,flush=True)

def r(a,e):return Q(2**(a+1),2**a+1)*Q(5**e,5**e+1)
def c(e):return Q(2*5**e,5**e+1)

def least_e(V,e0):
    """Smallest integer e>=e0 with V<=C_e; assumes V<2."""
    assert V<2 and e0>=1
    q=V/(2-V)
    if 5**e0>=q:return e0
    lo=e0;hi=2*e0
    while 5**hi<q:lo=hi;hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if 5**m>=q:hi=m
        else:lo=m
    assert 5**hi>=q and 5**(hi-1)<q
    return hi

def prefix_test(B,K,e0=1):
    """If no witness, no balance with a>=B,e>=e0,K(P)<=K.
    A witness is a relaxed prefix only, not a solution.
    """
    assert B>K+2 and e0>=1
    w=1-Q(K+2,B)
    dy=Q(2**B,2**B+1)
    minimum=w*dy*c(e0)
    C,d,F=graph(B)
    keys=sorted(p for p in C if len(C[p])-d[p]<=K and F[p]<2)
    visited=pruned=0
    def feasible(V):
        if not minimum<=V<2:return None
        e=least_e(V,e0)
        if w*dy*c(e)<=V:return e
        return None
    def upper(S,budget):
        ans=Q(1)
        for q in keys:
            if budget==0:break
            if q not in S:
                ans*=Q(q+1,q);budget-=1
        return ans
    def dfs(opts,i,S,V,budget,roots):
        nonlocal visited,pruned
        visited+=1
        e=feasible(V)
        if e is not None:return (roots,sorted(S),str(V),e)
        if budget==0 or V*upper(S,budget)<minimum:
            pruned+=1;return None
        for j in range(i,len(opts)):
            q=opts[j]
            if len(C[q])>budget or C[q]&S:continue
            Z=V*F[q]
            if Z>=2:continue
            ans=dfs(opts,j+1,S|C[q],Z,budget-len(C[q]),roots+[q])
            if ans is not None:return ans
        return None
    e=feasible(Q(1))
    if e is not None:return dict(B=B,K=K,e0=e0,witness=([],[],'1',e),visited=1,pruned=0)
    for p in keys:
        budget=K-len(C[p])+d[p]
        opts=[q for q in keys if (d[q],q)<(d[p],p) and len(C[q])<=budget and not C[q]&C[p]]
        ans=dfs(opts,0,C[p],F[p],budget,[p])
        if ans is not None:return dict(B=B,K=K,e0=e0,witness=ans,visited=visited,pruned=pruned)
    return dict(B=B,K=K,e0=e0,witness=None,visited=visited,pruned=pruned)

def find_bound(K,e0=1,start=32,max_B=0):
    B=max(start,K+3)
    while not max_B or B<=max_B:
        result=prefix_test(B,K,e0)
        print(result,flush=True)
        if result['witness'] is None:
            print('EXACT_BOUND',K,e0,B-1,flush=True)
            return B-1
        B*=2
    print('NO_BOUND_WITHIN_REQUESTED_CUTOFFS',K,e0,flush=True)
    return None

def self_test():
    reverse_audit()
    n=0
    for d in range(1,100):
        for a in range(1,2*d):
            V=Q(a,d)
            for e0 in (1,2,41):
                e=least_e(V,e0)
                assert V<=c(e) and (e==e0 or V>c(e-1))
                n+=1
    print('LEAST_E_REGRESSION',n,flush=True)
    for K in range(5):
        find_bound(K,41,max_B=8192)
    print('GENERAL_RAY_REGRESSION_ACCEPTED',flush=True)

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--self-test',action='store_true');p.add_argument('--K',type=int,default=0);p.add_argument('--min-e',type=int,default=1);p.add_argument('--start',type=int,default=32);p.add_argument('--max-B',type=int,default=8192)
    a=p.parse_args();assert a.K>=0 and a.min_e>=1
    if a.self_test:self_test()
    else:find_bound(a.K,a.min_e,a.start,a.max_B)
