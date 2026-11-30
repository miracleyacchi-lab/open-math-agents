#!/usr/bin/env python3
"""Exact finite-prefix exclusion with unbounded five-bearing count.
Only Python integer/Fraction arithmetic. No claims for cutoffs that have a witness.
"""
from fractions import Fraction as Q
from math import isqrt, prod
import argparse

def graph(B):
    spf=list(range(B+2))
    for p in range(2,isqrt(B+1)+1):
        if spf[p]==p:
            for j in range(p*p,B+2,p):
                if spf[j]==j:spf[j]=p
    C={};depth={};F={}
    for p in range(3,B+1,2):
        if p==5 or spf[p]!=p:continue
        x=p+1;f={}
        while x>1:
            q=spf[x];f[q]=f.get(q,0)+1;x//=q
        S={p};d=1;v=Q(p+1,p)
        for q,k in f.items():
            if q in (2,5):continue
            if k!=1 or q not in C or not S.isdisjoint(C[q]):break
            S.update(C[q]);d=max(d,depth[q]+1);v*=F[q]
        else:C[p]=frozenset(S);depth[p]=d;F[p]=v
    return C,depth,F

def search(B,K,a0=7,e0=41,exclude41=False,source=()):
    # An actual support with a>=a0,e>=e0 satisfies F(P)>=target.
    # Prefix tail <=(K+2)/B; the prefix must satisfy F(S)>=target*(1-g).
    assert B>K+2 and a0>=1 and e0>=1
    target=Q(2**(a0+1),2**a0+1)*Q(5**e0,5**e0+1)*(1-Q(K+2,B))
    C,d,F=graph(B)
    source=set(source)
    assert source<=C.keys()
    keys=sorted(p for p in C if len(C[p])-d[p]<=K and F[p]<2 and (not exclude41 or 41 not in C[p]) and (C[p]-{p}).isdisjoint(source))
    # Each nonempty prefix is a union of disjoint descendant closures of its roots.
    # Designate a maximum-depth root, breaking ties by prime size. All other trees
    # contribute at most K-(size(main)-depth(main)) additional vertices.
    examined=0;pruned=0
    def extra_bound(S,budget):
        # Any additional primes are distinct and among these eligible vertices.
        # Taking the smallest available ones ignores all constraints, so is an upper bound.
        z=Q(1);n=0
        for q in keys:
            if n>=budget:break
            if q not in S:z*=Q(q+1,q);n+=1
        return z
    def dfs(opts,i,S,V,budget,roots):
        nonlocal examined,pruned
        examined+=1
        if target<=V<2 and source<=S:return (roots,sorted(S),str(V))
        if budget==0 or V*extra_bound(S,budget)<target:
            pruned+=1;return None
        for j in range(i,len(opts)):
            q=opts[j];k=len(C[q])
            if k>budget or not C[q].isdisjoint(S):continue
            z=V*F[q]
            if z>=2:continue
            u=dfs(opts,j+1,S|C[q],z,budget-k,roots+[q])
            if u is not None:return u
        return None
    if target<=1:return dict(B=B,K=K,a0=a0,witness=([],[],'1'),examined=1,pruned=0)
    for p in keys:
        left=K-len(C[p])+d[p]
        S=C[p];V=F[p];roots=[p]
        # Every source prime is an internal root, never an ordinary child.
        for q in sorted(source-{p}):
            if q not in keys or (d[q],q)>=(d[p],p) or len(C[q])>left or not C[q].isdisjoint(S):break
            S=S|C[q];V*=F[q];left-=len(C[q]);roots.append(q)
        else:
            if V>=2:continue
            opts=[q for q in keys if q not in roots and (d[q],q)<(d[p],p) and len(C[q])<=left and C[q].isdisjoint(S)]
            w=dfs(opts,0,S,V,left,roots)
            if w is not None:return dict(B=B,K=K,a0=a0,source=sorted(source),witness=w,examined=examined,pruned=pruned)
    return dict(B=B,K=K,a0=a0,source=sorted(source),witness=None,examined=examined,pruned=pruned)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--K',type=int,required=True);p.add_argument('--B',type=int,required=True);p.add_argument('--a0',type=int,default=14);p.add_argument('--exclude41',action='store_true');a=p.parse_args();print(search(a.B,a.K,a.a0,exclude41=a.exclude41),flush=True)
