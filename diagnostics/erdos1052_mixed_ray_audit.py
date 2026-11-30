#!/usr/bin/env python3
"""Exact certificates for mixed-base ray rationality and K-exclusions.
No third-party dependencies. See accompanying research note.
"""
from math import gcd, isqrt, prod
from fractions import Fraction as Q
from collections import deque
from erdos1052_unbounded_five_prefix import search

def factor(n):
    f={};q=2
    while q*q<=n:
        while n%q==0:f[q]=f.get(q,0)+1;n//=q
        q+=1
    if n>1:f[n]=f.get(n,0)+1
    return f

def small_a():
    # q divides 5^e+1 for the corresponding full exponent class.
    for k,q in [(1,3),(2,13),(4,313)]:
        assert factor(q)=={q:1} and pow(5,k,q)==q-1
    counts={}
    for a in range(1,14):
        for src in (3,13,313):
            sf=factor(2**a+1)
            if any(v>1 for q,v in sf.items() if q!=5) or src in sf:
                reason='source collision'
            else:
                S={q for q in sf if q!=5}|{src};todo=list(S);reason=None
                while todo and reason is None:
                    p=todo.pop()
                    for q,v in factor(p+1).items():
                        if q in (2,5):continue
                        if v>1 or q in S:reason='successor collision';break
                        S.add(q);todo.append(q)
                if reason is None:
                    W=sum(factor(p+1).get(2,0) for p in S)
                    if W>a:reason='2-budget exceeded'
                    elif W==a:
                        e=sf.get(5,0)+sum(factor(p+1).get(5,0) for p in S)
                        if e<41:reason='exact 5-budget below 41'
            assert reason is not None,(a,src)
            counts[reason]=counts.get(reason,0)+1
    print('SMALL_A_ALL_39_CASES_ACCEPTED',counts,flush=True)

def adj(D):
    assert D>=1 and gcd(D,10)==1
    Z={z for z in range(1,D+1,2) if gcd(z,D)==1 and z%3!=D%3 and z%5!=0}
    G={z:[] for z in Z}
    h=1;m=2
    while m<=2*D:
        v=m;t=0
        while v<=2*D:
            if (h+t)%2==1:
                for z in range(D//v+1,2*D//v+1):
                    w=v*z-D
                    if z in Z and w in Z:G[z].append(w)
            v*=5;t+=1
        m*=2;h+=1
    assert all(len(v)==len(set(v)) for v in G.values())
    return G

def scc(G):
    # Iterative Kosaraju, using exact directed edges.
    R={v:[] for v in G}
    for v,vs in G.items():
        for w in vs:R[w].append(v)
    seen=set();order=[]
    for v in G:
        if v in seen:continue
        seen.add(v);stack=[(v,iter(G[v]))]
        while stack:
            u,it=stack[-1]
            try:w=next(it)
            except StopIteration:
                stack.pop();order.append(u);continue
            if w not in seen:seen.add(w);stack.append((w,iter(G[w])))
    seen=set();comps=[]
    for v in reversed(order):
        if v in seen:continue
        seen.add(v);C={v};stack=[v]
        while stack:
            for w in R[stack.pop()]:
                if w not in seen:seen.add(w);C.add(w);stack.append(w)
        comps.append(C)
    assert sum(map(len,comps))==len(G)
    return comps

def mixed_denominators():
    # D=1 is also covered: if the normalized limit were an integer,
    # the remainder is 1 and all multipliers must be 2.
    N=2000;total=cycles=vertices=edges=0
    for D in range(1,N+1,2):
        if gcd(D,10)!=1:continue
        G=adj(D);cs=scc(G);total+=1;vertices+=len(G);edges+=sum(map(len,G.values()))
        for C in cs:
            inside=[sum(w in C for w in G[v]) for v in C]
            assert max(inside,default=0)<=1,(D,C)
            if len(C)>1 or inside==[1]:cycles+=1
    assert total==800
    print('MIXED_RAY_DENOMINATOR_CERTIFICATE_ACCEPTED',N,total,vertices,edges,cycles,flush=True)

def bounds():
    cases=[(3,256,7,()),(4,8192,9,()),(7,4096,14,(3,)),(5,65536,14,(13,)),(7,16384,14,(313,))]
    for K,B,a,src in cases:
        r=search(B,K,a,source=src);assert r['witness'] is None,r
        print('PREFIX_EXCLUSION_ACCEPTED',r,flush=True)

if __name__=='__main__':
    small_a();mixed_denominators();bounds()
    print('ERDOS1052_MIXED_RAY_AND_UNBOUNDED_FIVE_CERTIFICATES_ACCEPTED',flush=True)
