"""Exact elementary prime-base valuation merging.
Coefficients of ordinary terms must be multiples of anchor C, gcd(C,b)=1.
Candidate exponents are a superset; check the original equation afterwards.
"""
from functools import lru_cache
from math import prod,gcd

def normalize(n,b):
    assert n!=0
    v=0
    while n%b==0:n//=b;v+=1
    return n,v

def unit_bound(cs,b):
    return prod(1+abs(normalize(c,b)[0]) for c in cs if c)

def candidates(cs,b,C):
    assert C>1 and gcd(b,C)==1 and all(c%C==0 for c in cs)
    # (normalized coefficient, shift of source anchor, shift of constant anchor)
    init=tuple(sorted([(normalize(c,b)[0],-1,-1) for c in cs if c]+[(-1,0,-1),(-1,-1,0)]))
    @lru_cache(None)
    def go(state):
        out=set()
        for i,(u,s,t) in enumerate(state):
          for j in range(i+1,len(state)):
            v,r,w=state[j]
            assert s<0 or r<0;assert t<0 or w<0
            S=max(s,r);T=max(t,w)
            if S>=0 and T>=0:
                if T>=S:out.add(T-S)
                continue
            others=[p for k,p in enumerate(state) if k not in (i,j)]
            z=u+v
            if z==0:
                if S>=0 or T>=0:continue
            else:
                z,k=normalize(z,b)
                others.append((z,S+k if S>=0 else -1,T+k if T>=0 else -1))
            out.update(go(tuple(sorted(others))))
        return frozenset(out)
    out=go(init)
    return sorted(out),go.cache_info().currsize

def expand(parents,coeff):
    """Uncollected multiaffine polynomial list (coefficient, support bitmask).
    Each parent is -1 (root) or a larger index. All fixed multipliers >=2."""
    n=len(parents);assert len(coeff)==n
    def multiply(x,y):
        out=[]
        for a,s in x:
            for b,t in y:
                assert s&t==0
                out.append((a*b,s|t))
        return out
    pol=[]
    for j in range(n):
        p=[(coeff[j],1<<j)]
        for i in range(j):
            if parents[i]==j:p=multiply(p,pol[i])
        p.append((-1,0));pol.append(p)
    out=[(1,0)]
    for i in range(n):
        if parents[i]<0:out=multiply(out,pol[i])
    return out

def eval_poly(poly,z):
    return sum(c*prod(x for j,x in enumerate(z) if mask>>j&1) for c,mask in poly)
