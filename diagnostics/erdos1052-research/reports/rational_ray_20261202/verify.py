#!/usr/bin/env python3
"""Independent enumeration: exhaustive low subset test, integer cross
products, BFS, a separate sieve/trial primality implementation."""
import json,sys
from collections import deque
from math import prod,isqrt,gcd
from fractions import Fraction
from functools import lru_cache

def primes(n):
    sieve=bytearray(b'\1')*(n+1);sieve[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if sieve[p]:sieve[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [i for i,b in enumerate(sieve) if b]

rows=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'result.json'))
P=primes(isqrt(max(r['max_bound'] for r in rows))+1)
@lru_cache(None)
def isprime(n):
    if n<2:return False
    for p in P:
        if p*p>n:return True
        if n%p==0:return n==p
    assert P[-1]**2>=n,('sieve insufficient',n)
    return True

def reduce(n,d):
    g=gcd(n,d);return n//g,d//g

@lru_cache(None)
def fact(n):
    f={}
    for p in P:
        if p*p>n:break
        while n%p==0:f[p]=f.get(p,0)+1;n//=p
    if n>1:f[n]=f.get(n,0)+1
    return f

def initial(H,W):
    ps=[p for p in P if 2<p<=H and p!=5];out=[]
    for mask in range(1<<len(ps)):
        S={p for i,p in enumerate(ps) if mask>>i&1};used=set();t=0;ok=True
        for p in sorted(S):
            f=fact(p+1).copy();t+=f.pop(5,0);f.pop(2,None)
            if any(v!=1 or q not in S or q in used for q,v in f.items()):ok=False;break
            used.update(f)
        if ok and t<=W:
            n,d=reduce(prod(p+1 for p in S),prod(S));out.append((tuple(sorted(S-used)),0,W-t,n,d,0))
    return out

def rowcheck(row):
    H,W=row['H'],row['W'];A=5**W;B=1
    while B*2<A:B*=2
    assert Fraction(A,B)==Fraction(row['T'])
    Q=deque(initial(H,W));count=len(Q);nodes=edges=capmax=depth=0;gn=1;gd=0
    while Q:
        R,last,budget,n,d,k=Q.popleft();nodes+=1;depth=max(depth,k)
        diff=A*d-B*n;assert diff!=0
        gnum,gden=abs(diff),2*B*d
        if gn*gden>gnum*gd:gn,gd=gnum,gden
        if diff<0:continue
        cap=1+(4*B*n)//diff;capmax=max(capmax,cap)
        assert cap<=row['max_bound']
        # independently enumerate h, t, and candidate root subsets by divisibility
        for h in range(1,(cap+1).bit_length()):
            for t in range(budget+1):
                z=2**h*5**t
                if z>cap+1:break
                for mask in range(1<<len(R)):
                    C={p for i,p in enumerate(R) if mask>>i&1}
                    if last and last not in C:continue
                    p=z*prod(C)-1
                    if p<=max(H,last) or p>cap or p==5 or not isprime(p):continue
                    newR=tuple(sorted((set(R)-C)|{p}));nn,dd=reduce(n*(p+1),d*p)
                    Q.append((newR,p,budget-t,nn,dd,k+1));edges+=1
    gap=Fraction(gn,gd);m=1
    while 4*gap.denominator>=gap.numerator*2**m:m+=1
    assert (count,nodes,edges,capmax,depth,gap,m)==(row['prefixes'],row['nodes'],row['edges'],row['max_bound'],row['max_depth'],Fraction(row['gap']),row['m_excluded_from']),row

for r in rows:
    assert r['status']=='CLOSED';rowcheck(r)
print(json.dumps(dict(status='INDEPENDENT_RATIONAL_RAY_CERTIFICATES_ACCEPTED',rows=len(rows),nodes=sum(r['nodes'] for r in rows),edges=sum(r['edges'] for r in rows),max_cap=max(r['max_bound'] for r in rows),max_m=max(r['m_excluded_from'] for r in rows),max_depth=max(r['max_depth'] for r in rows)),indent=2,sort_keys=True))
