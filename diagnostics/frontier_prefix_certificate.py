"""Exact exclusion of a specified 50-prime prefix in the odd-e balance.
Python standard library only; no bound on a, e or large primes.
"""
from fractions import Fraction as F
from math import isqrt, gcd, prod
import json
N=5_000_000; M=200_000_000; U=96; V=48; Q=10_000
S=set([3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,1951,823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,8191,12703,12799,15607,15991,16381,20023,20479,24979,31249,31981,40903,41149,49957,49999,62497,160183,635149])
def primes_to(n):
    sieve=bytearray(b'\1')*(n+1);sieve[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if sieve[p]:sieve[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]
ps=primes_to(isqrt(M));qs=[p for p in ps if p<=Q]
def factor(n):
    d={}
    for p in ps:
        if p*p>n:break
        while n%p==0:d[p]=d.get(p,0)+1;n//=p
    if n>1:d[n]=d.get(n,0)+1
    return d
def prime(n):
    assert 2<=n<=M
    return all(n%p for p in ps if p*p<=n)
def f(p):return F(p+1,p)
def path(p):
    # If 2p-1 is composite then the next possible odd prime 1 mod 3
    # which has p as a child is at least 8p-1.
    d=next((q for q in qs if (2*p-1)%q==0 and 2*p-1>q),None)
    s=(8 if d else 2)*p-1
    return f(p)*F(s+1,s-1),d
assert len(S)==50 and all(prime(p) for p in S)
assert all(p==3 or p%6==1 for p in S)
owned={3};weight=0
for p in sorted(S):
    ff=factor(p+1);weight+=ff.get(2,0)
    for q,v in ff.items():
        if q in (2,5):continue
        assert v==1 and q in S and q not in owned
        owned.add(q)
front=S-owned;assert len(front)==17
amin=weight+(2-weight)%4
B=prod(f(p) for p in S)
assert B<2
parents=[];factors=[]
for q in sorted(front):
    best=F(M+2,M);bp=None;bd=None;tested=admissible=0
    k=max(1,(N+2+2*q-1)//(2*q));k+=(1-k)%3
    for k in range(k,(M+1)//(2*q)+1,3):
        p=2*q*k-1;tested+=1
        # q is the smallest ordinary child of this parent. Every other
        # ordinary child <= N must be unowned and in the exact prefix.
        if not all(r in (2,5) or (r>q and v==1 and r%3==1 and (r>N or r in front)) for r,v in factor(k).items()):continue
        if not prime(p):continue
        admissible+=1
        u,d=path(p)
        if u>best:best=u;bp=p;bd=d
    factors.append(best)
    parents.append(dict(q=q,tested=tested,admissible=admissible,maximizer=bp,composite_next_divisor=bd,bound=str(best)))
# Any path with no small vertex starts at a smooth-minus-one leaf.
# The rectangular complement is bounded by a geometric series, dropping
# all primality and parity restrictions; overlaps only overestimate.
T=F(0);tail_rows=[]; SCALE=10**40
def upward(x):return F(-(-x.numerator*SCALE//x.denominator),SCALE)
for v in range(V+1):
    for u in range(1,U+1):
        m=2**u*5**v;p=m-1
        if p<=N or (u+v)%2!=1:continue
        if (v>0 and gcd(u,v)>1) or (v==0 and not prime(u)):continue
        if any(p%q==0 for q in qs):continue
        # For all p, even without proving primality, this is an upper
        # bound on the path if p happens to be prime.
        w,d=path(p);T+=upward(w-1)
        tail_rows.append([u,v,d])
rem=F(2*(N+2),N)*(F(5,4*2**U)+F(1,4*5**V))
T+=upward(rem);assert 0<T<1
upper=B*prod(factors)/(1-T)*(1+F(1,2**amin))*(1+F(1,5**41))
assert upper<2
# A simple independent integer comparison at a fixed decimal threshold.
assert upper<F(19999999,10000000)
print(json.dumps(dict(N=N,M=M,rectangle=[U,V],sieve_limit=Q,prefix=sorted(S),frontier=sorted(front),weight=weight,minimum_a=amin,parents=parents,tail_survivors=tail_rows,tail_sum=str(T),rectangle_remainder=str(rem),finite_ratio=str(B),upper=str(upper),upper_approx=float(upper),gap_approx=float(2-upper),tail_approx=float(T)),indent=2))
