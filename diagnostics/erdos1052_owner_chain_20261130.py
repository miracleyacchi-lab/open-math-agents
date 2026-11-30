"""Conditional global upper bounds for all 77 branches of the previous 68-prefix.
Only integer arithmetic and Fraction are used for proof decisions.
Run with the preceding disjoint-frontier result.json as first argument.
"""
from fractions import Fraction as F
from math import prod, isqrt, gcd
from functools import lru_cache
import json, sys
from pathlib import Path
J=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('prior_result.json')).read_text())
S=set(J['prefix']); front=set(J['frontier']); L=J['lower_cutoff']
M=500_000_000_000; SCALE=10**40; U=96; V=48

def primes_to(n):
    s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [i for i in range(2,n+1) if s[i]]
ps=primes_to(isqrt(M)); small=[p for p in ps if p<=10000]
@lru_cache(None)
def prime(n):
    assert n<=M
    return n>=2 and all(n%q for q in ps if q*q<=n)

def factors(n):
    out={}
    for p in ps:
        if p*p>n:break
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
    if n>1:out[n]=out.get(n,0)+1
    return out
owned={3}; A=0; E=1
for p in sorted(S):
    assert prime(p) and (p==3 or p%6==1)
    ff=factors(p+1); A+=ff.get(2,0);E+=ff.get(5,0)
    for q,v in ff.items():
        if q in (2,5):continue
        assert q in S and q not in owned and v==1
        owned.add(q)
assert S-owned==front and A==J['a_weight'] and E==J['e_weight']
B=prod(F(p+1,p) for p in S);assert L==int(B/(2-B))
assert 2*min(front)*(L+1)>M+1

smooth=[]
for u in range(1,M.bit_length()+1):
    v=0
    while (m:=2**u*5**v)<=M+1:
        if (u+v)%2:smooth.append((m,u,v))
        v+=1
smooth.sort()
rows=[]
def visit(i,d,Q):
    for m,u,v in smooth:
        p=m*d-1
        if p>M:break
        if p>L and prime(p):rows.append((p,u,v,Q))
    for k in range(i,len(FR)):
        q=FR[k]
        if 2*d*q>M+1:break
        visit(k+1,d*q,Q+(q,))
FR=sorted(front);visit(0,1,());rows.sort()
assert sum(p<=J['M'] for p,*_ in rows)==J['prime_rows']
assert [r[0] for r in rows if r[0]<=J['R']]==[b['p'] for b in J['branches']]

# Every other ordinary child of a successor of an outside vertex is at
# least min(front). A smaller child in S is already owned.
C=2*min(front)
mults=[m for m,u,v in smooth if m<C]
@lru_cache(None)
def lower_multiplier(p):
    for c in mults:
        n=c*p-1
        if all(n%q or n==q for q in small):return c
    return C
@lru_cache(None)
def one_step(p):
    c=lower_multiplier(p)
    return F(p+1,p)*F(c*p,c*p-2)
@lru_cache(None)
def path(p):
    z=F(C*p,C*p-2)
    for c in mults:
        if F(c*p,c*p-2)<=z:break
        s=c*p-1
        if all(s%q or s==q for q in small):z=max(z,one_step(s))
    return F(p+1,p)*z

def up(x):return F(-(-x.numerator*SCALE//x.denominator),SCALE)
tail=[]
for v in range(V+1):
    for u in range(1,U+1):
        p=2**u*5**v-1
        if p<=L or (u+v)%2==0 or (v>0 and gcd(u,v)>1) or (v==0 and not prime(u)):continue
        if any(p%q==0 for q in small):continue
        tail.append((p,up(path(p)-1)))
rem=up(3*(F(5,4*2**U)+F(1,4*5**V)))

def packing(FS,candidates,N):
    FS=set(FS);t={q:F(M+2,M) if N<M else F(N+2,N) for q in FS};multi={}
    for p,u,v,Q in candidates:
        if p<=N or not Q or not set(Q)<=FS:continue
        w=path(p)
        if len(Q)==1:t[Q[0]]=max(t[Q[0]],w)
        else:multi[Q]=max(multi.get(Q,F(1)),w)
    boosts=[(frozenset(C),w/prod(t[q] for q in C)) for C,w in sorted(multi.items()) if w>prod(t[q] for q in C)]
    @lru_cache(None)
    def best(i,used):
        if i==len(boosts):return F(1)
        C,w=boosts[i];z=best(i+1,used)
        if not C&used:z=max(z,w*best(i+1,used|C))
        return z
    return prod(t.values())*best(0,frozenset())

def bound(B,FS,candidates,N,a,e):
    a+=(2-a)%4;e=max(e,41);e+=(1-e)%2
    W=packing(FS,candidates,N)
    T=sum((w for p,w in tail if p>N),rem);assert 0<=T<1
    return B*W/(1-T)*(1+F(1,2**a))*(1+F(1,5**e))
upper=bound(B,front,rows,J['R'],A,E)
lo,hi=L,J['R']
assert bound(B,front,rows,hi,A,E)<2
while hi-lo>1:
    mid=(hi+lo)//2
    if bound(B,front,rows,mid,A,E)<2:hi=mid
    else:lo=mid
cutoff_upper=bound(B,front,rows,hi,A,E)
assert cutoff_upper<2
branches=[]
for r,u,v,Q in rows:
    if r>J['R']:break
    B1=B*F(r+1,r);assert B1<2
    N=max(r,int(B1/(2-B1)));FS=front-set(Q)|{r}
    assert 2*r*min(front)>M+1
    extra=[]
    for m,uu,vv in smooth:
        p=m*r-1
        if p>M:break
        if p>N and prime(p):extra.append((p,uu,vv,(r,)))
    U1=bound(B1,FS,rows+extra,N,A+u,E+v)
    branches.append(dict(p=r,cutoff=N,upper=str(U1),gap=float(2-U1),excluded=(U1<2 or r>hi),branch_upper_excluded=U1<2,global_cutoff_excluded=r>hi,multiplier=lower_multiplier(r)))
assert len(branches)==77
print(json.dumps(dict(method='smooth multiplier chain bound',multiplier_threshold=C,window=M,rows=len(rows),small_primes=len(small),new_cutoff=hi,cutoff_upper=str(cutoff_upper),cutoff_gap=float(2-cutoff_upper),upper=str(upper),gap=float(2-upper),branches=branches,excluded=[b['p'] for b in branches if b['excluded']],remaining=[b['p'] for b in branches if not b['excluded']]),indent=2))
