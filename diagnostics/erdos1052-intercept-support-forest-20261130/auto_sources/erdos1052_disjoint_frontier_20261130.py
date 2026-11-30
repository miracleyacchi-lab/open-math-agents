"""Exact conditional 68-prefix frontier certificate. Standard library only."""
from fractions import Fraction as F
from math import prod,gcd,isqrt
import json
S=set([3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,823,997,1249,1279,1459,1951,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,8191,12703,12799,15607,15991,16381,20023,20479,31249,31981,49999,51199,62497,65839,79999,81919,102259,102397,131071,160183,199999,204793,327619,409579,524287,635149,639949,655351,1249939,1249999,1310719,2499949,3276799,3291949,4095199,4194271])
M=100_000_000_000; R=4_000_000_000; U=96; V=48; scale=10**40

def primes_to(n):
    s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [i for i in range(2,n+1) if s[i]]
ps=primes_to(isqrt(M));qs=[p for p in ps if p<=10000]
def prime(n):
    assert n<=M
    for p in ps:
        if p*p>n:break
        if n%p==0:return False
    return n>=2

def factor(n):
    assert 0<n<=M
    out={}
    for p in ps:
        if p*p>n:break
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
    if n>1:out[n]=out.get(n,0)+1
    return out

def owners(S):
    owned={3};a=0;e=1
    for p in sorted(S):
        assert prime(p) and (p==3 or p%6==1)
        ff=factor(p+1);a+=ff.get(2,0);e+=ff.get(5,0)
        for q,v in ff.items():
            if q in (2,5):continue
            assert v==1 and q in S and q not in owned
            owned.add(q)
    return S-owned,a,e
front,A,E=owners(S);front=sorted(front);B=prod(F(p+1,p) for p in S);assert B<2
L=int(B/(2-B));assert L==227903678 and len(front)==26 and len(S)==68
assert 2*min(front)*L>M

def path(p):
    d=next((q for q in qs if (2*p-1)%q==0 and 2*p-1>q),None)
    s=(8 if d else 2)*p-1
    return F(p+1,p)*F(s+1,s-1)

smooth=[]
for u in range(1,M.bit_length()+1):
    v=0
    while (m:=2**u*5**v)<=M+1:
        if (u+v)%2:smooth.append((m,u,v))
        v+=1
smooth.sort();rows=[];tested=0

def visit(i,d,Q):
    global tested
    for m,u,v in smooth:
        p=m*d-1
        if p>M:break
        if p<=L:continue
        tested+=1
        if prime(p):rows.append((p,u,v,Q,path(p)))
    for k in range(i,len(front)):
        q=front[k]
        if 2*d*q>M+1:break
        visit(k+1,d*q,Q+(q,))
visit(0,1,());assert len({r[0] for r in rows})==len(rows)

def up(x):return F(-(-x.numerator*scale//x.denominator),scale)
tail=[]
for v in range(V+1):
    for u in range(1,U+1):
        p=2**u*5**v-1
        if p<=L or (u+v)%2==0 or (v>0 and gcd(u,v)>1) or (v==0 and not prime(u)):continue
        if any(p%q==0 for q in qs):continue
        tail.append((p,up(path(p)-1)))
rem=up(3*(F(5,4*2**U)+F(1,4*5**V)))

def packing(FS,candidates,N):
    FS=set(FS);t={q:F(M+2,M) if N<M else F(N+2,N) for q in FS};multi={}
    for p,u,v,Q,w in candidates:
        if p<=N or not Q or not set(Q)<=FS:continue
        if len(Q)==1:t[Q[0]]=max(t[Q[0]],w)
        else:multi[Q]=max(multi.get(Q,F(1)),w)
    boosts=[(set(C),w/prod(t[q] for q in C)) for C,w in sorted(multi.items()) if w>prod(t[q] for q in C)]
    def best(i,used):
        if i==len(boosts):return F(1),[]
        C,w=boosts[i];z,idx=best(i+1,used)
        if not C&used:
            v,j=best(i+1,used|C)
            if w*v>z:return w*v,[i]+j
        return z,idx
    z,idx=best(0,set())
    z2=F(1)
    for mask in range(1<<len(boosts)):
        used=set();w=F(1)
        for i,(C,b) in enumerate(boosts):
            if not (mask>>i)&1:continue
            if used&C:break
            used|=C;w*=b
        else:z2=max(z2,w)
    assert z==z2
    return prod(t.values())*z,dict(boosts=[(sorted(C),str(w)) for C,w in boosts],selected=idx,base={q:str(w) for q,w in sorted(t.items())})

def bound(B,FS,candidates,N,a,e):
    a+=(2-a)%4;e=max(e,41);e+=(1-e)%2
    W,cert=packing(FS,candidates,N)
    T=sum((w for p,w in tail if p>N),rem);assert 0<=T<1
    return B*W/(1-T)*(1+F(1,2**a))*(1+F(1,5**e)),cert

upper,certificate=bound(B,front,rows,R,A,E)
assert upper<2
branches=[]
for r,u,v,Q,_ in sorted(rows):
    if r>R:break
    B1=B*F(r+1,r);assert B1<2
    N=max(r,int(B1/(2-B1)));FS=set(front)-set(Q)|{r}
    assert 2*r*min(front)>M
    extra=[]
    for m,uu,vv in smooth:
        p=m*r-1
        if p>M:break
        if p>N and prime(p):extra.append((p,uu,vv,(r,),path(p)))
    U1,_=bound(B1,FS,rows+extra,N,A+u,E+v)
    branches.append(dict(p=r,children=Q,u=u,v=v,cutoff=N,upper=str(U1),gap=float(2-U1),excluded=U1<2))
assert len(branches)==77
result=dict(prefix=sorted(S),frontier=front,a_weight=A,e_weight=E,lower_cutoff=L,M=M,R=R,tested=tested,prime_rows=len(rows),upper=str(upper),gap=float(2-upper),packing=certificate,branches=branches,excluded=[b['p'] for b in branches if b['excluded']],remaining=[b['p'] for b in branches if not b['excluded']])
print(json.dumps(result,indent=2))
