"""Exact regressions, not a proof of Matveev or H2. Python 3.10+ stdlib."""
from fractions import Fraction
from math import prod, isqrt
from random import Random
import json

def factor(n):
    out={}
    d=2
    while d*d<=n:
        while n%d==0:
            out[d]=out.get(d,0)+1
            n//=d
        d=3 if d==2 else d+2
    if n>1:out[n]=out.get(n,0)+1
    return out

def strip(n,p):
    t=0
    while n%p==0:n//=p;t+=1
    return n,t

def labels(ps):
    out=[]
    for p in ps:
        c,t=strip(p+1,5)
        assert c>=2 and p==c*5**t-1
        out.append((t,c,p))
    return sorted(out)

def binary_checks(ps,w):
    v=labels(ps);r=len(v);q=5**w*prod(ps)
    assert r and q>=3
    for j in range(r):
        k=prod(p for t,c,p in v[:j])*prod(c for t,c,p in v[j:])
        T=w+sum(t for t,c,p in v[j:])
        A=k*5**T
        P=prod((Fraction(p,p+1) for t,c,p in v[j:]),start=Fraction(1))
        assert A*P==q
        lam=Fraction(A,q-1)-1
        assert 0<lam<=Fraction(2**r*(r+1),5**v[j][0])
        assert P>=Fraction(3,4)**r
        assert 5**v[j][0]<=q-1
    return r

def five_checks(e,ps):
    v=labels(ps);r=len(v);k=2
    assert 2*prod(ps)==5**e+1 and r
    for j,(t,c,p) in enumerate(v):
        assert t<=e
        z=(-1)**(r-j)*k-1
        assert z!=0 and z%5**t==0
        assert 5**t<=k+1<=2*k
        new=k*p
        assert new<2*c*k*k
        k=new
    assert k==5**e+1
    # Unroll the exact integer recurrence rather than approximate logs.
    cap=2**(2**r)*prod((2*c)**(2**(r-i-1)) for i,(t,c,p) in enumerate(v))
    assert k<=cap
    return r

def envelope(B,fixed):
    # All primes <=B with exact trial-division descendant closure,
    # no bad p=2 mod3, fixed components forbidden as descendants.
    from functools import lru_cache
    fixed=set(fixed)
    def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
    leaves=[];cl={};masks={};values={}
    for p in range(3,B+1,2):
        if not prime(p) or (p!=3 and p%3!=1) or p in fixed:continue
        ch={q:e for q,e in factor(p+1).items() if q not in (2,5)}
        if any(q not in cl or e!=1 for q,e in ch.items()):continue
        d={p};m=0;v=Fraction(p+1,p)
        for q in ch:
            if m&masks[q]:break
            m|=masks[q];d|=cl[q];v*=values[q]
        else:
            if not ch:m=1<<len(leaves);leaves.append(p)
            cl[p]=d;masks[p]=m;values[p]=v
    options={};roots={};tail=Fraction(B+2,B)
    for p,m in masks.items():
        v=values[p]*(1 if p==3 else tail)
        if v>options.get(m,0):options[m]=v;roots[m]=p
    bybit=[[m for m in options if m>>i&1] for i in range(len(leaves))]
    @lru_cache(None)
    def dp(m):
        if not m:return Fraction(1),()
        i=(m&-m).bit_length()-1;best=(Fraction(1),())
        for s in bybit[i]:
            if s&m!=s:continue
            f,ps=dp(m^s);z=options[s]*f
            if z>best[0]:best=z,ps+(roots[s],)
        return best
    result,ps=dp((1<<len(leaves))-1)
    fixed_value=prod((Fraction(p+1,p) for p in fixed),start=Fraction(1))
    witness=set(fixed)
    for p in ps:witness|=cl[p]
    wv=prod((Fraction(p+1,p) for p in witness),start=Fraction(1))
    # Exact infinite smooth leaf tail with parity h+t odd.
    tail_sum=Fraction(0);t=0
    while 2*5**t<=B+1:
        h=1 if t%2==0 else 2
        while 2**h*5**t<=B+1:h+=2
        tail_sum+=Fraction(8,3*2**h*5**t);t+=1
    # Remaining t's of each parity form ratio-1/25 series.
    for k in (t,t+1):
        h=1 if k%2==0 else 2
        tail_sum+=Fraction(8,3*2**h*5**k)*Fraction(25,24)
    assert 0<tail_sum<1
    U=fixed_value*result/(1-tail_sum)
    # independent witness closure and supply check
    supplied=[]
    for p in witness:
        assert prime(p)
        for q,e in factor(p+1).items():
            if q in (2,5):continue
            assert q in witness and e==1
            supplied.append(q)
    assert len(supplied)==len(set(supplied))
    assert all(p not in supplied for p in (3,*[max(fixed)]))
    return {'B':B,'fixed':sorted(fixed),'leaves':len(leaves),'vertices':len(cl),'options':len(options),'dp_states':dp.cache_info().currsize,'U':str(U),'witness_F':str(wv),'witness':sorted(witness)}

def main():
    binary_sources=0;binary_steps=0;five_sources=0;five_steps=0;synthetic_steps=0
    for a in range(1,41):
        f=factor(2**a+1);assert prod(p**k for p,k in f.items())==2**a+1
        w=f.pop(5,0);ps=list(f)
        for p in ps:
            assert pow(2,a,p)==p-1
            _,h=strip(p+1,2)
            assert h<=2 and (a%2==1 or h==1)
        if not ps or w>2 or any(k!=1 for k in f.values()):continue
        binary_steps+=binary_checks(ps,w);binary_sources+=1
    for e in range(1,19):
        f=factor(5**e+1);assert prod(p**k for p,k in f.items())==5**e+1
        assert f.pop(2)==1
        ps=[p for p,k in f.items() for _ in range(k)]
        if e%2==0:assert all(p%4==1 for p in ps)
        five_steps+=five_checks(e,ps);five_sources+=1
    rng=Random(1052)
    for i in range(1000):
        r=rng.randint(1,8);ps=[]
        for _ in range(r):
            c=2*rng.randint(1,200);t=rng.randint(0,16)
            p=c*5**t-1
            ps.append(max(p,3))
        synthetic_steps+=binary_checks(ps,rng.randint(0,2))
    # Direct checks of the high-dyadic root-leaf obstruction.
    leaf_rows=[]
    for t in range(1,19):
        p=2*5**t-1
        if factor(p)!={p:1}:continue
        odd,s=strip(p-1,2)
        assert s==3+strip(t,2)[1]
        assert pow(5,(p-1)//2,p)==1
        z=pow(2,odd,p);v=0
        while z!=1:
            z=z*z%p;v+=1
            assert v<=s
        assert v<=2
        leaf_rows.append({'t':t,'p':p,'v2ord2':v})
    # e=2 mod4, a>=14: independent full-range envelope for no-exception.
    p2=envelope(10000,{13,7});u2=Fraction(p2['U'])
    # all a odd have 3 as true root, while e=2 mod4 fixes 13.
    R0=Fraction(2**15,2**14+1)*Fraction(5**41,5**41+1)
    R8=Fraction(2**9,2**8+1)*Fraction(5**41,5**41+1)
    assert u2<R8<R0
    # v2(a)>=20 and 4|a: beta is a binary root >=2^21+1.
    assert u2*Fraction(2**21+2,2**21+1)<R8
    p4=envelope(10000,{313,157,79});assert Fraction(p4['witness_F'])>2
    print(json.dumps({'status':'EXACT_SOURCE_HEIGHT_AND_ENVELOPE_REGRESSIONS_ACCEPTED','root_leaf_prime_tests':leaf_rows,'root_leaf_t_range':[1,18],'binary_source_tests':binary_sources,'binary_steps':binary_steps,'five_source_tests':five_sources,'five_steps':five_steps,'synthetic_tests':1000,'synthetic_steps':synthetic_steps,'b2_envelope':p2,'b4_relaxed_witness':p4,'limitations':'Synthetic and source-only cases are not H2 solutions. Matveev is an external paper theorem, not tested by this code. b2 exclusion reuses known type of Graham envelope; b4 witness disproves only a uniform product cap in the relaxed class.'},indent=2,sort_keys=True))
if __name__=='__main__':main()
