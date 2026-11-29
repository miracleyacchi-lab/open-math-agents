"""Exact modular tail + fixed-point exhaustive prefix branch search.
Conditional on P0 in the odd-e 1951 branch; no bound on actual primes/a/e.
All bounds are integer/Fraction, rounded only in the safe direction.
"""
from fractions import Fraction as F
from math import isqrt, gcd, prod
from array import array
P0={3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,1951,823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,8191}
LOG_SCALE=10**24

def log_interval(x):
    """Certified integer bounds on LOG_SCALE*log(x), from the atanh series."""
    assert x>0
    if x<1:
        l,u=log_interval(1/x);return -u,-l
    z=(x-1)/(x+1)
    t=2*sum((z**(2*j+1)/(2*j+1) for j in range(12)),F(0))
    r=2*z**25/(25*(1-z*z))
    lo=t*LOG_SCALE;hi=(t+r)*LOG_SCALE
    return lo.numerator//lo.denominator,-(-hi.numerator//hi.denominator)
import argparse,json
S=10**28

def ceil(x):return -(-x.numerator//x.denominator)
def up(x):return ceil(x*S)
def mul(x,y):return (x*y+S-1)//S

def primes_to(n):
    sieve=bytearray(b'\1')*(n+1);sieve[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if sieve[p]:sieve[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]

def tail_bound(N,U=96,V=48,Q=997):
    assert N>Q and U>0 and V>0
    qs=primes_to(Q)
    rec=F(0);tested=0;surv=[];rejected_gcd=0;rejected_mod=0
    for v in range(V+1):
        for u in range(1,U+1):
            m=2**u*5**v
            if m<=N+1 or (u+v)%2!=1:continue
            tested+=1
            # If v>0, a common exponent divisor makes m-1 composite.
            if v>0 and gcd(u,v)>1:rejected_gcd+=1;continue
            # If v=0, composite u>1 makes the Mersenne number composite.
            if v==0 and u>1 and any(u%r==0 and u!=r for r in primes_to(U)):
                rejected_gcd+=1;continue
            if any((m-1)%q==0 for q in qs):rejected_mod+=1;continue
            rec+=F(1,m);surv.append([u,v])
    # Union bound of the two missing strips, with parity and primality dropped.
    # sum_{u>U,v>=0} 2^-u 5^-v = 5/(4*2^U)
    # sum_{u>=1,v>V} 2^-u 5^-v = 1/(4*5^V)
    rem=F(5,4*2**U)+F(1,4*5**V)
    T=F(2*(N+2),N)*(rec+rem)
    return T,dict(U=U,V=V,Q=Q,tested=tested,rejected_gcd=rejected_gcd,rejected_mod=rejected_mod,surviving=len(surv),survivors=surv,tail_exact=str(T),rectangle_reciprocal=str(rec),remainder_reciprocal=str(rem))

def run(N,depth):
    T,tail=tail_bound(N);assert T<1
    spf=array('I',range(N+2))
    for p in range(2,isqrt(N+1)+1):
        if spf[p]==p:
            for i in range(p*p,N+2,p):
                if spf[i]==i:spf[i]=p
    def fac(n):
        d={}
        while n>1:
            p=spf[n];d[p]=d.get(p,0)+1;n//=p
        return d
    def f(p):return F(p+1,p)
    def claims(core):
        own={3:0}
        for p in core:
            for q,k in fac(p+1).items():
                if q in (2,5):continue
                if q not in core or k!=1 or q in own:return None
                own[q]=p
        return own
    base=prod(f(p) for p in P0);own=claims(P0);assert own is not None
    frontier=P0-own.keys();threshold=base/(2-base);nodes={};ch={};maps={}
    for p in range(7,N+1,6):
        if spf[p]!=p or p in P0 or p<=threshold:continue
        ff=fac(p+1);cs=sorted(set(ff)-{2,5})
        if any(ff[q]!=1 or q in own or (q not in frontier and q not in nodes) for q in cs):continue
        ex={p}
        for q in cs:
            if q in nodes:ex.update(nodes[q])
        m=claims(P0|ex)
        if m is None or base*prod(f(q) for q in ex)>=2:continue
        nodes[p]=ex;ch[p]=cs;maps[p]={q:r for q,r in m.items() if q not in own}
    P=sorted(nodes);n=len(P);ix={p:i for i,p in enumerate(P)};full=(1<<n)-1
    Q=sorted(P+list(frontier));qx={p:i for i,p in enumerate(Q)}
    def mask(ps):return sum(1<<ix[p] for p in ps)
    def bits(m):
        while m:
            b=m&-m;yield b.bit_length()-1;m^=b
    D=[mask(nodes[p]) for p in P];R=[0]*n;C=[0]*n
    claims_masks=[sum(1<<qx[q] for q in ch[p]) for p in P]
    qbits=[1<<qx[p] for p in P];frontmask=sum(1<<qx[q] for q in frontier)
    for i in range(n):
        for j in bits(D[i]):R[j]|=1<<i
        for j in range(i):
            x,y=maps[P[i]],maps[P[j]]
            if any(x[q]!=y[q] for q in x.keys()&y.keys()):C[i]|=1<<j;C[j]|=1<<i
    child=[[] for q in Q];leaves=[]
    for i,p in enumerate(P):
        if ch[p]:child[qx[ch[p][0]]].append(i)
        else:leaves.append(i)
    # Unknown parent p=2qk-1, k=1 mod3, prime, q occurs only once,
    # and cannot supply any of the already-owned small primes.
    ps=primes_to(97)
    def low_parent(q):
        k=max(1,(N+2+2*q-1)//(2*q));k+=(1-k)%3
        while True:
            p=2*q*k-1
            if all(p%r for r in ps) and k%q and all((p+1)%r for r in own):return p
            k+=3
    # q never belongs to own when considered as a potential endpoint.
    L=[low_parent(q) for q in Q];t=[up(F(p+1,p-1)) for p in L]
    fu=[up(f(p)) for p in P];ll,lu=zip(*(log_interval(f(p)) for p in P));cut=log_interval(2/base)[1]
    va=[fac(p+1).get(2,0) for p in P];ve=[fac(p+1).get(5,0) for p in P]
    a0=sum(fac(p+1).get(2,0) for p in P0);e0=sum(fac(p+1).get(5,0) for p in P0)
    B=up(base);tailfactor=up(1/(1-T));stats=dict(visited=0,split=0,upper_closed=0,lower_closed=0,unresolved=0)
    residual=[];maxupper=0;init=None;min_a=None;min_e=None;min_count=None;max_closed=0
    def visit(sel,alive,loglo,b,am,em,front,d):
        nonlocal maxupper,init,min_a,min_e,min_count,max_closed
        stats['visited']+=1
        if loglo>=cut:stats['lower_closed']+=1;return
        # Safe lower test for every optional closure before maximizing paths.
        bad=0
        for i in bits(alive):
            if loglo+sum(ll[j] for j in bits(D[i]&~sel))>=cut:bad|=R[i]
        alive &= ~bad
        aq=am+(2-am)%4;eq=max(41,em+1);eq+=int(eq%2==0)
        # Path DP; unknown continuation bound always available as relaxation.
        dp=t.copy()
        for k in range(len(Q)-1,-1,-1):
            for i in child[k]:
                if alive>>i&1:dp[k]=max(dp[k],mul(fu[i],dp[qx[P[i]]]))
        ub=b
        for k in bits(front):ub=mul(ub,dp[k])
        for i in leaves:
            if alive>>i&1:ub=mul(ub,mul(fu[i],dp[qx[P[i]]]))
        ub=mul(ub,tailfactor);ub=mul(ub,up(1+F(1,2**aq)));ub=mul(ub,up(1+F(1,5**eq)))
        if init is None:init=ub
        if ub<2*S:stats['upper_closed']+=1;max_closed=max(max_closed,ub);return
        if d>=depth or not alive:
            stats['unresolved']+=1;maxupper=max(maxupper,ub)
            count=len(P0)+sel.bit_count();min_a=aq if min_a is None else min(min_a,aq);min_e=eq if min_e is None else min(min_e,eq);min_count=count if min_count is None else min(min_count,count)
            residual.append([hex(sel),hex(alive),ub,aq,eq,count]);return
        i=(alive&-alive).bit_length()-1;extra=D[i]&~sel
        assert D[i]&~(sel|alive)==0 and not C[i]&sel
        nb=b;nf=front;claim=0;na=am;ne=em;nl=loglo
        for j in bits(extra):
            nb=mul(nb,fu[j]);nf|=qbits[j];claim|=claims_masks[j];na+=va[j];ne+=ve[j];nl+=ll[j]
        nf&=~claim
        stats['split']+=1
        visit(sel|extra,alive&~(extra|C[i]),nl,nb,na,ne,nf,d+1)
        visit(sel,alive&~R[i],loglo,b,am,em,front,d+1)
    visit(0,full,0,B,a0,e0,frontmask,0)
    assert stats['visited']==2*stats['split']+1 and stats['split']+1==stats['unresolved']+stats['upper_closed']+stats['lower_closed']
    # Independent exact audit of each residual's core/weights/frontier availability.
    for s,a,u,am,em,k in residual:
        sel=int(s,16);alive=int(a,16);core=P0|{P[i] for i in bits(sel)};assert claims(core) is not None
        assert all(D[i]&~(sel|alive)==0 and not C[i]&sel for i in bits(alive))
        x=sum(fac(p+1).get(2,0) for p in core);y=max(41,1+sum(fac(p+1).get(5,0) for p in core))
        assert am==x+(2-x)%4 and em==y+int(y%2==0) and k==len(core)
    def dec(v):return f'{v//S}.{v%S:028d}'
    return dict(N=N,depth=depth,scale=S,tail=tail,candidates=P,unknown_parent_minima={str(q):l for q,l in zip(Q,L)},initial_upper=dec(init),max_closed_upper=dec(max_closed),max_residual_upper=dec(maxupper),**stats,minimum_a=min_a,minimum_e=min_e,minimum_count=min_count,conditional_excluded=not residual,residuals=residual)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--limit',type=int,default=5000000);p.add_argument('--depth',type=int,default=20);a=p.parse_args();print(json.dumps(run(a.limit,a.depth),indent=2))
