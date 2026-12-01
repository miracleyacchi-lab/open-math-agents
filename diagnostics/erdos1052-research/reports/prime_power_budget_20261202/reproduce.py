#!/usr/bin/env python3
"""Independent finite checks using a sieve, distinct subset enumeration, and
integer cross-products. These checks are not a formal proof of H2."""
import json,sys,random
from math import prod,isqrt,gcd
from fractions import Fraction as F
from collections import Counter

LIMIT=200000
spf=list(range(LIMIT+2))
for p in range(2,isqrt(LIMIT+1)+1):
    if spf[p]==p:
        for j in range(p*p,LIMIT+2,p):
            if spf[j]==j:spf[j]=p

def factors(n):
    assert 1<=n<=LIMIT+1
    z=Counter()
    while n>1:
        p=spf[n];z[p]+=1;n//=p
    return z

def puretree(p):
    todo=[p]; ns={}
    while todo:
        q=todo.pop()
        if q in ns or q%3!=1 or q%5==0 or (q+1)%5==0:return None
        f=factors(q+1);h=f.pop(2,0)
        if max(f.values(),default=1)>1:return None
        ns[q]=(h,tuple(f));todo.extend(f)
    return ns

def Fprod(S):return prod((F(p+1,p) for p in S),start=F(1))

def check_pure(data):
    cap=F(data['pure_cap']['cap']);assert 3*cap.numerator<4*cap.denominator
    # Reconstruct the elementary bound independently by integer products.
    num=128*715*256*64*3072;den=103*714*243*63*3071
    assert F(num,den)==cap
    for p in range(3,10000):
        # Pure upward tail at a residue-3 vertex: check the worst unary
        # step M=8, and the worst branching step M=14.
        q=8*p-1
        assert F(q+1,q)*(1+F(1,7*(q-1))) <= 1+F(1,7*(p-1))
        assert F(14*p,14*p-2)<1+F(1,7*(p-1))
    trees=[];eligible=[];cnt=Counter()
    for p in range(7,LIMIT,2):
        if spf[p]!=p:continue
        z=puretree(p);cnt['prime_roots_tested']+=1
        if z is None:continue
        assert Fprod(z)<=cap
        trees.append(z);cnt['pure_trees']+=1
        if p<=1000:eligible.append((p,z))
    # Exhaust every disjoint union of full pure trees with roots <=1000.
    best=F(1);bestS=[]
    def dfs(i,S,f):
        nonlocal best,bestS
        if i==len(eligible):
            cnt['complete_small_union_controls']+=1;assert f<=cap
            if f>best:best,bestS=f,sorted(S)
            return
        dfs(i+1,S,f);p,T=eligible[i]
        if not S.intersection(T):dfs(i+1,S|set(T),f*Fprod(T))
    dfs(0,set(),F(1))
    rng=random.Random(12105226)
    for _ in range(5000):
        S=set()
        for T in rng.sample(trees, min(12,len(trees))):
            if not S.intersection(T):S.update(T)
        assert Fprod(S)<=cap;cnt['random_disjoint_unions']+=1
    return dict(counts=cnt,best_small_forest=bestS,best_small_ratio=str(best),eligible_roots=[p for p,T in eligible])

def check_normalized(data):
    count=0;negative=0;positive=0
    # Independent signed subset enumeration; do not use a Mobius routine.
    for b in (1,2,4,8,16):
        for d in range(1,402,2):
            fac=factors(d);ps=sorted(fac);rad=prod(ps);c=d//rad;x=2**(b*c);k=len(ps)
            R=F(1)
            for mask in range(1<<k):
                j=prod(p for i,p in enumerate(ps) if mask>>i&1)
                term=F(x**j+1,x**j)
                R=R/term if (k-mask.bit_count())%2 else R*term
            assert F(x-1,x)<R<F(x,x-1) and (R>1)==(k%2==0)
            # Envelope check via exact cross products.
            S=F(1,x*(x*x-1));base=1+F(1,x)
            if k%2:base=1/base
            assert base*(1-S)<=R<=base/(1-S)
            if k%2==0:assert R<=1+F(1,x);positive+=1
            if b==1 and d>1 and min(ps)>=7:
                if k%2==0:assert 2/R>F(4,3)
                elif c==1:assert 1/R>=F(95,64)
                else:assert 1/R>1/(1-F(2,3*x))
                negative+=1
            count+=1
    assert count==data['normalized']['mobius_and_interval'] and positive==data['normalized']['positive_tight_interval']
    assert negative==data['normalized']['odd_exponent_packet_cases']
    # Universal polynomial checks; x>=8 in negative odd-core case,
    # x>=4 in even prime-power case. Test all integer x in a finite grid.
    for x in range(4,10001):
        assert (1+F(1,x))*(1-F(1,3*x))>1+F(1,x**3)
        if x>=8:assert (1+F(1,x))*(1-F(1,x*(x*x-1)))*(1-F(2,3*x))>1
    return dict(normalized=count,odd_cases=negative,gap_regressions=9997)

def check_periods(data):
    rows=data['periods']['constants'];count=0;budget=0
    rng=random.Random(1052)
    for row in rows:
        b=row['b'];r=row['r'];ell=row['ell'];D=row['D'];assert b==2**row['v']
        # Trial division independent of the generator's factor function.
        assert r==next(p for p in range(3,b+2,2) if (b+1)%p==0)
        assert ell==next(p for p in range(3,b*r+2,2) if (b*r+1)%p==0)
        assert ell!=r and D==max(r-1,ell-1)<=b*(b+1)
        for q in [q for q in range(3,400,2) if spf[q]==q]+[r]:
            p=r if q!=r else ell;j0=1 if q!=r else 2
            # Use Fermat period p-1, not the generator's minimal order.
            assert q%p and pow(q,p-1,p)==1
            for k in (1,2,5,11):
                j=j0+k*(p-1);assert (b*pow(q,j-1,p)+1)%p==0
                count+=1
            for m in range(1,101):
                E=sum(1 for j in range(j0+(p-1),m+1,p-1))
                assert m<=(p-1)*(E+1)+j0-1
                budget+=1
    return dict(periodic_certificates=count,budget_controls=budget)

if __name__=='__main__':
    d={'pure_cap': {'cap': '767725404160/576249850323'}, 'normalized': {'mobius_and_interval': 1005, 'positive_tight_interval': 495, 'odd_exponent_packet_cases': 106}, 'periods': {'constants': [{'D': 6, 'b': 2, 'ell': 7, 'r': 3, 'v': 1}, {'D': 4, 'b': 4, 'ell': 3, 'r': 5, 'v': 2}, {'D': 4, 'b': 8, 'ell': 5, 'r': 3, 'v': 3}, {'D': 16, 'b': 16, 'ell': 3, 'r': 17, 'v': 4}, {'D': 96, 'b': 32, 'ell': 97, 'r': 3, 'v': 5}, {'D': 4, 'b': 64, 'ell': 3, 'r': 5, 'v': 6}, {'D': 4, 'b': 128, 'ell': 5, 'r': 3, 'v': 7}, {'D': 256, 'b': 256, 'ell': 3, 'r': 257, 'v': 8}, {'D': 28, 'b': 512, 'ell': 29, 'r': 3, 'v': 9}, {'D': 4, 'b': 1024, 'ell': 3, 'r': 5, 'v': 10}]}}
    print(json.dumps(dict(status='INDEPENDENT_PRIME_POWER_BUDGET_ACCEPTED',pure=check_pure(d),normalized=check_normalized(d),periods=check_periods(d)),indent=2,sort_keys=True))
