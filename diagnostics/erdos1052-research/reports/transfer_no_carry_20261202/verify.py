#!/usr/bin/env python3
"""Independent exact verification of numerical certificates in result.json."""
from fractions import Fraction as F
from collections import Counter
from math import gcd, isqrt, prod
import sys, json


def ln_bounds(z,N=96):
    S=sum((z**(2*i+1)/(2*i+1) for i in range(N)),F(0))*2
    return S,S+2*z**(2*N+1)/((2*N+1)*(1-z*z))

def alpha_bounds():
    l,u=ln_bounds(F(1,3)); a,b=ln_bounds(F(1,9))
    return 2+a/u,2+b/l

def factors(n):
    # Independent prime sieve for all trial divisions used here.
    assert 1<=n<=2**32
    f=Counter()
    for p in PRIMES:
        if p*p>n:break
        while n%p==0:f[p]+=1;n//=p
    if n>1:f[n]+=1
    return f

def complete(n):
    f=factors(n);w=f.pop(5,0);assert 2 not in f
    if max(f.values(),default=1)>1:return None
    vertices=set(f);nodes={};frontier=set(f);roots=sorted(f)
    while frontier:
        p=frontier.pop();f=factors(p+1);h=f.pop(2,0);t=f.pop(5,0)
        if max(f.values(),default=1)>1 or vertices.intersection(f):return None
        vertices.update(f);frontier.update(f);nodes[p]=(h,t,tuple(f))
    return w,roots,nodes

# All trial-factor inputs below <=2^32, so primes <=65536 suffice.
SIEVE=bytearray(b'\x01')*65537;SIEVE[:2]=b'\0\0'
for p in range(2,257):
    if SIEVE[p]:SIEVE[p*p::p]=b'\0'*(((65536-p*p)//p)+1)
PRIMES=[p for p in range(2,len(SIEVE)) if SIEVE[p]]

def verify(data):
    lo,hi=alpha_bounds(); U=2**40-1;count=0
    assert 2*F(14,10)*30**5*32*2<2**33
    for row in data['caps']['rational_reductions']:
        p,q=row['p'],row['q'];assert row['w_cap']==U and gcd(p,q)==1 and q>U
        assert F(p,q)-F(1,2*U*q)<lo<hi<F(p,q)+F(1,2*U*q)
        m=row['m_cap'];assert 2**m<4*q<=2**(m+1)
        assert row['a_cap']==4*m+2 and row['X_cap']==2*m+1
        U=row['X_cap'];count+=1
    assert U==13
    assert all(128*(2**(5**w).bit_length()-5**w)>=3*2**(5**w).bit_length() for w in range(1,U+1))
    assert 2**7-5**3==3 and 2**6*3>=128
    assert data['caps']['final_a_cap']==22
    # Independent record calculation using small exact rational intervals,
    # rather than powers of 5 and bitlengths.
    D=10**50; l=int(lo*D);h=(hi*D).__ceil__();records=[];best_lo=best_hi=D
    for w in range(1,data['records']['record_range']+1):
        a,b=divmod(w*l,D);c,d=divmod(w*h,D);assert a==c
        if d<best_lo:records.append(w);best_lo,best_hi=b,d
        else:assert b>best_hi,'ambiguous record'
    assert records==data['records']['record_values']
    # Small binary exact closures and charged-half cases, independent sieve.
    for row in data['small_binary_sources']:
        z=complete(2**row['a']+1)
        assert row['unique_supply']==(z is not None)
        if z is not None:
            w,roots,ns=z
            assert row['roots']==roots and row['nodes']==sorted(ns)
            assert row['X']==w+sum(t for h,t,cs in ns.values())
            assert row['Y']==row['a']-sum(h for h,t,cs in ns.values())
    for row in data['pure_charged']['small_s']:
        s=row['s'];m=(s-1)//2
        z=next(q for q in (2**s-2**(m+1)+1,2**s+2**(m+1)+1) if q%5==0)
        c=complete(z)
        if c is None:assert row['reason']=='ordinary_supply_collision'
        else:
            w,_,ns=c;assert row['W']==w+sum(t for h,t,cs in ns.values()) and row['has_three']==(3 in ns)
            assert row['W']>1 or row['has_three']
    # Verify every displayed rational bound via integer cross multiplication.
    g=data['pure_charged']; L=F(g['target_lower']);H=F(g['target_upper'])
    assert L==F(5*2**33,4*(2**33+2**17+1)) and H==F(5*2**16,4*(2**16-1))
    for kind,rat in g['cases'].values():
        r=F(rat);t=L if kind=='upper' else H
        n=r.numerator*t.denominator-t.numerator*r.denominator
        assert n<0 if kind=='upper' else n>0
    for p,d in g['composite_divisors'].items():assert 1<d<int(p) and int(p)%d==0
    # Alternative small-X complete-prefix generator: subset of available
    # roots, multiplied by 2^h 5^t. No scan of arbitrary p intervals.
    low_nodes=0;extensions=0
    for row in data['low_transfer']['rows']:
        x,b,Y=row['x'],row['b'],row['Y']
        _,_,base=complete((5**b+1)//2)
        h0=sum(h for h,t,cs in base.values());f0=prod((F(p+1,p) for p in base),start=F(1))
        T=F(2**(Y+1),5**x)/f0;L=T*F(5**41,5**41+1)
        count2=Counter();mx=0
        if Y<=h0:count2['base_budget']+=1
        elif T<=1:count2['base_ratio']+=1
        else:
            stack=[((),1,Y-h0,F(1))]
            while stack:
                front,last,h,F0=stack.pop();count2['prefixes']+=1
                if F0>=T:continue
                if not h:
                    count2['terminal']+=1
                    if F0>=L:
                        z=F0/(T-F0);e=0
                        if z.denominator==1:
                            n=z.numerator
                            while n>1 and n%5==0:n//=5;e+=1
                            assert n!=1 or e<41 or e%b!=0 or e//b%2==0
                    continue
                assert F0<L
                hi=(h*L/(L-F0)).__floor__();mx=max(mx,hi)
                assert hi<10000
                lo=max(last+1,1+(F0/(T-F0)).__floor__())
                for mask in range(1<<len(front)):
                    used=tuple(q for i,q in enumerate(front) if mask>>i&1)
                    M=prod(used)
                    for k in range(1,h+1):
                        z=2**k*M
                        while z<=hi+1:
                            p=z-1
                            if lo<=p<=hi and p not in base and p not in (2,5) and (b!=1 or p%3==1) and factors(p)==Counter({p:1}):
                                count2['prime_extensions']+=1
                                stack.append((tuple(q for q in front if q not in used)+(p,),p,h-k,F0*F(p+1,p)))
                            z*=5
        assert mx==row['maxcap']
        for k in ('prefixes','prime_extensions','terminal','base_budget','base_ratio'):
            assert count2[k]==row['counts'].get(k,0)
        low_nodes+=count2['prefixes'];extensions+=count2['prime_extensions']
    return dict(status='INDEPENDENT_NO_CARRY_AND_PURE_CHARGED_CERTIFICATES_ACCEPTED',
                rational_approximations=count,record_checks=data['records']['record_range'],
                small_binary_checks=len(data['small_binary_sources']),small_charged_checks=len(data['pure_charged']['small_s']),
                exact_gap_checks=len(data['pure_charged']['cases']),low_transfer_rows=len(data['low_transfer']['rows']),
                low_transfer_prefixes=low_nodes,low_transfer_extensions=extensions)

if __name__=='__main__':print(json.dumps(verify(json.load(open(sys.argv[1] if len(sys.argv)>1 else 'result.json'))),indent=2,sort_keys=True))
