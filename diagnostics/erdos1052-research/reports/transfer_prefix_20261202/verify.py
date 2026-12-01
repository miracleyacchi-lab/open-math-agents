#!/usr/bin/env python3
"""Independent enumeration using iterative subset products, alternative modular witnesses,
and integer cross multiplication. Admitted candidates are an over-approximation of primes.
"""
import json, sys
from fractions import Fraction
from math import prod, isqrt
from functools import lru_cache
from collections import Counter
SMALL=(2,3,5,7,11,13,17,19,23,29,31,37)
@lru_cache(None)
def permitted(p):
    # One-sided strong probable prime screen, independent direct modular exponentiation.
    if p<2:return False
    if p in SMALL:return True
    if any(p%q==0 for q in SMALL):return False
    n=p-1; s=(n&-n).bit_length()-1; d=n>>s
    return all(pow(a,d,p)==1 or any(pow(a,d<<j,p)==p-1 for j in range(s)) for a in SMALL[:7])

def base_data(b):
    p=(5**b+1)//2; h=0; f=Fraction(1); nodes=[]
    while p>1:
        assert all(p%d for d in range(2,isqrt(p)+1)) and p!=5
        nodes.append(p);f*=Fraction(p+1,p)
        v=p+1; k=(v&-v).bit_length()-1;h+=k;v>>=k
        while v%5==0:v//=5
        p=v
    return tuple(sorted(nodes)),h,f

def enumerate_labels(roots,lo,hi,h,base,b):
    # Iterative subset construction, then smooth powers times subset products.
    subsets=[(1,0)]
    for i,q in enumerate(roots):
        subsets += [(m*q,mask|(1<<i)) for m,mask in subsets if 2*m*q<=hi+1]
    out=[]; tested=0;reject=0
    for k in range(1,h+1):
        v=1<<k
        while v<=hi+1:
            for m,mask in subsets:
                n=m*v-1
                if not lo<=n<=hi or n in base or n in (2,5) or b==1 and n%3!=1:continue
                tested+=1
                if permitted(n):out.append((n,k,tuple(q for i,q in enumerate(roots) if not (mask>>i)&1)))
                else:reject+=1
            v*=5
    assert len(out)==len(set(out))
    return sorted(out),tested,reject

def verify_row(row):
    x,b=row['x'],row['b']; M=5**x; y=M.bit_length()-1
    assert 2**y<M<2**(y+1)
    base,h0,f0=base_data(b)
    T=Fraction(2**(y+1),M)/f0; L=T*Fraction(5**41,5**41+1)
    assert y==row['y'] and str(T)==row['residual_target']
    c=Counter(); maxcap=largest=0
    if y<=h0:c['base_budget']+=1
    elif T<=1:c['base_ratio']+=1
    else:
        stack=[((),1,y-h0,1,1)]
        while stack:
            roots,last,h,u,v=stack.pop();c['nodes']+=1
            if u*T.denominator>=v*T.numerator:c['upper']+=1;continue
            if not h:
                c['terminal']+=1
                if u*L.denominator>=v*L.numerator:
                    n=u*T.denominator;d=v*T.numerator-n
                    q,r=divmod(n,d)
                    assert r or q<5**41 or not is_power5_in_branch(q,b)
                continue
            a=v*L.numerator;z=a-u*L.denominator
            assert z>0,'unresolved near-target prefix'
            hi=h*a//z
            lo=max(last+1,1+u*T.denominator//(v*T.numerator-u*T.denominator))
            maxcap=max(maxcap,hi)
            if hi<lo:c['empty_interval']+=1;continue
            c['expanded']+=1
            cand,tested,reject=enumerate_labels(roots,lo,hi,h,base,b)
            c['tested_labels']+=tested;c['composite_witnesses']+=reject;c['admitted_labels']+=len(cand)
            for p,k,rr in reversed(cand):
                largest=max(largest,p)
                f=Fraction(u*(p+1),v*p)
                stack.append((rr+(p,),p,h-k,f.numerator,f.denominator))
    assert {k:v for k,v in c.items() if v}=={k:v for k,v in row['counts'].items() if v},(x,b,c,row['counts'])
    assert (maxcap,largest)==(row['max_cap'],row['largest_admitted'])
    assert row['excluded'] and row['unresolved'] is None
    return c

def is_power5_in_branch(n,b):
    e=0
    while n>1 and n%5==0:n//=5;e+=1
    return n==1 and e%b==0 and (e//b)%2==1

def brute_controls():
    count=0
    for roots in ((),(3,),(7,13),(19,31,79),(7,11,19,31)):
      for b in (1,2,4):
       base,_,_=base_data(b)
       for h in range(1,7):
        lo=max(roots,default=1)+1;hi=2000
        out,_,_=enumerate_labels(roots,lo,hi,h,base,b)
        direct=[]
        for p in range(lo,hi+1):
            if p in base or p in (2,5) or b==1 and p%3!=1 or not permitted(p):continue
            v=p+1;k=(v&-v).bit_length()-1;v>>=k
            if not 1<=k<=h:continue
            while v%5==0:v//=5
            used=[]
            for q in roots:
                if v%q==0:v//=q;used.append(q)
            if v==1:direct.append((p,k,tuple(q for q in roots if q not in used)))
        assert out==direct
        count+=1
    return count

if __name__=='__main__':
    r=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'result.json'))
    assert r['min_e']==41 and r['all_excluded']
    assert [(z['x'],z['b']) for z in r['rows']]==[(x,b) for x in range(1,16) for b in (1,2,4)]
    total=Counter()
    for row in r['rows']:total.update(verify_row(row))
    print(json.dumps({'status':'INDEPENDENT_TRANSFER_PREFIX_EXCLUSION_ACCEPTED','rows':len(r['rows']),'counts':dict(total),'brute_candidate_generation_controls':brute_controls(),'claim':'Under exact balance, e>=41, 8 not dividing e: X>=16 and Y>=37. No primality claimed for admitted labels.'},indent=2,sort_keys=True))
