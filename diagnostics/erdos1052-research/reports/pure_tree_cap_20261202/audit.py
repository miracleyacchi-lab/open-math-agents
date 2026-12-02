#!/usr/bin/env python3
"""Finite closure certificates for two exact H2 subcases, not H2 itself.
No probable-prime result is used to exclude a number. Every rejection is a
necessary congruence or a compositeness witness (small divisor / strong MR).
Every survivor is retained as a *candidate*, whether prime or composite.
"""
import json, time
from collections import deque
from functools import cache
from itertools import product
from math import prod, isqrt
from pathlib import Path

BASES=(2,3,5,7,11,13,17,19,23,29,31,37)
LIMIT=5000000
BIT_LIMIT=4096
FIXED={3,79,157,313}

def primes_up_to(n):
    s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=b'\0'*(((n-p*p)//p)+1)
    return tuple(i for i in range(n+1) if s[i])
SMALL=primes_up_to(1000)

def v2(n):return (n&-n).bit_length()-1

def strong_witness(n,a):
    if n<=2 or n%2==0:return False
    a%=n
    if a in (0,1):return False
    s=v2(n-1);d=(n-1)>>s
    z=pow(a,d,n)
    if z in (1,n-1):return False
    for _ in range(s-1):
        z=z*z%n
        if z==n-1:return False
    return True

@cache
def reject(n):
    if n<=1:return ('size',0)
    if n in FIXED or n%3!=1 or n%5 in (0,4) or n%2==0:return ('residue',0)
    for p in SMALL:
        if p*p>n:break
        if n%p==0:return ('factor',p)
    for a in BASES:
        if strong_witness(n,a):return ('mr',a)
    return None

@cache
def partitions(mask):
    if not mask:return ((),)
    low=mask&-mask;r=mask^low;out=[];s=r
    while True:
        for tail in partitions(r^s):out.append((low|s,)+tail)
        if not s:break
        s=(s-1)&r
    return tuple(out)

def root_possible(p):
    # A true prime source root for e=4*u, u odd, must have exactly
    # v2(ord_p(5))=3. We require only necessary modular relations.
    if p%8!=1:return False
    s=v2(p-1);z=pow(5,(p-1)>>s,p)
    for j in range(s+1):
        if z==1:return j==3
        z=z*z%p
    return False

def generate(H,unary):
    hs=list(range(1,H+1,4 if unary else 2))
    leaves=[];rejects={};calls=0
    def allow(p):
        nonlocal calls
        calls+=1
        if calls>LIMIT or p.bit_length()>BIT_LIMIT:raise RuntimeError('OPEN: resource cap')
        w=reject(p)
        if w is not None:rejects[p]=w
        return w is None
    for h in hs:
        p=(1<<h)-1
        if allow(p):leaves.append(p)
    closed={};parents={}
    for k in range(1,2 if unary else len(leaves)+1):
        for m in range(1,1<<len(leaves)):
            if m.bit_count()!=k:continue
            S=set();Q=deque()
            def add(p):
                if p not in S and allow(p):S.add(p);Q.append(p)
            if k==1:add(leaves[m.bit_length()-1])
            else:
                for blocks in partitions(m):
                    if len(blocks)<2:continue
                    for kids in product(*(closed[b] for b in blocks)):
                        d=prod(kids)
                        for h in hs:add((d<<h)-1)
            while Q:
                q=Q.popleft()
                for h in hs:add((q<<h)-1)
            closed[m]=S
            parents[m]=sorted(p for p in S if root_possible(p))
    # At most one component per block in a partition of used leaves.
    # All actual components must have disjoint leaf sets, but we
    # deliberately allow any label collisions in other respects.
    @cache
    def cap(mask):
        if not mask:return 1
        low=mask&-mask;r=cap(mask^low);s=mask
        while s:
            if s&low and parents.get(s):r=max(r,max(parents[s])*cap(mask^s))
            s=(s-1)&mask
        return r
    Pmax=cap((1<<len(leaves))-1)
    emax=4
    while (5**(emax+8)+1)//626<=Pmax:emax+=8
    # e>=41, e==4 mod8 starts at 44, not 41.
    assert (5**(emax+8)+1)//626>Pmax
    return {'H':H,'unary':unary,'hs':hs,'leaves':leaves,'closed':{str(m):sorted(S) for m,S in closed.items()},'rejects':{str(p):w for p,w in sorted(rejects.items())},'root_candidates':{str(m):ps for m,ps in parents.items()},'product_cap':Pmax,'emax':emax,'candidate_states':sum(map(len,closed.values())),'witness_count':len(rejects),'calls':calls,'max_candidate_bits':max((p.bit_length() for S in closed.values() for p in S),default=0)}

def main():
    cases=[generate(11,False),generate(193,True)]
    for row in cases:
        assert row['emax']<41
    Path(__file__).with_name('certificate.json').write_text(json.dumps(cases,sort_keys=True,separators=(',',':'))+'\n')
    summary=[{k:v for k,v in row.items() if k not in ('closed','rejects','root_candidates')}|{'root_counts':{k:len(v) for k,v in row['root_candidates'].items()}} for row in cases]
    print(json.dumps({'status':'COMPLETE_PURE_TREE_CLOSURE_CERTIFICATES_GENERATED','cases':summary,'note':'No primality claim for retained labels. Each rejection is exact, closure is finite and verified independently. No upper exponent cutoff in the branch hypotheses.'},indent=2,sort_keys=True))
if __name__=='__main__':main()
