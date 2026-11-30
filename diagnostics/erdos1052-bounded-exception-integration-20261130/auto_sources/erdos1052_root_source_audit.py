"""Exact source audit, conditional on odd e and the earlier 33-prime core.
No bound on actual a,e or primes. Python standard library only.
"""
from math import isqrt, prod
from fractions import Fraction as F
from functools import lru_cache
from array import array
from collections import Counter
import json
N=5_000_000
S={3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499,1951,823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,8191}
W={12703,12799,15607,15991,16381,20023,20479,24979,31249,31981,40903,41149,49957,49999,62497,160183,635149}
spf=array('I',range(N+2))
for p in range(2,isqrt(N+1)+1):
    if spf[p]==p:
        for i in range(p*p,N+2,p):
            if spf[i]==i:spf[i]=p
@lru_cache(None)
def fac(n):
    d={}
    while n>1:
        p=spf[n];d[p]=d.get(p,0)+1;n//=p
    return d
def prime(n):
    if n<=N:return n>=2 and spf[n]==n
    return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
def owners(core):
    own={3:0} # odd e: 3 supplied by 5^e+1
    for p in core:
        for q,k in fac(p+1).items():
            if q in (2,5):continue
            if k!=1 or q in own or q not in core:return None
            own[q]=p
    return own
assert all(prime(p) for p in S)
own=owners(S);assert own is not None
base=prod(F(p+1,p) for p in S);threshold=base/(2-base)
# Every support prime <= N has a downward closure; the following ascending
# computation is exhaustive for NECESSARY conditions, not sufficient ones.
nodes={}; tested=0
for p in range(7,N+1,6):
    if not prime(p) or p in S:continue
    tested+=1
    if p<=threshold:continue
    ff=fac(p+1);cs=set(ff)-{2,5}
    if any(ff[q]!=1 or q in own or (q not in S and q not in nodes) for q in cs):continue
    closure={p}
    for q in cs:
        if q in nodes:closure.update(nodes[q])
    if owners(S|closure) is None or base*prod(F(q+1,q) for q in closure)>=2:continue
    nodes[p]=closure
C=set(nodes);Q=C|(S-own.keys())
@lru_cache(None)
def order(b,q):
    assert prime(q) and b%q
    d=q-1
    for p in fac(d):
        while d%p==0 and pow(b,d//p,q)==1:d//=p
    assert pow(b,d,q)==1 and all(pow(b,d//p,q)!=1 for p in fac(d))
    return d
R=[r for r in range(7,300001,2) if prime(r) and (r in own or r not in S|C)]
# Additional large-prime certificates (not primality guesses).
large={(1587997,2):(29642593,17),(3901957,2):(53326733,None)}
rows=[]
for q in sorted(Q):
    for b in (2,5):
        o=order(b,q); d=o//2
        row=dict(q=q,base=b,order=o)
        if o%(8 if b==2 else 4)!=(4 if b==2 else 2):
            row['reason']='order_layer'
        else:
            assert pow(b,d,q)==q-1
            row['seed']=d
            r=next((r for r in R if pow(b,d,r)==r-1),None)
            if r is not None:
                row.update(witness=r,reason='owned_collision' if r in own else 'inadmissible_prime')
            elif (q,b) in large:
                r,s=large[q,b];assert prime(r) and pow(b,d,r)==r-1
                if s is None:assert r%3==2
                else:assert prime(s) and s%3==2 and (r+1)%s==0
                row.update(witness=r,successor=s,reason='large_chain_obstruction')
            else:row['reason']='unresolved'
        rows.append(row)
wo=owners(S|W);assert wo is not None and W<=C
wf=(S|W)-wo.keys()
remaining=[r for r in rows if r['reason']=='unresolved']
assert len(C)==138 and len(Q)==151 and len(wf)==17
assert {(r['q'],r['base']) for r in remaining}=={(255847,5),(2499997,2),(2562943,5)}
assert all(r['q'] not in wf for r in remaining)
# Source witnesses independent of the earlier optimization: all arithmetic
# certificates are checked via trial/sieve primality and modular exponentiation.
result=dict(N=N,conditional_core=sorted(S),tested_primes=tested,admissible_extra_primes=sorted(C),possible_frontier=sorted(Q),counts=dict(Counter(r['reason'] for r in rows)),unresolved=remaining,prior_witness_frontier=sorted(wf),prior_witness_required_external_supplier_incidences=len(wf),rows=rows)
print(json.dumps(result,indent=2))
