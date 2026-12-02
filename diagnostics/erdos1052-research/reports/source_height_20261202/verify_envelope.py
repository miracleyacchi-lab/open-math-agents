"""Independent finite-envelope check: SPF sieve, exact set-packing DP."""
from fractions import Fraction as F
from math import prod,isqrt
from pathlib import Path
import json
B=10000
sp=list(range(B+2))
for p in range(2,isqrt(B+1)+1):
    if sp[p]==p:
        for q in range(p*p,B+2,p):
            if sp[q]==q:sp[q]=p

def factors(n):
    v=[]
    while n>1:
        q=sp[n];v.append(q);n//=q
    return [q for q in v if q not in (2,5)]

def calc(fixed):
    cl={};leaves={};opt={};N=0
    for p in range(3,B+1,2):
        if sp[p]!=p or p in fixed or (p!=3 and p%3!=1):continue
        ch=factors(p+1)
        if len(ch)!=len(set(ch)) or any(q not in cl for q in ch):continue
        cs={p};ls=set()
        for q in ch:
            if cl[q]&cs:break
            cs|=cl[q];ls|=leaves[q]
        else:
            cl[p]=cs;leaves[p]=ls or {p};N+=1
            k=frozenset(leaves[p]);v=prod((F(q+1,q) for q in cs),start=F(1))
            if p!=3:v*=F(B+2,B)
            opt[k]=max(opt.get(k,F(0)),v)
    dp={frozenset():F(1)}
    for k,v in opt.items():
        for m,f in list(dp.items()):
            if not k&m:dp[k|m]=max(dp.get(k|m,F(0)),f*v)
    # Independent tail calculation by h: group t parity and sum geometric series.
    # Finite h<=16 with t>=0; after that all h,t pass the cutoff.
    S=F(0)
    H=16
    assert 2**(H+1)>B+1
    for h in range(1,H+1):
        t=0 if h%2 else 1
        while 2**h*5**t<=B+1:t+=2
        S+=F(2,2**h*5**t)*F(25,24)
    for h in (H+1,H+2):
        t=0 if h%2 else 1
        S+=F(2,2**h*5**t)*F(25,24)*F(4,3)
    U=max(dp.values())*prod((F(q+1,q) for q in fixed),start=F(1))/(1-S)
    return U,N,len(opt),len(dp)

j=json.loads(Path(__file__).with_name('verification.json').read_text())
out={}
for key,fixed in [('b2_envelope',{13,7}),('b4_relaxed_witness',{313,157,79})]:
    U,n,o,d=calc(fixed)
    assert U==F(j[key]['U']) and n==j[key]['vertices'] and o==j[key]['options']
    out[key]={'U_exact_match':True,'vertices':n,'options':o,'packing_states':d}
print(json.dumps({'status':'INDEPENDENT_ENVELOPE_EXACT_MATCH','results':out},indent=2,sort_keys=True))
