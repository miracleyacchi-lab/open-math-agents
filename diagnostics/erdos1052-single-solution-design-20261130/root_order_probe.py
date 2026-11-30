#!/usr/bin/env python3
"""Finite falsification control for a proposed quarter-power order lemma.
The output is not a proof of that lemma or of H2.
"""
from functools import lru_cache
from math import log
from pathlib import Path
import json, sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1000000
spf=list(range(N+2))
for p in range(2,int((N+1)**0.5)+1):
    if spf[p]==p:
        for q in range(p*p,N+2,p):
            if spf[q]==q: spf[q]=p

def fac(n):
    out={}
    while n>1:
        p=spf[n]; e=0
        while n%p==0:n//=p;e+=1
        out[p]=e
    return out

@lru_cache(None)
def tree(p):
    f=fac(p+1)
    children=[q for q in f if q not in (2,5)]
    if any(f[q]!=1 for q in children):return None
    vertices={p}; H=f.get(2,0); T=f.get(5,0); L=not children
    for q in children:
        c=tree(q)
        if c is None:return None
        vs,h,t,l=c
        if vertices.intersection(vs):return None
        vertices.update(vs);H+=h;T+=t;L+=l
    return frozenset(vertices),H,T,int(L)

def order2(p):
    n=p-1
    for q in fac(n):
        while n%q==0 and pow(2,n//q,p)==1:n//=q
    assert pow(2,n,p)==1
    assert all(pow(2,n//q,p)!=1 for q in fac(n))
    return n

accepted=0; top=[]; leaf=[]
for p in range(3,N+1,2):
    if p==5 or spf[p]!=p:continue
    tr=tree(p)
    if tr is None:continue
    v,H,T,L=tr
    n=order2(p)
    if n%2:continue
    accepted+=1
    W=H+2*T
    row={'p':p,'ord2':n,'n':n//2,'H':H,'T':T,'W':W,'L':L,'N':len(v),'ratio_quarter':W/(L*(n/2)**.25),'ratio_log':W/(L*log(n+2)),'vertices':sorted(v)}
    top.append(row)
    if len(top)>60:top=sorted(top,key=lambda x:x['ratio_quarter'],reverse=True)[:30]
    if L==1:leaf.append(row)
result={'prime_ceiling':N,'accepted_roots_with_even_order':accepted,'top_quarter_ratios':sorted(top,key=lambda x:x['ratio_quarter'],reverse=True)[:20],'top_one_leaf_quarter_ratios':sorted(leaf,key=lambda x:x['ratio_quarter'],reverse=True)[:20],'notice':'Finite control only. No theorem is asserted.'}
p=Path(__file__).with_name('root_order_probe_results.json');p.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'prime_ceiling':N,'accepted':accepted,'top':result['top_quarter_ratios'][:10]},indent=2))
