#!/usr/bin/env python3
"""Exact universal transfer-budget exclusion. Prime filters are one-sided.
An admitted label need not be prime. A failed test supplies a proof of composite.
No maximum actual prime is assumed; cap/node limits produce OPEN, not exclusion.
"""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
import argparse, json

BASE={1:((3,),2,F(4,3)),2:((7,13),4,F(16,13)),4:((79,157,313),6,F(320,313))}
BASES=(2,3,5,7,11,13,17,19,23,29,31,37)
@lru_cache(None)
def filter_label(p):
    if p<2:return False
    for q in BASES:
        if p%q==0:return p==q
    d=p-1;s=0
    while d%2==0:d//=2;s+=1
    for a in BASES[:7]:
        z=pow(a,d,p)
        if z in (1,p-1):continue
        for _ in range(s-1):
            z=z*z%p
            if z==p-1:break
        else:return False
    return True

def floor(q):return q.numerator//q.denominator

def run(x,b,min_e=41,cap_limit=10**80,node_limit=2_000_000):
    y=5**x; y=y.bit_length()-1
    base,h0,f0=BASE[b]
    t=F(2**(y+1),5**x)/f0
    lower=t*F(5**min_e,5**min_e+1)
    cnt=Counter(); largest=0;maxcap=0;unresolved=None
    def dfs(roots,last,h,prod):
        nonlocal largest,maxcap,unresolved
        cnt['nodes']+=1
        if cnt['nodes']>node_limit:
            unresolved={'reason':'node_limit'};return False
        if prod>=t:cnt['upper']+=1;return True
        if h==0:
            cnt['terminal']+=1
            if prod<lower:return True
            z=prod/(t-prod)
            if z.denominator!=1:return True
            n=z.numerator; e=0
            while n%5==0:n//=5;e+=1
            if n!=1 or e<min_e or e%b or (e//b)%2==0:return True
            unresolved={'reason':'terminal_candidate','e':e,'roots':roots};return False
        if prod>=lower:
            unresolved={'reason':'near_target','roots':roots,'remaining':h,'F':str(prod)};return False
        cap=floor(h*lower/(lower-prod));maxcap=max(maxcap,cap)
        lo=max(last+1,floor(prod/(t-prod))+1)
        if cap<lo:cnt['empty_interval']+=1;return True
        if cap>cap_limit:
            unresolved={'reason':'cap_limit','cap':cap,'roots':roots,'remaining':h};return False
        cnt['expanded']+=1
        candidates=[]
        def sub(i,pr,chosen):
            if i==len(roots):
                for k in range(1,h+1):
                    m=pr*2**k
                    if m>cap+1:break
                    while m<lo+1:m*=5
                    while m<=cap+1:
                        p=m-1
                        if p not in base and p not in (2,5) and (b!=1 or p%3==1):
                            cnt['tested_labels']+=1
                            if filter_label(p):candidates.append((p,k,chosen));cnt['admitted_labels']+=1
                            else:cnt['composite_witnesses']+=1
                        m*=5
                return
            sub(i+1,pr,chosen)
            if pr*roots[i]*2<=cap+1:sub(i+1,pr*roots[i],chosen+(roots[i],))
        sub(0,1,())
        for p,k,ch in sorted(candidates):
            largest=max(largest,p)
            if not dfs(tuple(q for q in roots if q not in ch)+(p,),p,h-k,prod*F(p+1,p)):return False
        return True
    if y<=h0:
        cnt['base_budget']+=1;ok=True
    elif t<=1:
        cnt['base_ratio']+=1;ok=True
    else:ok=dfs((),1,y-h0,F(1))
    return dict(x=x,b=b,y=y,residual_target=str(t),excluded=ok,counts=dict(cnt),max_cap=maxcap,largest_admitted=largest,unresolved=unresolved)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--start',type=int,default=1);p.add_argument('--stop',type=int,default=15);p.add_argument('--nodes',type=int,default=2_000_000);args=p.parse_args()
    rows=[run(x,b,node_limit=args.nodes) for x in range(args.start,args.stop+1) for b in BASE]
    print(json.dumps({'method':'adaptive increasing complete-prefix enumeration; one-sided composite witnesses','min_e':41,'rows':rows,'all_excluded':all(r['excluded'] for r in rows)},indent=2,sort_keys=True))
