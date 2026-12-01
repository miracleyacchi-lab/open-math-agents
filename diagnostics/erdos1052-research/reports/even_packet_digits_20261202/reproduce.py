"""Independent exact integer controls of low dyadic-budget source packets.
Relax prime labels to positive odd integers excluding 5 and enforce only
necessary leaf congruences (and distinct labels); this is a safe superset.
"""
from itertools import product
from math import prod
from collections import Counter
import json

def v5(n):
    assert n;k=0
    while n%5==0:n//=5;k+=1
    return k

def test(H,T):
    c=Counter();survivors=[]
    for n in range(1,H+1):
        # Labels in child-before-parent topological order. n denotes source.
        for parent in product(*(range(i+1,n+1) for i in range(n))):
            roots=[i for i,j in enumerate(parent) if j==n]
            ch=[[i for i,j in enumerate(parent) if j==k] for k in range(n)]
            for hs in product(range(1,H+1),repeat=n):
                if sum(hs)!=H or any(hs[i]!=1 for i in roots):continue
                c['topology_weight_controls']+=1
                for ts in product(range(T+1),repeat=n):
                    ps=[];ok=True
                    for i in range(n):
                        p=(2**hs[i]*5**ts[i])*prod(ps[j] for j in ch[i])-1
                        # Ordinary distinct prime labels; relax primality but preserve
                        # necessary absence of 1,5, and nonprime multiples of 3.
                        if p<=1 or p==5 or p%5==0 or (p%3==0 and p!=3) or p in ps:
                            ok=False;break
                        if not ch[i] and hs[i]==1 and (ts[i]<4 or ts[i]%2):ok=False;break
                        ps.append(p)
                    c['valuation_vector_controls']+=1
                    if not ok:continue
                    c['relaxed_forests']+=1
                    Q=prod(ps[i] for i in roots)
                    if Q%5!=1:continue
                    c['mod5_pass']+=1
                    k=v5(Q-1)
                    if k<2 or k%2:continue
                    c['even_exact_valuation_pass']+=1
                    M=5**(k+2)
                    for eps in (1,-1):
                        if Q%M==pow(1+5**k,eps,M):
                            c['two_digit_pass']+=1
                            if len(survivors)<6:survivors.append(dict(parent=parent,hs=hs,ts=ts,ps=ps,k=k,eps=eps))
    return dict(H=H,T=T,counts=dict(c),first_relaxed_survivors=survivors)

import json,sys
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt
from bisect import bisect_left, bisect_right
SMALL=(2,3,5,7,11,13,17,19,23,29,31,37)
@lru_cache(maxsize=400000)
def permitted(p):
    if p<2:return False
    if p in SMALL:return True
    if any(p%q==0 for q in SMALL):return False
    n=p-1; s=(n&-n).bit_length()-1; d=n>>s
    for a in SMALL[:7]:
        if pow(a,d,p)==1:continue
        if not any(pow(a,d<<j,p)==p-1 for j in range(s)):return False
    return True

def base_data(b):
    p=(5**b+1)//2; h=w=0; f=F(1); nodes=[]
    while p>1:
        assert p!=5 and all(p%d for d in range(2,isqrt(p)+1))
        nodes.append(p);f*=F(p+1,p)
        v=p+1
        while v%2==0:v//=2;h+=1
        while v%5==0:v//=5;w+=1
        p=v
    return tuple(sorted(nodes)),h,w,f

@lru_cache(maxsize=2048)
def target_value(T,E):
    return T*F(5**E,5**E+1)

def lower(T,f,b,K):
    E=next(e for e in range(K,K+2*b) if e%b==0 and e//b%2==1)
    # Binary search in exponent steps, separate from the generator's linear recurrence.
    def target(j):return target_value(T,E+2*b*j)
    if target(0)>f:return E,target(0)
    hi=1
    while target(hi)<=f:hi*=2
    lo=0
    while hi-lo>1:
        j=(lo+hi)//2
        if target(j)>f:hi=j
        else:lo=j
    return E+2*b*hi,target(hi)

def candidates(roots,lo,cap,h,base,b):
    subs=[(1,())]
    for q in roots:
        subs += [(r*q,c+(q,)) for r,c in subs if 2*r*q<=cap+1]
    out=[];tested=0;rejected=0
    pw=[1]
    while pw[-1]*5<=cap+1:pw.append(pw[-1]*5)
    for r,c in subs:
        rr=tuple(q for q in roots if q not in c)
        for k in range(1,h+1):
            n=r*2**k
            if n>cap+1:break
            t0=bisect_left(pw,(lo+n)//n)
            t1=bisect_right(pw,(cap+1)//n)
            for t in range(t0,t1):
                p=n*pw[t]-1
                if p not in base and p not in (2,5) and (b!=1 or p%3==1):
                    tested+=1
                    if permitted(p):out.append((p,k,t,rr))
                    else:rejected+=1
    assert len(out)==len(set(out))
    return sorted(out),tested,rejected

def check(row):
    x,b=row['x'],row['b'];Y=(5**x).bit_length()-1
    base,h0,w0,F0=base_data(b);T=F(2**(Y+1),5**x)/F0
    assert 2**Y<5**x<2**(Y+1) and row['Y']==Y
    c=Counter();maxcap=maxlabel=maxE=0
    if Y<=h0:c['base_budget']+=1
    elif T<=1:c['base_ratio']+=1
    else:
        stack=[((),1,Y-h0,0,F(1))]
        while stack:
            roots,last,h,w,f=stack.pop();c['nodes']+=1
            if f>=T:c['upper']+=1;continue
            if h==0:
                c['terminal']+=1
                e=x+w0+w
                if e>=41 and e%b==0 and e//b%2==1:
                    # Check final abundance, not the generator's source equation.
                    assert f!=T*F(5**e,5**e+1)
                continue
            E,L=lower(T,f,b,max(41,x+w0+w));maxE=max(maxE,E)
            if E>41:c['raised_lower_exponent']+=1
            cap=int(h*L/(L-f));lo=max(last+1,int(f/(T-f))+1)
            maxcap=max(maxcap,cap)
            if cap<lo:c['empty_interval']+=1;continue
            c['expanded']+=1
            cand,n,r=candidates(roots,lo,cap,h,base,b)
            c['tested_labels']+=n;c['composite_witnesses']+=r;c['admitted_labels']+=len(cand)
            for p,k,t,rr in reversed(cand):
                maxlabel=max(maxlabel,p)
                stack.append((rr+(p,),p,h-k,w+t,f*F(p+1,p)))
    assert dict(c)==row['counts'],(row,c)
    assert (maxcap,maxlabel,maxE)==(int(row['maxcap']),int(row['maxlabel']),row['max_lower_exp'])
    assert row['excluded'] and row['unresolved'] is None
    return c


if __name__=='__main__':
    rows=[test(H,16) for H in (1,2,3,4)]
    assert all(not row['first_relaxed_survivors'] for row in rows)
    row={'Y': 46, 'b': 2, 'counts': {'admitted_labels': 6260, 'composite_witnesses': 35440, 'empty_interval': 1322, 'expanded': 4003, 'nodes': 6261, 'raised_lower_exponent': 5325, 'terminal': 936, 'tested_labels': 41700}, 'excluded': True, 'max_lower_exp': 70, 'maxcap': '8269187261', 'maxlabel': '7812249799', 'unresolved': None, 'x': 20}
    c=check(row)
    print(json.dumps({'status':'EVEN_PACKET_LOW_BUDGET_AND_X20_B2_ACCEPTED','low_budget_rows':rows,'x20b2':row,'independent_counts':dict(c)},indent=2,sort_keys=True))
