#!/usr/bin/env python3
"""Exact arithmetic for the all-size 103-anchor exclusion. Not a proof by enumeration of a."""
from fractions import Fraction as F
from math import isqrt, prod
from collections import Counter
from functools import lru_cache
import json


@lru_cache(None)
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def factor(n):
    old=n; out=Counter(); d=2
    while d*d<=n:
        while n%d==0: out[d]+=1; n//=d
        d=3 if d==2 else d+2
    if n>1: out[n]+=1
    assert prod(p**k for p,k in out.items())==old
    assert all(prime(p) for p in out)
    return out


def source(a, lifo):
    f=factor(2**a+1); w=f.pop(5,0); roots=sorted(f)
    if any(k>1 for k in f.values()): return dict(a=a,valid=False)
    todo=roots[:]; nodes={}; owner={p:0 for p in roots}
    while todo:
        p=todo.pop(-1 if lifo else 0)
        f=factor(p+1); h=f.pop(2,0); t=f.pop(5,0)
        for q,k in sorted(f.items()):
            if k>1 or q in owner:
                return dict(a=a,valid=False,collision=q,first_supplier=owner.get(q,p),second_supplier=p)
        assert h>=1 and all(q<p for q in f)
        nodes[p]=(h,t,tuple(sorted(f)))
        for q in f: owner[q]=p;todo.append(q)
    return dict(a=a,valid=True,roots=roots,vertices=sorted(nodes),X=w+sum(t for h,t,cs in nodes.values()))


def main():
    N = 38
    y = [(5**w).bit_length()-1 for w in range(N+1)]
    t = [F(5**w, 2**y[w]) for w in range(N+1)]
    R = [0]*(N+1)
    for X in range(1, N+1):
        R[X] = max(1+R[X-w] for w in range(1,X+1) if y[w]+y[X-w]==y[X])
    # Independent exhaustive unordered partitions. Every positive partition
    # is a permutation of one of these nondecreasing partitions.
    checks = 0
    def parts(n, lo=1):
        if n==0:
            yield ()
        else:
            for k in range(lo,n+1):
                for rest in parts(n-k,k):
                    yield (k,)+rest
    for X in range(1,N+1):
        actual = 0
        for p in parts(X):
            checks += 1
            if sum(y[w] for w in p)==y[X]:
                actual=max(actual,len(p))
        assert R[X]==actual
    anchor=F(128,103)
    assert 103+1==8*13 and 13+1==2*7 and 7+1==8
    assert all(prime(p) for p in (7,13,103))
    assert prod(F(p+1,p) for p in (7,13,103))==anchor
    assert t[19]**2<anchor
    assert F(4,3)*anchor>F(25,16)
    # In H2, a odd or 4|a forces 3 into D2. If 3 is absent from D2,
    # 103 and R2=2 force a=2s. Bound X first, not a.
    candidates=[]
    min_below_one=min(1-u/2 for u in t)
    eps=F(1,1024)
    assert min_below_one>eps
    assert F(25,16)/(1-eps)<2
    for X in range(1,N+1):
        if R[X]!=2 or t[X]<=anchor:continue
        ws=[w for w in range(1,X) if y[w]+y[X-w]==y[X]]
        eligible=[w for w in ws if t[w]/(1-eps)>=anchor]
        assert eligible==[1]
        candidates.append(dict(X=X,Y=y[X],norm=str(t[X]),splits=ws,anchor_eligible=eligible))
    assert [r['X'] for r in candidates]==list(range(2,30,3))
    # For m>=10 (a=4m+2>=42), half normalization lies between
    # 1-eps and 1+eps+eps^2/2. Hence target interval for W=1.
    low=F(5,4)/(1+eps+eps*eps/2)
    high=F(5,4)/(1-eps)
    for p in (19,31,79,127):
        assert prime(p) and anchor*F(p+1,p)>high
    # Every other pure leaf has odd h>=13, and the only possible
    # mixed leaf has t=1 and even h>=8. Check the finite small exceptions.
    assert 2**9-1==7*73 and 2**11-1==23*89
    assert 5*2**6-1==11*29
    assert 2*103-1==5*41
    assert 2**3*103-1==823
    assert 2*103*7-1>823
    assert 4*5*103-1>823
    pure_tail=F(3072,3071)
    # sum_{h odd >=13} 2^(1-h)=1/3072.
    assert F(1,2**12)/(1-F(1,4))==F(1,3072)
    cap=anchor*F(824,822)*pure_tail*F(1280,1278)
    assert cap<low
    assert cap==F(335544320,268844553)
    assert low-cap==F(384892928000,564358754502153)
    # The branch 3 in D2 + R2=2 has only X20 after prior X>=20.
    assert t[19]**2<F(4,3)
    three_binary=[X for X in range(20,N+1) if R[X]==2 and t[X]>F(4,3)]
    assert three_binary==[20]
    # Odd e forces 103 somewhere (inherited certificate), 3 in D5.
    # Once 103 excluded from D2, both lie in D5, so T2<309/256.
    assert 2/(F(4,3)*anchor)==F(309,256)
    assert all(R[X]!=2 or t[X]>=F(309,256) for X in range(20,35))
    assert R[35]==2 and t[35]<F(309,256)
    small=[]
    for a in range(2,39,4):
        A=source(a,True); B=source(a,False)
        assert A['valid']==B['valid']
        if A['valid']:
            assert A==B and 103 not in A['vertices']
        small.append(A)
    assert [r['a'] for r in small if r['valid']]==[2,6,10,18,22]
    print(json.dumps(dict(status='ANCHOR103_CAP_EXACT_CONTROLS_ACCEPTED',
        partitions_tested=checks,dp_checked_through=N,
        min_below_one=str(min_below_one),max_normalized_half_upper=str(F(25,16)/(1-eps)),
        candidate_splits=candidates,low=str(low),high=str(high),cap=str(cap),gap=str(low-cap),
        conditional_a_cap=38,small_binary_sources=small,three_in_binary_R2_eq_2=three_binary,
        odd_e_R2_eq_2_min_X_necessary=35,original_H2_proved=False),indent=2,sort_keys=True))

if __name__=='__main__': main()
