#!/usr/bin/env python3
"""Finite controls for binary-source compression; not a global theorem."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys
import sympy

@lru_cache(None)
def fac(n):
    return tuple((int(q), int(c)) for q,c in sympy.factorint(n).items())

@lru_cache(None)
def certified_prime(n):
    if n < 2:
        return False
    if n <= 10000:
        return all(n % d for d in range(2, isqrt(n)+1))
    factors = fac(n-1)
    assert prod(q**c for q,c in factors) == n-1
    assert all(certified_prime(q) for q,c in factors)
    for g in range(2,1000):
        if pow(g,n-1,n)==1 and all(gcd(pow(g,(n-1)//q,n)-1,n)==1 for q,c in factors):
            return True
    raise ValueError(('No Lucas witness found',n))

def closure(a):
    source=(1<<a)+1
    f=fac(source)
    assert prod(q**c for q,c in f)==source
    assert all(certified_prime(q) for q,c in f)
    counts=Counter()
    children={}
    charges={}
    roots=[]
    tau=0
    pending=[]
    for q,c in f:
        if q==5:
            tau=c
        else:
            counts[q]+=c
            roots.append(q)
            pending.append(q)
    if any(c>1 for c in counts.values()):
        return None
    while pending:
        q=pending.pop()
        fq=dict(fac(q+1))
        assert prod(p**c for p,c in fq.items())==q+1
        assert all(certified_prime(p) for p in fq)
        ch={p:c for p,c in fq.items() if p not in (2,5)}
        for p,c in ch.items():
            counts[p]+=c
            if counts[p]>1:
                return None
            pending.append(p)
        children[q]=sorted(ch)
        charges[q]=[fq.get(2,0),fq.get(5,0)]
    assert all(certified_prime(p) for p in counts)
    H=sum(h for h,t in charges.values())
    T=sum(t for h,t in charges.values())
    W=H+2*T
    W3=H+3*T
    leaves=sorted(p for p,ch in children.items() if not ch)
    F=prod((Fraction(p+1,p) for p in counts),start=Fraction(1))
    assert F==Fraction((1<<H)*5**(T+tau),source)
    return dict(a=a,tau=tau,H=H,T=T,W=W,W3=W3,L=len(leaves),N=len(counts),roots=sorted(roots),leaves=leaves,vertices=sorted(counts),children=children,charges=charges,F=[F.numerator,F.denominator],budget=W<=a,max_h=max((h for h,t in charges.values()),default=0),max_t=max((t for h,t in charges.values()),default=0))

def path_controls(row):
    if not row['budget']:
        return []
    parent={c:p for p,cs in row['children'].items() for c in cs}
    controls=[]
    for leaf in row['leaves']:
        path=[leaf]
        while path[-1] in parent:
            path.append(parent[path[-1]])
        K,B,S=1,0,1
        for child,ancestor in zip(path,path[1:]):
            A=(ancestor+1)//child
            assert A*child==ancestor+1 and A%2==0
            K,B=A*K,A*B+1
            S*=prod(c for c in row['children'][ancestor] if c!=child)
        g=path[-1]
        H=sum(row['charges'][p][0] for p in path)
        T=sum(row['charges'][p][1] for p in path)
        D=K+B
        R=prod(r for r in row['roots'] if r!=g)
        C=5**row['tau']*R
        assert g==K*leaf-B==(1<<H)*5**T*S-D
        assert C*g==(1<<row['a'])+1
        assert (C*D+1)%(1<<H)==0
        J=(C*D+1)//(1<<H)
        assert 5**(row['tau']+T)*R*S-(1<<(row['a']-H))==J
        controls.append(dict(path=path,g=g,H=H,T=T,S=S,K=K,B=B,D=D,R=R,C=C,J=J))
    return controls

def frontier_control(row):
    """Retain every frontier branch; expand the largest current prime."""
    if not row['budget']:
        return []
    Q=set(row['roots'])
    x,H,D=row['tau'],0,1
    processed=set()
    records=[dict(processed_prime=None,frontier=sorted(Q),x=x,H=H,D=D)]
    assert 5**x*prod(Q)==(1<<(row['a']-H))+D
    assert len(Q)<=row['L']
    while Q:
        p=max(Q)
        h,t=row['charges'][p]
        assert 1<=h<=row['a']-H
        R=5**x*prod(Q-{p})
        ch=set(row['children'][p])
        assert not ch & ((Q-{p})|processed)
        assert (D+R)%(1<<h)==0
        D=(D+R)//(1<<h)
        x+=t
        H+=h
        Q=(Q-{p})|ch
        processed.add(p)
        assert D>0
        assert 5**x*prod(Q)==(1<<(row['a']-H))+D
        assert len(Q)<=row['L']
        records.append(dict(processed_prime=p,frontier=sorted(Q),x=x,H=H,D=D,R=R,h=h,t=t))
    assert processed==set(row['vertices'])
    assert (H,x)==(row['H'],row['tau']+row['T'])
    assert D==5**x-(1<<(row['a']-H))
    return records

def two_source_deficit_control(a,e,P):
    """One exact solution; all ordinary roots and branches remain explicit."""
    P=set(P)
    f2=dict(fac((1<<a)+1))
    f5=dict(fac(5**e+1))
    c=f2.get(5,0)
    roots2={q for q in f2 if q not in (2,5)}
    roots5={q for q in f5 if q not in (2,5)}
    assert not roots2 & roots5
    counts=Counter({q:f2.get(q,0)+f5.get(q,0) for q in roots2|roots5})
    children={}
    charges={}
    for p in P:
        assert certified_prime(p) and p not in (2,5)
        f=dict(fac(p+1))
        assert prod(q**n for q,n in f.items())==p+1
        assert all(certified_prime(q) for q in f)
        children[p]={q for q in f if q not in (2,5)}
        assert children[p]<=P
        counts.update({q:n for q,n in f.items() if q not in (2,5)})
        charges[p]=(f.get(2,0),f.get(5,0))
    assert counts==Counter({p:1 for p in P})
    assert sum(h for h,t in charges.values())==a
    assert sum(t for h,t in charges.values())==e-c
    lhs=((1<<a)+1)*(5**e+1)*prod(p+1 for p in P)
    rhs=(1<<(a+1))*5**e*prod(P)
    assert lhs==rhs
    Q=roots2|roots5
    A,E=a,e-c
    delta=(1<<A)*5**E-prod(Q)
    processed=set()
    leaves={p for p,ch in children.items() if not ch}
    records=[dict(processed_prime=None,frontier=sorted(Q),A=A,E=E,delta=delta)]
    assert delta>0 and len(Q)<=len(leaves)
    while Q:
        p=max(Q)
        h,t=charges[p]
        M=(1<<h)*5**t
        R=prod(Q-{p})
        assert h<=A and t<=E
        assert not children[p] & ((Q-{p})|processed)
        assert delta>=R and (delta-R)%M==0
        next_delta=(delta-R)//M
        assert delta==M*next_delta+R
        A-=h
        E-=t
        Q=(Q-{p})|children[p]
        processed.add(p)
        delta=next_delta
        assert delta==(1<<A)*5**E-prod(Q)
        assert (delta>0) if Q else (delta==0)
        assert len(Q)<=len(leaves)
        records.append(dict(processed_prime=p,frontier=sorted(Q),A=A,E=E,delta=delta,R=R,M=M,h=h,t=t,w=h+2*t))
    assert processed==P and (A,E,delta)==(0,0,0)
    return dict(a=a,e=e,c=c,P=sorted(P),roots2=sorted(roots2),roots5=sorted(roots5),L=len(leaves),W=a+2*(e-c),equality=lhs,trace=records)

def main():
    maximum=int(sys.argv[1]) if len(sys.argv)>1 else 120
    rows=[]
    for a in range(1,maximum+1):
        row=closure(a)
        if row:
            rows.append(row)
            print('ADMISSIBLE',a,'H',row['H'],'T',row['T'],'L',row['L'],'N',row['N'],'budget',row['budget'],flush=True)
    for row in rows:
        row['path_controls']=path_controls(row)
        row['frontier_controls']=frontier_control(row)
        if row['budget']:
            assert row['a']<=row['W3']+4
            assert 2*row['W3']<=3*row['a']
            assert row['W']<=row['W3'] and 2*row['W3']<=3*row['W']
    exact_controls=[two_source_deficit_control(a,e,P) for a,e,P in (
        (2,1,{3}),
        (6,1,{3,7,13}),
        (18,4,{3,7,11,13,19,37,79,109,157,313}),
    )]
    result={'maximum_a':maximum,'collision_free_binary_closures':rows,'pass_budget':[r['a'] for r in rows if r['budget']],'two_source_deficit_controls':exact_controls}
    path=Path(__file__).with_name('source_completeness_probe_results.json')
    path.write_text(json.dumps(result,indent=2)+'\n')
    two_path=Path(__file__).with_name('two_source_deficit_checks.json')
    two_path.write_text(json.dumps(exact_controls,indent=2)+'\n')
    print('Saved',path,flush=True)

if __name__=='__main__':main()
