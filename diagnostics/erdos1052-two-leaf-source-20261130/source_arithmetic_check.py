#!/usr/bin/env python3
"""Exact controls for the paper proof in source_arithmetic.md.

The finite range is not substituted for the universal proof. Polynomial
identities are checked coefficientwise; residue tables cover the stated
periods. Prime-source classification is independently replayed through120.
"""
from collections import Counter
from functools import lru_cache
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent

@lru_cache(None)
def factor(n):
    out=tuple((int(p),int(k)) for p,k in sp.factorint(n).items())
    assert prod(p**k for p,k in out)==n
    return out

@lru_cache(None)
def certified_prime(n):
    """Recursive complete Lucas certificates; factorint only finds factors."""
    if n<2:return False
    if n<=10000:
        return all(n%d for d in range(2,isqrt(n)+1))
    factors=factor(n-1)
    assert all(certified_prime(p) for p,k in factors)
    for g in range(2,1000):
        if pow(g,n-1,n)==1 and all(gcd(pow(g,(n-1)//p,n)-1,n)==1 for p,k in factors):
            return True
    raise ValueError(('No complete Lucas witness found',n))

def complete_source(a):
    source=factor((1<<a)+1)
    assert all(certified_prime(p) for p,k in source)
    roots=[p for p,k in source if p not in (2,5)]
    visits=Counter({p:k for p,k in source if p not in (2,5)})
    if any(k>1 for k in visits.values()):return None
    pending=list(roots)
    children={};charges={}
    while pending:
        p=pending.pop()
        f=dict(factor(p+1))
        assert all(certified_prime(q) for q in f)
        ordinary={q:k for q,k in f.items() if q not in (2,5)}
        for q,k in ordinary.items():
            visits[q]+=k
            if visits[q]>1:return None
            pending.append(q)
        children[p]=set(ordinary)
        charges[p]=(f.get(2,0),f.get(5,0))
    return {'a':a,'L':sum(not ch for ch in children.values()),
            'H':sum(h for h,t in charges.values()),
            'T':sum(t for h,t in charges.values()),'roots':sorted(roots)}

def ordinary_part(n):
    h=t=0
    while n%2==0:
        n//=2;h+=1
    while n%5==0:
        n//=5;t+=1
    return n,h,t

def main():
    z,y=sp.symbols('z y', integer=True)
    x=480*z+32
    Z=x*x+x
    q=230400*z*z+31200*z+1057
    r=115200*z*z+15600*z+529
    u=11520*z*z+1560*z+53
    v=5760*z*z+780*z+27
    identities=[
        q-(Z+1),2*r-(q+1),10*u-(r+1),2*v-(u+1),
        v-3*(1920*z*z+260*z+9),
        (y**4+y*y+1)-(y*y+y+1)*(y*y-y+1),
        (y**10-y**5+1)-(y*y-y+1)*(y**8+y**7-y**5-y**4-y**3+y+1),
    ]
    assert all(sp.Poly(sp.expand(f),z,y).is_zero for f in identities)
    assert pow(2,10,11)==1
    table={2:5,4:1,6:4,8:4}
    table_rows=[]
    for m_residue,j in table.items():
        xr=pow(2,m_residue,11)
        zr=xr*(xr-1)%11
        assert (zr+pow(2,j,11))%11==0
        table_rows.append({'m_mod10':m_residue,'x_mod11':xr,'Z_mod11':zr,'j':j})

    # Existing c≤2 source-collision certificate, with no probabilistic tests.
    assert [a for a in range(100) if (pow(2,a,125)+1)%125==0]==[50]
    assert all(sp.isprime(p) for p in (3,11,41,101))
    assert (pow(2,50,41)+1)%41==0
    assert (pow(2,50,101)+1)%101==0
    assert 42%3==0 and 102%3==0

    branch_controls=[]
    for m in range(3,401):
        x=1<<m;Z=x*x+x
        amin=2*x*x-2*x+1
        aplus=2*x*x+2*x+1
        assert amin*aplus==(1<<(4*m+2))+1
        g=amin if m%4 in (0,3) else aplus
        assert g%5 and ((amin if g==aplus else aplus)%5==0)
        assert amin>25
        if m%4==1:
            assert m>=5 and x%480==32
            nodes=[g,Z+1,(Z+2)//2,(Z+4)//20,(Z+24)//40]
            expected=[(1,0),(1,0),(1,1),(1,0)]
            for p,nxt,ht in zip(nodes,nodes[1:],expected):
                part,h,t=ordinary_part(p+1)
                assert (part,h,t)==(nxt,*ht)
            assert nodes[-1]%3==0 and nodes[-1]>3
            branch_controls.append({'m':m,'case':'plus_one','composite_candidate_depth':4,'divisor':3})
        elif m%4==2:
            yy=1<<(m//2)
            f1=yy*yy+yy+1;f2=yy*yy-yy+1
            assert g+1==2*f1*f2
            assert f1>1 and f2>1 and f1%2 and f2%2 and f1%5 and f2%5
            branch_controls.append({'m':m,'case':'plus_two','composite_candidate_depth':1})
        elif m%4==3:
            q=x*x-x+1
            assert g+1==2*q and q>3 and q%3==0 and q%5
            branch_controls.append({'m':m,'case':'minus_three','composite_candidate_depth':1,'divisor':3})
        else:
            Z=x*x-x
            if m%5==0:
                yy=1<<(m//5)
                f1=yy*yy-yy+1
                f2=yy**8+yy**7-yy**5-yy**4-yy**3+yy+1
                assert Z+1==f1*f2 and f1>1 and f2>1
                branch_controls.append({'m':m,'case':'minus_zero_factorization','composite_candidate_depth':1})
            else:
                j=table[m%10]
                assert j<=m-1
                nodes=[Z//(1<<k)+1 for k in range(j+1)]
                assert ordinary_part(g+1)==(nodes[0],1,0)
                for p,nxt in zip(nodes,nodes[1:]):
                    assert ordinary_part(p+1)==(nxt,1,0)
                assert nodes[-1]>11 and nodes[-1]%11==0
                branch_controls.append({'m':m,'case':'minus_zero_eleven','composite_candidate_depth':j+1,'divisor':11})

    # Same recursive Lucas method as the preceding source-completeness audit;
    # kept self-contained so this file can be replayed outside the workspace.
    controls=[]
    small=[]
    for a in range(1,121):
        row=complete_source(a)
        if row is None:continue
        controls.append({'a':a,'L':row['L'],'H':row['H'],'T':row['T'],'roots':row['roots']})
        if row['L']<=2:
            assert a in {1,2,6,10}
            small.append(a)
    assert small==[1,2,6,10]

    # The literal five-source components used to exclude the four small a.
    assert 5**2+1==2*13 and 13+1==2*7 and 7+1==2**3
    assert 5**4+1==2*313 and 313+1==2*157 and 157+1==2*79 and 79+1==2**4*5
    assert 1+3==4 and 1+1+4==6
    exact_small=[(2,1,{3}),(6,1,{3,7,13})]
    for a,e,P in exact_small:
        assert ((1<<a)+1)*(5**e+1)*prod(p+1 for p in P)==(1<<(a+1))*5**e*prod(P)
    result={
        'scope':'Exact controls for a mathematical universal proof; no finite search is claimed to prove the infinite range.',
        'polynomial_identities_checked':len(identities),
        'mod11_cover_table':table_rows,
        'branch_controls_parameter_range':[3,400],
        'branch_controls':branch_controls,
        'complete_source_scan_through':120,
        'collision_free_source_controls':controls,
        'two_leaf_exponents_in_scan':small,
        'paper_theorem':'Complete collision-free binary source with at most two leaves iff a in {1,2,6,10}.',
        'original_h2_proved':False,
        'universal_graph_theorem_lean_checked':False,
    }
    (ROOT/'source_arithmetic_check.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'ok':True,'polynomial_identities':len(identities),'mod11_rows':len(table_rows),
                      'branch_controls':len(branch_controls),'two_leaf_exponents':small,
                      'original_h2_proved':False},indent=2))

if __name__=='__main__':main()
