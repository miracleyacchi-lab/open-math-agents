#!/usr/bin/env python3
"""Independent verification of stored finite coverage and exact rational gaps.
No import of the generating code; Python standard library only.
"""
import sys, json, zipfile
from fractions import Fraction
from math import isqrt, prod
from itertools import product

def factor_trial(x):
    f=[]; i=2
    while i*i<=x:
        if x%i==0: f.append(i); x//=i
        else: i+=1
    if x>1: f.append(x)
    return f

def ordinary_children(p):
    return [q for q in factor_trial(p+1) if q not in (2,5)]

def isprime(p):
    return p>=2 and all(p%q for q in range(2,isqrt(p)+1))

def check_stop(b,H,stop):
    j=stop['j']; q=2**j*(b-1)+1
    assert j>=1 and q==stop['q']
    if stop['kind']=='missing_prefix': assert q<=H
    elif stop['kind']=='excluded_5': assert q==5
    else:
        assert stop['kind']=='composite'
        d=stop['divisor']; assert 1<d<q and q%d==0

def check_prefix(S,row,emin):
    H=row['H']; S=set(S); assert max(S,default=0)<=H
    children=[q for p in S for q in ordinary_children(p)]
    assert len(children)==len(set(children)) and set(children)<=S
    roots=sorted(S-set(children)); assert row['roots']==roots
    assert len(roots)==len(row['rays'])
    fs=[factor_trial(p+1) for p in S]
    u=sum(f.count(2) for f in fs); v=sum(f.count(5) for f in fs)
    f0=prod((Fraction(p+1,p) for p in S),start=Fraction(1))
    assert f0==Fraction(2**u*5**v,prod(roots))
    for b,rr in zip(roots,row['rays']):
        vs=rr['vertices']; assert vs[0]==b and len(vs)==rr['stop']['j']
        assert vs==[2**j*(b-1)+1 for j in range(len(vs))]
        check_stop(b,H,rr['stop'])
    viable=[]; total=0; maxF=Fraction(0)
    for lens in product(*(range(len(rr['vertices'])) for rr in row['rays'])):
        total+=1
        F=f0
        for rr,k in zip(row['rays'],lens):
            for q in rr['vertices'][1:k+1]: F*=Fraction(q+1,q)
        if F>=2: continue
        maxF=max(maxF,F)
        for b,hmin in ((2,max(1,u+sum(lens))),(5,max(emin,v))):
            # First strictly larger target via integer floor then multiplication.
            threshold=F/(2-F); h=hmin; z=b**h
            while z<=threshold: z*=b; h+=1
            viable.append(Fraction(2*z,z+1)-F)
    assert total==row['choices'] and len(viable)==2*row['viable']
    assert maxF==Fraction(row['max_prefix_ratio'])
    assert min(viable)==Fraction(row['gap'])
    m=row['m']; assert row['cutoff']==2**m>H
    assert Fraction(4*(m+1)**2+10,2**m)<min(viable)

r=json.load(open(sys.argv[1])); assert r['status']=='CRITICAL_RESOLUTION_EXACT_AUDIT_ACCEPTED'
certs={x['b']:x for x in r['generic_certificates']}; expected=set()
for b in range(3,100001,2):
    if b==5 or not isprime(b): continue
    ch=ordinary_children(b)
    if len(ch)!=len(set(ch)): continue
    if len(ch)==1 and b+1==2*ch[0]: continue
    expected.add(b)
assert set(certs)==expected and len(certs)==len(r['generic_certificates'])
for b,c in certs.items():
    check_stop(b,0,c['stop']); assert c['max_edges']==c['stop']['j']-1
    assert c['endpoint']==2**c['max_edges']*(b-1)+1
for row in r['generic_caps']:
    sub=[c for b,c in certs.items() if b<=row['bound']]
    assert len(sub)==row['count']
    assert max(c['max_edges'] for c in sub)==row['max_edges']
    assert max(c['endpoint'] for c in sub)==row['max_endpoint']
if sys.argv[2].endswith('.json'):
    inp=json.load(open(sys.argv[2])); S=set(inp['prefix']); ps=inp['remaining']
else:
    with zipfile.ZipFile(sys.argv[2]) as z:
        S=set(json.loads(z.read('prior_result.json'))['prefix'])
        ps=json.loads(z.read('fermat_result.json'))['remaining']
check_prefix(S,r['conditional_base'],41)
assert [x['extra'] for x in r['conditional_branches']]==ps
for row in r['conditional_branches']: check_prefix(S|{row['extra']},row,41)
P={3,7,11,13,19,37,79,109,157,313}
for row in r['controls']: check_prefix({p for p in P if p<=row['H']},row,1)
print('INDEPENDENT_CRITICAL_CERTIFICATES_ACCEPTED',len(certs),len(ps),len(r['controls']))
