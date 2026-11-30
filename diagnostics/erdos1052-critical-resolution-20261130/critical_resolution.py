#!/usr/bin/env python3
"""Exact critical-prefix resolution. No conjectural primality tests.
Usage: python critical_resolution.py conditional_inputs.json
A possible ray may be overestimated, never underestimated.
"""
import json, sys, zipfile
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod


def primes_to(n):
    s = bytearray(b'\x01')*(n+1); s[:2] = b'\x00\x00'
    for p in range(2,isqrt(n)+1):
        if s[p]: s[p*p:n+1:p] = b'\x00'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]

PRIMES = primes_to(100000)


def factor(n):
    assert n > 0
    d=2; f={}
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d=3 if d==2 else d+2
    if n>1: f[n]=f.get(n,0)+1
    return f


def prefix(S):
    S=set(S); owned=set(); u=v=0; crit=set()
    for p in sorted(S):
        assert p not in (2,5) and factor(p)=={p:1}
        f=factor(p+1); h=f.pop(2,0); t=f.pop(5,0)
        assert h>=1
        if h!=1 or t!=0 or len(f)!=1: crit.add(p)
        u+=h; v+=t
        for q,k in f.items():
            assert k==1 and q in S and q not in owned
            owned.add(q)
    roots=sorted(S-owned); R=prod(roots); B=2**u*5**v
    assert Q(B,R)==prod((Q(p+1,p) for p in S),start=Q(1))
    return roots,u,v,crit


def order2(p):
    d=p-1
    for q in factor(d):
        while d%q==0 and pow(2,d//q,p)==1: d//=q
    assert pow(2,d,p)==1
    return d


def ray(b,H):
    """All possible lengths before the first certified obstruction.
    H is the cutoff of the *complete* prefix and b is one of its roots.
    H=0 disables the missing-prefix obstruction for the generic audit.
    """
    assert b>2 and b%2 and b!=5
    # Guaranteed stop: b divides q_ord_b(2), or a child prime divides q_(ord_r(2)-1).
    cap,div=order2(b),b
    for r in factor(b+1):
        if r==2: continue
        d=order2(r)-1
        if d<cap: cap,div=d,r
    assert cap>=1
    seq=[b]
    for j in range(1,cap+1):
        q=2*seq[-1]-1
        assert q==2**j*(b-1)+1
        if q<=H: return seq,dict(j=j,kind='missing_prefix',q=q)
        if q==5: return seq,dict(j=j,kind='excluded_5',q=q)
        for r in PRIMES:
            if r*r>q: break
            if q%r==0: return seq,dict(j=j,kind='composite',q=q,divisor=r)
        if j==cap:
            assert 1<div<q and q%div==0
            return seq,dict(j=j,kind='composite',q=q,divisor=div)
        # Passing the finite sieve is NOT asserted to imply primality.
        seq.append(q)
    raise AssertionError('guaranteed stop missing')


def discrete_gap(B,R,b,hmin):
    """Minimum STRICT positive gap to 2*b^h/(b^h+1), h>=hmin."""
    d=2*R-B; assert B>0 and d>0 and hmin>=1
    h=hmin; z=b**h
    while d*z<=B: h+=1; z*=b
    assert d*z>B and (h==hmin or d*(z//b)<=B)
    return Q(d*z-B,R*(z+1)),h


def resolve(S,H,emin=1):
    roots,u,v,crit=prefix(S); assert all(p<=H for p in S)
    rays=[ray(b,H) for b in roots]
    choices=prod(len(seq) for seq,_ in rays)
    delta=None; viable=0; skipped=0; maxF=Q(0); minw=None
    for js in product(*(range(len(seq)) for seq,_ in rays)):
        U=u+sum(js); B=2**U*5**v
        R=prod(seq[j] for (seq,_),j in zip(rays,js))
        if B>=2*R: skipped+=1; continue
        viable+=1; maxF=max(maxF,Q(B,R))
        for b,hmin in ((2,max(1,U)),(5,max(emin,v))):
            g,h=discrete_gap(B,R,b,hmin)
            if delta is None or g<delta: delta=g; minw=(list(js),b,h)
    assert delta is not None and viable+skipped==choices
    m=max(1,H.bit_length(),max((seq[-1] for seq,_ in rays),default=1).bit_length())
    while Q(4*(m+1)**2+10,2**m)>=delta: m+=1
    # If max(a,e)>=m, a critical vertex MUST occur in (H,2^m].
    assert Q(4*(m+1)**2+10,2**m)<delta
    return dict(H=H,vertices=len(S),roots=roots,critical=len(crit),
        choices=choices,viable=viable,impossible_abundancy=skipped,
        pure_cap=max([H]+[seq[-1] for seq,_ in rays]),
        m=m,cutoff=2**m,gap=str(delta),gap_witness=minw,
        max_prefix_ratio=str(maxF),rays=[dict(vertices=seq,stop=stop) for seq,stop in rays])


def audit_ray_caps():
    rows=[]; certificates=[]
    for b in PRIMES:
        if b in (2,5): continue
        f=factor(b+1); h=f.pop(2,0); t=f.pop(5,0)
        if any(k!=1 for k in f.values()): continue # impossible in actual forest
        if h==1 and t==0 and len(f)==1: continue # not critical
        seq,w=ray(b,0)
        j=w['j']; assert j==len(seq)
        if w['kind']=='composite': assert 1<w['divisor']<w['q'] and w['q']%w['divisor']==0
        else: assert w['kind']=='excluded_5' and w['q']==5
        assert len(seq)-1<=(b+1)//4
        if t: assert len(seq)-1<=2
        if not f and not t: assert len(seq)-1<=h-1
        certificates.append(dict(b=b,max_edges=j-1,endpoint=seq[-1],stop=w))
    for H in (100,1000,10000,100000):
        c=[x for x in certificates if x['b']<=H]
        winner=max(c,key=lambda x:x['endpoint'])
        rows.append(dict(bound=H,count=len(c),max_edges=max(x['max_edges'] for x in c),
                         max_endpoint=winner['endpoint'],winner=winner))
    return rows,certificates


def main():
    # Exact discrete minima, checked against direct enumeration of later powers.
    checks=0
    for R in range(1,80):
        for B in range(1,2*R):
            for b in (2,5):
                for h0 in (1,3,7):
                    g,h=discrete_gap(B,R,b,h0)
                    assert g>0
                    for k in range(h,h+4): assert Q(2*b**k,b**k+1)-Q(B,R)>=g
                    checks+=1
    P={3,7,11,13,19,37,79,109,157,313}; a,e=18,4
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    fullcrit=prefix(P)[3]; controls=[]
    for H in (2,3,7,10,20,40,80,100,160,320,1000):
        S={p for p in P if p<=H}; r=resolve(S,H)
        if max(a,e)>=r['m']: assert any(H<p<=r['cutoff'] for p in fullcrit)
        # If no critical intervenes, every actual prefix extension is covered by the ray list.
        U=min(r['cutoff'],max(P))
        if not any(H<p<=U for p in fullcrit):
            allowed=S|{p for row in r['rays'] for p in row['vertices']}
            assert {p for p in P if p<=U}<=allowed
        controls.append(r)
    if sys.argv[1].endswith('.json'):
        inp=json.load(open(sys.argv[1])); S=set(inp['prefix']); remaining=inp['remaining']
    else:
        with zipfile.ZipFile(sys.argv[1]) as z:
            S=set(json.loads(z.read('prior_result.json'))['prefix'])
            remaining=json.loads(z.read('fermat_result.json'))['remaining']
    assert len(S)==68 and len(set(remaining))==69
    base=resolve(S,227903678,41)
    branches=[dict(extra=p,**resolve(S|{p},p,41)) for p in remaining]
    caps,certificates=audit_ray_caps()
    print(json.dumps(dict(status='CRITICAL_RESOLUTION_EXACT_AUDIT_ACCEPTED',
        discrete_gap_cases=checks,control_cases=len(controls),generic_caps=caps,
        generic_certificates=certificates,controls=controls,
        conditional_base=base,conditional_branches=branches,
        new_closed_branches=0),indent=2))

if __name__=='__main__': main()
