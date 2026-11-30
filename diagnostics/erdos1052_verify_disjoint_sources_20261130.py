"""Run after the disjoint frontier calculation has generated result.json beside this script."""
import json
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
J=json.loads(Path(__file__).with_name('result.json').read_text())
S=set(J['prefix']);front=set(J['frontier']);R=J['R'];L=J['lower_cutoff']

def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def factors(n):
    out=[];d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:out.append(n)
    return out

def order(b,q):
    assert prime(q)
    d=q-1
    for l in factors(d):
        while d%l==0 and pow(b,d//l,q)==1:d//=l
    assert pow(b,d,q)==1 and all(pow(b,d//l,q)!=1 for l in factors(d))
    return d

owned={3}|{q for q in S for p in S if (p+1)%q==0}
assert S-owned==front and 7 in owned and 13 in owned
obstructions=[]
for q in sorted(front):
    for b in (2,5):
        o=order(b,q);mod,res=(8,4) if b==2 else (4,2)
        if o%mod!=res:obstructions.append([q,b,o,'order_layer']);continue
        d=o//2
        w=next(w for w in (7,13,23,29) if pow(b,d,w)==w-1)
        assert prime(w) and (w in owned or w%3==2)
        obstructions.append([q,b,o,'collision' if w in owned else 'bad_prime',w])
assert len(obstructions)==52
assert 2*prod(sorted(front)[:3])-1>R
independent=set()
for k in range(3):
    for Q in combinations(sorted(front),k):
        d=prod(Q);a=2*d;u=1
        while a-1<=R:
            p=a;v=0
            while p-1<=R:
                if p-1>L and (u+v)%2 and prime(p-1):independent.add(p-1)
                p*=5;v+=1
            a*=2;u+=1
assert independent=={b['p'] for b in J['branches']}
assert F(J['upper'])<F(199999999993,100000000000)<2
print(json.dumps(dict(root_obstructions=obstructions,independent_candidates=len(independent),all_match=True),indent=2))
