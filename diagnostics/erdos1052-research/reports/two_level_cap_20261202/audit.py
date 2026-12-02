"""Exact finite checks for the two-level upper-bound reduction. Python 3.8+.
No probabilistic primality tests, no external packages.
Universal argument is in README.md; this is its finite arithmetic supplement.
"""
from math import isqrt
import json

def prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    return all(n % d for d in range(3, isqrt(n)+1, 2))

def factor(n):
    assert n >= 1
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

def check_factor(n, f):
    v = 1
    for p,k in f.items():
        assert prime(p) and k >= 1
        v *= p**k
    assert v == n

def seed(q):
    z = (1 << q) + 1
    if q == 3:
        assert z % 9 == 0
        return {'q':q, 'reason':'nine', 'witness':9}
    if q in (29,41):
        p = {29:59,41:83}[q]
        assert prime(p) and p % 3 == 2 and z % p == 0
        return {'q':q, 'reason':'repeated_three', 'witness':p}
    if q == 37:
        p,r = 1777,25781083
        assert p != r and prime(p) and prime(r) and z % p == z % r == 0
        assert (p+1)%7 == (r+1)%7 == 0
        return {'q':q, 'reason':'repeated_seven', 'witness':[p,r]}
    Q, rem = divmod(z,3)
    assert rem == 0 and Q>3 and prime(Q)
    assert (Q+1)%8 == 4 and (Q+1)%5 != 0
    return {'q':q, 'reason':'single_prime_packet_impossible', 'witness':Q}

def binary_closure(a):
    pending=[((1<<a)+1,'source')]
    supplied={}
    X=0
    fact=[]
    while pending:
        n,src = pending.pop()
        f=factor(n)
        check_factor(n,f)
        fact.append([src,n,f])
        X += f.get(5,0)
        for p,k in sorted(f.items()):
            if p in (2,5): continue
            if k>1 or p in supplied:
                return {'a':a,'status':'collision','p':p,'source':src,
                        'multiplicity':k,'earlier':supplied.get(p),'factorizations':fact}
            supplied[p]=src
            pending.append((p+1,p))
    return {'a':a,'status':'unique_supply','X':X,'P':sorted(supplied),
            'factorizations':fact}

def independent_closure(a):
    # Breadth-first distinct supplier count. Unlike the first implementation,
    # process the entire reachable closure even after a collision.
    queue=[(1<<a)+1]; used=set(); count={}; X=0; i=0
    while i<len(queue):
        n=queue[i]; i+=1
        fs=factor(n); check_factor(n,fs)
        X+=fs.get(5,0)
        for p,k in fs.items():
            if p in (2,5): continue
            count[p]=count.get(p,0)+k
            if p not in used:
                used.add(p);queue.append(p+1)
    return (all(v==1 for v in count.values()), X, sorted(used))

H=91; L=(H-1)//2
qs=[q for q in range(3,L+1,2) if prime(q)]
seeds=[seed(q) for q in qs]
rows=[binary_closure(a) for a in range(2,max(10,L)+1,4)]
for row in rows:
    good,x,ps=independent_closure(row['a'])
    assert good == (row['status']=='unique_supply')
    if good:
        assert x==row['X'] and ps==row['P'] and x<16
assert len(seeds)==13 and len(rows)==11
assert L==45 and L*L+1==2026 and L*L+1<2**20
# Exact parent dyadic exclusions imply v2(a)>=20 whenever 4|a.
excluded={2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32}
assert set(range(2,20)) <= excluded
print(json.dumps({'result':'TWO_LEVEL_CAP_FINITE_CERTIFICATES_ACCEPTED',
                  'H':H,'L':L,'general_cap':max(10,L*L+1),
                  'odd_seed_rows':seeds,'even_small_rows':rows,
                  'independent_closure_agreement':len(rows),
                  'valid_closures':[{k:r[k] for k in ('a','X','P')} for r in rows if r['status']=='unique_supply'],
                  'collision_count':sum(r['status']=='collision' for r in rows),
                  'dependency':'Published transfer_prefix_20261202 theorem X>=16, not rerun by this script; signed primitive half theorem and source-five cap are paper/formal prior inputs.'},ensure_ascii=False,sort_keys=True,indent=2))
