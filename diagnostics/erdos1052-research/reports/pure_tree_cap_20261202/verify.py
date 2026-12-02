#!/usr/bin/env python3
"""Independent verifier of finite closed supersets of possible pure prime trees.
Checks exact rejection witnesses and closure by direct finite set tests.
Does not import audit.py or need sympy. No claim that survivors are prime.
"""
from functools import lru_cache
from itertools import product, combinations
from math import prod
from pathlib import Path
from collections import Counter
import json


def parts(items):
    """Unordered set partitions, by inserting each item into a block."""
    if not items:
        yield ()
        return
    x,*tail=items
    for rest in parts(tail):
        yield (x,)+rest
        for j in range(len(rest)):
            yield rest[:j]+(rest[j]|x,)+rest[j+1:]


def forbidden(p):
    return p in (3,79,157,313) or p%3!=1 or p%5 in (0,4) or p%2==0


def check_witness(p,rec):
    kind,b=rec
    if kind=='size':return p<=1
    if kind=='residue':return p>1 and forbidden(p)
    if kind=='factor':return 1<b<p and p%b==0
    if kind=='mr':
        if not p>2 or p%2==0 or b%p==0:return False
        m=p-1;j=0
        while m%2==0:m//=2;j+=1
        # For a prime p, this set of modular exponentiations must
        # include -1, unless the first modular power equals 1.
        return pow(b,m,p)!=1 and all(pow(b,m*(1<<i),p)!=p-1 for i in range(j))
    return False


def root_necessary(p):
    # For prime p: if p divides 5^(4u)+1, u odd, ord_p(5)
    # has 2-part 8. The order of 5^oddpart(p-1) is then 8.
    if p%8!=1:return False
    odd=p-1
    while odd%2==0:odd//=2
    return pow(5,4*odd,p)==p-1


def verify(row):
    H=row['H']; unary=row['unary']; hs=tuple(row['hs']);leaves=tuple(row['leaves'])
    assert hs==tuple(range(1,H+1,4 if unary else 2))
    R={int(p):rec for p,rec in row['rejects'].items()}
    counts=Counter(rec[0] for rec in R.values())
    for p,rec in R.items():assert check_witness(p,rec),(p,rec)
    L={int(m):set(S) for m,S in row['closed'].items()}
    masks={m for m in range(1,1<<len(leaves)) if not unary or m.bit_count()==1}
    assert set(L)==masks and len(set(leaves))==len(leaves)
    assert not (set().union(*L.values())&R.keys())
    for p in leaves:assert p>1 and not forbidden(p)
    # The leaf list is an exhaustive superset, without a prime oracle.
    assert set(leaves)<=set((1<<h)-1 for h in hs)
    for h in hs:
        p=(1<<h)-1
        assert p in leaves or p in R
    checks=0
    for m,S in L.items():
        for p in S:assert p>1 and not forbidden(p)
        if m.bit_count()==1:assert leaves[m.bit_length()-1] in S
        # Every unary parent has either a retained candidate or a proof
        # that it cannot be a genuine prime label of this pure tree.
        for q in S:
            for h in hs:
                p=(q<<h)-1;checks+=1
                assert p in S or p in R,(H,m,p)
        # Every branching tree merges proper, disjoint subsets of leaves.
        if m.bit_count()>1:
            assert not unary
            bits=[1<<j for j in range(len(leaves)) if m>>j&1]
            for part in parts(bits):
                if len(part)<2:continue
                for kids in product(*(L[b] for b in part)):
                    for h in hs:
                        p=prod(kids)*(1<<h)-1;checks+=1
                        assert p in S or p in R,(H,m,p)
    parents={m:{p for p in S if root_necessary(p)} for m,S in L.items()}
    assert parents=={int(m):set(S) for m,S in row['root_candidates'].items()}
    # Independent cap: all partitions of all subsets, including empty.
    mx=1;used=0
    for m in range(1,1<<len(leaves)):
        bits=[1<<j for j in range(len(leaves)) if m>>j&1]
        for part in parts(bits):
            if any(not parents.get(b) for b in part):continue
            used+=1;mx=max(mx,prod(max(parents[b]) for b in part))
    assert mx==row['product_cap']
    emax=row['emax'];assert emax%8==4 and (5**emax+1)//626<=mx<(5**(emax+8)+1)//626
    assert emax<41
    assert sum(map(len,L.values()))==row['candidate_states']
    assert len(R)==row['witness_count']
    return {'H':H,'unary':unary,'closure_checks':checks,'retained_states':sum(map(len,L.values())),'witnesses':dict(sorted(counts.items())),'feasible_partitions':used,'product_cap':mx,'emax':emax,'status':'CERTIFIED_CLOSED_SUPERSET'}


def main():
    data=json.loads(Path(__file__).with_name('certificate.json').read_text())
    assert [(d['H'],d['unary']) for d in data]==[(11,False),(193,True)]
    print(json.dumps({'status':'ALL_PURE_TREE_UPPER_BOUND_CERTIFICATES_ACCEPTED','cases':[verify(row) for row in data]},indent=2,sort_keys=True))
if __name__=='__main__':main()
