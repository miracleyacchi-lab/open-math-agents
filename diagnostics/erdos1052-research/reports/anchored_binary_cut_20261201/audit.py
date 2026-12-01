"""Exact regressions, not a proof by enumeration of the universal theorem."""
from collections import Counter
from math import prod
import json
import random


def valuation(n, b):
    assert n > 0
    h = 0
    while n % b == 0:
        n //= b
        h += 1
    return h


def factor(n):
    out = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] += 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] += 1
    return out


def forest(source):
    """Strict descending, squarefree ordinary supply; no probabilistic primality."""
    fac = factor(source)
    w = fac.pop(5, 0)
    fac.pop(2, 0)
    if any(k != 1 for k in fac.values()):
        return None
    roots = list(fac)
    nodes = {}
    stack = roots[:]
    while stack:
        p = stack.pop()
        if p in nodes or p < 3 or p in (2, 5):
            return None
        f = factor(p+1)
        h, t = f.pop(2, 0), f.pop(5, 0)
        if h < 1 or any(k != 1 for k in f.values()):
            return None
        children = tuple(sorted(f))
        if any(q >= p for q in children):
            return None
        assert p+1 == 2**h*5**t*prod(children)
        nodes[p] = (h,t,children)
        stack.extend(children)
    return w, roots, nodes


def eval_rec(roots, nodes, T):
    visible = set()
    def val(p):
        h,t,children = nodes[p]
        if h >= T:
            return -1
        visible.add(p)
        return 2**h*5**t*prod(val(q) for q in children)-1
    return prod(val(p) for p in roots), visible


def eval_iter(roots,nodes,T):
    """Independent full bottom-up computation and visibility traversal."""
    vals = {}
    # All real and synthetic labels are strictly ordered by construction.
    for p in sorted(nodes):
        h,t,children = nodes[p]
        vals[p] = -1 if h >= T else 2**h*5**t*prod(vals[q] for q in children)-1
    visible = set()
    pending = list(roots)
    while pending:
        p = pending.pop()
        h,t,children = nodes[p]
        if h < T:
            visible.add(p)
            pending.extend(children)
    return prod(vals[p] for p in roots),visible


def check_real(a,e=None):
    data = forest(2**a+1)
    if data is None:
        return None
    w,roots,nodes = data
    assert 5**w*prod(roots)==2**a+1
    N = len(nodes)
    S = sum(h for h,t,c in nodes.values())
    X = w+sum(t for h,t,c in nodes.values())
    Y = a-S
    if w==0:
        if a%2:
            assert 3 in roots
        else:
            assert all(nodes[p][0]==1 for p in roots)
            assert any(3 in nodes[p][2] for p in roots)
        assert nodes[3]==(2,0,())
    cuts = 0
    for T in range(1,a+1):
        z,A = eval_rec(roots,nodes,T)
        assert (z,A)==eval_iter(roots,nodes,T)
        assert (5**w*z-1) % 2**T == 0
        if T>=3:
            assert 5**w*z != 1
        bound=prod(2**nodes[p][0]*5**nodes[p][1]+1 for p in A)
        assert abs(z)<=bound
        cuts+=1
    # A source-only control is globally transfer-compatible if these
    # necessary inequalities hold, not necessarily an actual full balance.
    compatible = X>0 and Y>=0 and 2**Y<5**X<2**(Y+1)
    counts=Counter(h for h,t,c in nodes.values())
    if compatible:
        k=s=0
        for h,m in sorted(counts.items()):
            assert h<=Y+1+s+k
            s+=m*h;k+=m
        assert a+N+2<=(Y+2)*prod(m+1 for m in counts.values())<=(Y+2)*2**N
    if e is not None:
        w5,rs5,ns5=forest(5**e+1)
        assert w5==0 and not (set(nodes)&set(ns5))
        assert sum(h for h,t,c in ns5.values())==Y
        assert X+sum(t for h,t,c in ns5.values())==e
        P=set(nodes)|set(ns5)
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        assert compatible
    return dict(a=a,e=e,w=w,N=N,X=X,Y=Y,cuts=cuts,compatible=compatible,group_product=prod(m+1 for m in counts.values()))


def synthetic_anchor_tests():
    """Labelled integer forests: only arithmetic tested; many labels not primes."""
    rng=random.Random(105220261201)
    counts=Counter()
    for case in range(4000):
        # Node IDs 0,1,... are NOT prime labels. Node 0 represents 3.
        nodes={0:(2,0,())}
        roots=[0]
        for j in range(1,rng.randrange(3,22)):
            children=tuple(p for p in roots if rng.randrange(3)==0)
            roots=[p for p in roots if p not in children]
            # Preserve the 3 anchor, either as a root or direct child
            # of a root of multiplier 2. No ancestors of that root added.
            if case%2==0 and 0 in children:
                children=tuple(p for p in children if p!=0);roots.append(0)
            h,t=rng.randrange(1,9),rng.randrange(3)
            if not children and h==1 and t==0: h=2
            nodes[j]=(h,t,children);roots.append(j)
        # Reattach 3 as a direct child of a new root; if the random process
        # consumed 0, use the root-anchor variant built from case-even logic.
        # To guarantee the premise, make a fresh dedicated node instead.
        anchor=max(nodes)+1
        nodes[anchor]=(2,0,())
        if case%2:
            nodes[anchor+1]=(1,0,(anchor,));roots.append(anchor+1)
        else: roots.append(anchor)
        for T in range(3,10):
            z,A=eval_rec(roots,nodes,T)
            assert (z,A)==eval_iter(roots,nodes,T)
            assert abs(z)>=3 and z!=1
            counts['anchor_cuts']+=1
    return dict(counts)


def recurrence_tests():
    rng=random.Random(202612011052)
    total=0; strict=0
    for _ in range(10000):
        Y=rng.randrange(2,100)
        # Construct any increasing distinct admissible h and multiplicities.
        S=K=0;old=0;multiplicities=[]
        for __ in range(rng.randrange(1,9)):
            h=rng.randrange(old+1,Y+S+K+2)
            m=rng.randrange(1,9)
            S+=h*m;K+=m;old=h;multiplicities.append(m)
            assert S+K+Y+2<=(Y+2)*prod(v+1 for v in multiplicities)
        a=Y+S
        b=(Y+2)*prod(v+1 for v in multiplicities)
        assert a+K+2<=b<=(Y+2)*2**K
        strict+= b<(Y+2)*2**K
        total+=1
    return dict(group_recurrences=total,strict_improvements=strict)


if __name__=='__main__':
    rows=[row for a in range(1,33) if (row:=check_real(a)) is not None]
    controls=[check_real(a,e) for a,e in [(2,1),(6,1),(18,4)]]
    print(json.dumps(dict(status='ANCHORED_BINARY_CUT_EXACT_CONTROLS_ACCEPTED',source_exponents_tested=32,unique_supply_sources=len(rows),source_only_cuts=sum(r['cuts'] for r in rows),transfer_compatible_sources=sum(r['compatible'] for r in rows),synthetic=synthetic_anchor_tests(),recurrence=recurrence_tests(),actual_balance_controls=controls),indent=2,sort_keys=True))
