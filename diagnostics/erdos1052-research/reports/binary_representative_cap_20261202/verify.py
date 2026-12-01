"""Independent sieve/parent-to-child controls for the representative cap."""
import json, random
from collections import Counter
from math import isqrt, prod

LIMIT=50000
SPF=list(range(LIMIT+2))
for p in range(2,isqrt(LIMIT+1)+1):
    if SPF[p]==p:
        for q in range(p*p,LIMIT+2,p):
            if SPF[q]==q: SPF[q]=p

def factors(n):
    out=Counter()
    while n>1:
        p=SPF[n];out[p]+=1;n//=p
    return out

def make_tree(p):
    pending=[p];labels=set();out={}
    while pending:
        r=pending.pop(0)
        if r in labels:return None
        labels.add(r);f=factors(r+1)
        h=f.pop(2,0);t=f.pop(5,0)
        if max(f.values(),default=1)>1:return None
        out[r]=(h,t,frozenset(f));pending.extend(f)
    return out

def verify(ns,h1,h3):
    parent={}
    for p,(h,t,cs) in ns.items():
        assert SPF[p]==p and p not in (2,5) and p+1==2**h*5**t*prod(cs)
        for q in cs:
            assert q not in parent and q<p and q in ns;parent[q]=p
    # Check leaves directly by listing the only possible uncharged good leaves.
    X=sum(t for h,t,cs in ns.values())
    B=sum(t==0 and len(cs)<=1 and h%2 and h not in (h1,h3) for h,t,cs in ns.values())
    Q=X+B
    L=sum(not cs for h,t,cs in ns.values())
    A=set()
    for p,(h,t,cs) in ns.items():
        if len(cs)!=1 or t or h%2 and h not in (h1,h3):A.add(p)
        if p==3 or p%3==2:
            A.add(p)
            if p in parent:A.add(parent[p])
    assert L<=Q+3 and len(A)<=3*Q+10
    good=set(ns)-A
    tops=[p for p in good if parent.get(p) not in good]
    visited=set();crit=set(A);changes=0
    for p in tops:
        # Descend rather than ascend; in either direction the number of
        # multiplier changes must be the same.
        word=[]
        while p in good:
            assert p not in visited;visited.add(p)
            h,t,cs=ns[p];q,=cs;word.append(h)
            assert h in (h1,h3) and t==0 and p%3==q%3==1
            if q not in good or h!=ns[q][0]:crit.add(p)
            p=q
        c=sum(a!=b for a,b in zip(word,word[1:]));assert c<=4;changes+=c
    assert visited==good and len(tops)<=len(A) and len(crit)<=18*Q+60
    # Every noncritical vertex obeys the exact same multiplier as its child.
    for p in set(ns)-crit:
        h,t,cs=ns[p];q,=cs;assert q in good and ns[q][0]==h and t==0
    return len(ns),len(tops),changes

def main():
    trees=[];counts=Counter()
    for p in range(3,LIMIT,2):
        if p==5 or SPF[p]!=p:continue
        t=make_tree(p);counts['root_attempts']+=1
        if t is not None:trees.append(t)
    counts['valid_root_trees']=len(trees)
    for ns in trees:
        for h1,h3 in ((1,3),(5,7),(13,11),(101,103)):
            v,c,j=verify(ns,h1,h3);counts['single_tree_controls']+=1;counts['vertices']+=v;counts['good_segments']+=c;counts['changes']+=j
    rng=random.Random(20261202)
    for _ in range(2000):
        ns={}
        for t in rng.sample(trees,8):
            if not set(t)&set(ns):ns.update(t)
        v,c,j=verify(ns,rng.choice((1,5,9,101)),rng.choice((3,7,11,103)))
        counts['union_controls']+=1;counts['vertices']+=v;counts['good_segments']+=c;counts['changes']+=j
    # Enumerate all directed walks on the fixed 3-state good-residue graph.
    graph={1:[(1,1),(2,3)],2:[(3,1)],3:[(3,3)]}
    walks=[(r,()) for r in graph]
    for depth in range(21):
        nxt=[]
        for x,w in walks:
            assert sum(a!=b for a,b in zip(w,w[1:]))<=3
            counts['graph_walks']+=1
            if depth<20:nxt.extend((y,w+(h,)) for y,h in graph[x])
        walks=nxt
    # Finite permutations x -> M*x-1 mod p: orbit returns within p steps.
    for p in range(3,600,2):
        if SPF[p]!=p or p==5:continue
        for h in (1,3,5,7,11,19,101,103):
            M=pow(2,h,p);x=0
            for j in range(1,p+1):
                x=(M*x-1)%p
                if x==0:break
            assert x==0 and j<=p;counts['affine_periods']+=1
    # Quantitative expression: all arithmetic is exact for the manageable
    # first step; do not try to materialize an enormous tower.
    for Q in range(1,101):
        L=Q+3;A=3*Q+10;C=18*Q+60
        assert 6*A==C and 2*L+Q+4==A
        U=(4*L+3)*2**(3*Q)*18**L
        assert U>2 and (4*L+2)*2**(3*Q)*18**L<U
        counts['first_step_controls']+=1
    print(json.dumps(dict(status='INDEPENDENT_REPRESENTATIVE_CAP_CONTROLS_ACCEPTED',counts=counts),indent=2,sort_keys=True))

if __name__=='__main__':main()
