"""Exact finite regression tests for the signed forest expansion lemma."""
from collections import Counter, defaultdict
from math import prod
import json, random


def floorlog(n,b):
    k=0
    while n>=b: n//=b; k+=1
    return k


def factor(n):
    f=Counter(); d=2
    while d*d<=n:
        while n%d==0: f[d]+=1; n//=d
        d=3 if d==2 else d+2
    if n>1: f[n]+=1
    return f


def actual_forest(n):
    f=factor(n); w=f.pop(5,0); v=f.pop(2,0)
    if any(c!=1 for c in f.values()): return None
    nodes={}; roots=sorted(f); todo=roots[:]
    while todo:
        p=todo.pop()
        if p in nodes: return None
        f=factor(p+1); h=f.pop(2,0); t=f.pop(5,0)
        if any(c!=1 for c in f.values()) or any(q>=p for q in f): return None
        nodes[p]=(h,t,tuple(sorted(f))); todo.extend(f)
    return w,v,roots,nodes


def check(roots,nodes,b,C,m=None):
    # All trees are oriented from roots towards children. Vertex labels are
    # topologically ordered; synthetic labels are NOT assumed prime.
    c=5 if b==2 else 2
    labels=sorted(nodes); index={p:i for i,p in enumerate(labels)}
    parent={q:p for p,(_,_,cs) in nodes.items() for q in cs}
    assert len(parent)==len(nodes)-len(roots)
    u={p:nodes[p][0 if b==2 else 1] for p in nodes}
    v={p:nodes[p][1 if b==2 else 0] for p in nodes}
    # Independent method 1: enumerate ancestor-closed subsets; their signs
    # are determined by excluded roots and children of included vertices.
    terms=defaultdict(int); projections=set(); ideals=0; weight=0
    posmask=sum(1<<index[p] for p in labels if u[p]>0)
    for mask in range(1<<len(labels)):
        A={p for p in labels if mask>>index[p]&1}
        if any(q in A and p not in A for q,p in parent.items()): continue
        ideals+=1; projections.add(mask&posmask)
        boundary=sum(p not in A for p in roots)+sum(q not in A for p in A for q in nodes[p][2])
        s=sum(u[p] for p in A); z=c**sum(v[p] for p in A)
        terms[s]+=(-1)**boundary*z; weight+=z
    # Independent method 2: multiply recursive sparse polynomials.
    def mul(f,g):
        h=defaultdict(int)
        for i,x in f.items():
            for j,y in g.items(): h[i+j]+=x*y
        return dict(h)
    def poly(p):
        f={0:1}
        for q in nodes[p][2]: f=mul(f,poly(q))
        f={i+u[p]:x*c**v[p] for i,x in f.items()}
        f[0]=f.get(0,0)-1
        return f
    f={0:1}; values={}
    for p in labels:
        values[p]=b**u[p]*c**v[p]*prod(values[q] for q in nodes[p][2])-1
    R=prod(values[p] for p in roots)
    for p in roots: f=mul(f,poly(p))
    assert dict(terms)==f and sum(x*b**i for i,x in f.items())==R
    # Contract zero-weight vertices to their nearest positive ancestor.
    pc={p:[] for p in labels if u[p]>0}; pr=[]
    for p in pc:
        q=parent.get(p)
        while q is not None and q not in pc: q=parent.get(q)
        if q is None: pr.append(p)
        else: pc[q].append(p)
    def icount(p): return 1+prod(icount(q) for q in pc[p])
    I=prod(icount(p) for p in pr); J=len(pc)
    L=sum(not cs for cs in pc.values()); Lfull=sum(not cs for _,_,cs in nodes.values())
    assert I==len(projections) and len(f)<=I<=2**J and L<=Lfull
    if L: assert I*L**L<=(L+J)**L
    else: assert I==1 and J==0
    assert weight<=prod(1+c**v[p] for p in nodes)
    if m is None:
        d=C*R-1; assert d!=0
        m=0
        while d%b==0: m+=1; d//=b
    assert (C*R-1)%b**m==0
    K=floorlog(C*weight+1,b); weights=sorted(s for s in f if s<m)
    gaps=0
    for s,t in zip(weights,weights[1:]+[m]):
        S=C*sum(x*b**i for i,x in f.items() if i<=s)-1
        assert S!=0 and S%b**t==0 and abs(S)<=b**s*(C*weight+1)
        assert t-s<=K; gaps+=1
    assert m<=K*len(weights)<=K*I
    U=sum(u.values())
    if U<m: assert U<=K*(I-1)
    return dict(ideals=ideals,distinct_weights=len(f),I=I,J=J,L=L,Lfull=Lfull,K=K,m=m,U=U,gaps=gaps,R=R)


def main():
    rng=random.Random(105220261201); counts=Counter(); controls=[]; quotient=[]
    for i in range(1500):
        n=rng.randrange(0,11); child=[[] for _ in range(n)]; roots=[]
        for p in range(n):
            q=rng.randrange(p+1,n+1)
            (roots if q==n else child[q]).append(p)
        nodes={p:(rng.randrange(1,5),rng.randrange(0,5),tuple(child[p])) for p in range(n)}
        for b in (2,5):
            C=rng.choice((2,3,5,7,11,26,126)); z=check(roots,nodes,b,C)
            counts['synthetic_forests']+=1; counts['expanded_ideals']+=z['ideals']; counts['gap_checks']+=z['gaps']
            counts['nonzero_valuation']+=z['m']>0
            counts['strict_ideal_improvement']+=z['I']<2**z['J']
            if z['R']%b:
                k=rng.randrange(1,20); M=b**k; C=pow(z['R'],-1,M)+M
                w=check(roots,nodes,b,C); assert w['m']>=k
                counts['forced_precision']+=1; counts['gap_checks']+=w['gaps']
    for a,e in ((2,1),(6,1),(18,4)):
        w,v,r2,n2=actual_forest(2**a+1); w5,v5,r5,n5=actual_forest(5**e+1)
        assert v==0 and w5==0 and v5==1 and not(set(n2)&set(n5))
        X=w+sum(t for h,t,cs in n2.values()); Y=sum(h for h,t,cs in n5.values())
        assert sum(h for h,t,cs in n2.values())+Y==a
        assert X+sum(t for h,t,cs in n5.values())==e and 2**Y<5**X<2**(Y+1)
        for b,m,C,roots,nodes in ((2,a,5**w,r2,n2),(5,e,2,r5,n5)):
            if C==1: continue
            z=check(roots,nodes,b,C,m); assert C*z['R']-1==b**m
            if b==5:
                assert e<=X+floorlog(2*3**Y+1,5)*(z['I']-1)
            else:
                assert a<=Y+(3*X+floorlog(z['I']+1,2))*(z['I']-1)
            controls.append(dict(a=a,e=e,b=b,X=X,Y=Y,I=z['I'],J=z['J'],L=z['L'],K=z['K']))
    for b in (2,5):
        for B in range(1,9):
            for q in (3,5,7,9,11):
                Q=(b**(B*q)+1)//(b**B+1)
                if Q>10**10: continue
                counts['quotients_tested']+=1; data=actual_forest(Q)
                if data is None: continue
                w,v,roots,nodes=data; assert v==0 and (b!=5 or w==0)
                C=(b**B+1)*5**w; z=check(roots,nodes,b,C,B*q)
                assert C*z['R']-1==b**(B*q)
                H=sum(h for h,t,cs in nodes.values()); W=w+sum(t for h,t,cs in nodes.values())
                if b==5: assert H>=1 and B*q<=(B+H-1)*z['I']
                else: assert B*q<=(B+1+3*W+floorlog(z['I']+1,2))*z['I']
                quotient.append(dict(b=b,B=B,q=q,H=H,W=W,I=z['I'],L=z['L'],J=z['J']))
    print(json.dumps(dict(status='FOREST_EXPANSION_GAP_EXACT_CONTROLS_ACCEPTED',counts=counts,actual_balance_controls=controls,unique_supply_quotient_controls=quotient),indent=2,sort_keys=True))

if __name__=='__main__': main()
