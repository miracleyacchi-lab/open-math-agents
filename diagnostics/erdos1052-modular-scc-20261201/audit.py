#!/usr/bin/env python3
"""Exact labelled modular-graph certificate. Standard library only.
No primality inference from modular survival. Input is a conditional prefix."""
from collections import Counter,deque
from math import prod,isqrt,lcm
from itertools import product
import hashlib,json,sys
RS=(7,11,13,17,19)
N=prod(RS)
V=[x for x in range(N) if all(x%r not in (0,r-1) for r in RS)]
S=set(V)
PAIRS=((3,7),(3,31),(1,5),(1,9))

def order(r):
    return next(k for k in range(1,r) if pow(2,k,r)==1)
ORD=lcm(*(order(r) for r in RS))
assert N==323323 and ORD==360 and len(V)==126225

def graph(hs):
    mult=[pow(2,h,N) for h in hs]
    assert len(set(mult))==len(hs)
    g={v:[] for v in V};r={v:[] for v in V}
    for v in V:
        for h,m in zip(hs,mult):
            w=(m*v-1)%N
            if w in S:
                g[v].append((w,h));r[w].append(v)
    return g,r

def kosaraju(g,r):
    seen=set();finish=[]
    for x in V:
        if x in seen:continue
        seen.add(x); stack=[(x,iter(g[x]))]
        while stack:
            u,it=stack[-1]
            try:w,h=next(it)
            except StopIteration:finish.append(u);stack.pop();continue
            if w not in seen:seen.add(w);stack.append((w,iter(g[w])))
    labels={};comps=[]
    for x in reversed(finish):
        if x in labels:continue
        k=len(comps);labels[x]=k;stack=[x];c=[]
        while stack:
            u=stack.pop();c.append(u)
            for w in r[u]:
                if w not in labels:labels[w]=k;stack.append(w)
        comps.append(c)
    return labels,comps

def verify(g,labels,comps):
    # A direct certificate: components partition all vertices, intercomponent
    # arcs strictly increase the rank, and internal arcs of each recurrent
    # component form exactly one directed labelled cycle. No SCC algorithm
    # is trusted for the positive conclusions.
    assert len(labels)==len(V) and set(labels)==S
    assert sum(map(len,comps))==len(V)
    assert all(labels[v]==i for i,c in enumerate(comps) for v in c)
    assert all(labels[v]<=labels[w] for v in V for w,h in g[v])
    cycles=[];branching=[]
    for i,c in enumerate(comps):
        inside={v:[(w,h) for w,h in g[v] if labels[w]==i] for v in c}
        if len(c)==1 and not inside[c[0]]:continue
        if not all(len(inside[v])==1 for v in c):
            branching.append(len(c));continue
        b=min(c);p=b;word=[];verts=[]
        for _ in range(len(c)):
            verts.append(p);p,h=inside[p][0];word.append(h)
        assert p==b and len(set(verts))==len(c)
        cycles.append(dict(length=len(c),start=b,word=word,vertices=verts))
    return sorted(cycles,key=lambda c:(c['length'],c['start'])),sorted(branching)

def independent_tarjan(g):
    # Iterative Tarjan; independent SCC implementation, including labelled arcs.
    index={};low={};on=set();s=[];groups=[];counter=0
    for root in V:
        if root in index:continue
        index[root]=low[root]=counter;counter+=1;s.append(root);on.add(root)
        dfs=[(root,iter(g[root]),None)]
        while dfs:
            v,it,parent=dfs[-1]
            try:w,h=next(it)
            except StopIteration:
                dfs.pop()
                if parent is not None:low[parent]=min(low[parent],low[v])
                if low[v]==index[v]:
                    c=[]
                    while True:
                        w=s.pop();on.remove(w);c.append(w)
                        if w==v:break
                    groups.append(c)
                continue
            if w not in index:
                index[w]=low[w]=counter;counter+=1;s.append(w);on.add(w)
                dfs.append((w,iter(g[w]),v))
            elif w in on:low[v]=min(low[v],index[w])
    return groups

def audit_pair(hs):
    g,r=graph(hs);labels,comps=kosaraju(g,r)
    cycles,branching=verify(g,labels,comps)
    independent=independent_tarjan(g)
    assert {tuple(sorted(c)) for c in comps}=={tuple(sorted(c)) for c in independent}
    raw=','.join(str(labels[v]) for v in V).encode()
    return dict(pair=hs,vertices=len(V),edges=sum(map(len,g.values())),components=len(comps),cycles=cycles,branching_components=branching,component_rank_sha256=hashlib.sha256(raw).hexdigest(),independent_tarjan=True)

def factor(n):
    f={};p=2
    while p*p<=n:
        while n%p==0:f[p]=f.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:f[n]=f.get(n,0)+1
    return f

def support_stats(P):
    P=set(P);parent={};leaves=0;odd={1:Counter(),3:Counter()};mixed=0
    for p in sorted(P):
        assert p not in (2,5) and factor(p)=={p:1}
        f=factor(p+1);h,t=f.pop(2,0),f.pop(5,0)
        assert h>=1 and all(c in P and v==1 and c not in parent for c,v in f.items())
        for c in f:parent[c]=p
        if not f:leaves+=1
        if len(f)!=1:continue
        if t:mixed+=1
        elif h%2:odd[h%4][h]+=1
    max1=max(odd[1].values(),default=0);max3=max(odd[3].values(),default=0)
    best=max3
    for ra,rb in ((3,7),(3,31)):
        a=max((c for h,c in odd[3].items() if h%ORD==ra),default=0)
        b=max((c for h,c in odd[3].items() if h%ORD==rb),default=0)
        best=max(best,a+b)
    total=mixed+sum(odd[1].values())+sum(odd[3].values())
    return dict(L=leaves,mixed=mixed,odd_h1=dict(odd[1]),odd_h3=dict(odd[3]),D_old=total-max1-max3,D_new=total-max1-best)

def main():
    a=[audit_pair(hs) for hs in PAIRS]
    assert not a[0]['branching_components'] and not a[1]['branching_components']
    assert a[2]['branching_components'] and a[3]['branching_components']
    inp=json.load(open(sys.argv[1]));P=inp['prefix'];rem=inp['remaining']
    assert len(P)==68 and len(rem)==69
    base=support_stats(P)
    branches=[dict(extra=p,**support_stats(P+[p])) for p in rem]
    # Genuine control (outside e>=41).
    control=[3,7,11,13,19,37,79,109,157,313]
    assert (2**18+1)*(5**4+1)*prod(p+1 for p in control)==2**19*5**4*prod(control)
    print(json.dumps(dict(status='LABELLED_SCC_CERTIFICATES_ACCEPTED',modulus=N,orders={r:order(r) for r in RS},period=ORD,graphs=a,base=base,branches=branches,control=support_stats(control),scope='conditional prefixes, no H2 branch closed'),indent=2,sort_keys=True))
if __name__=='__main__':main()
