#!/usr/bin/env python3
"""Exact finite component and entire infinite-tail certificate for global 41 exclusion."""
from fractions import Fraction as Q
from math import isqrt, prod

B=1000
s=list(range(B+2))
for i in range(2,isqrt(B+1)+1):
    if s[i]==i:
        for j in range(i*i,B+2,i):
            if s[j]==j:s[j]=i

def factors(n):
    f={}
    while n>1:
        p=s[n];f[p]=f.get(p,0)+1;n//=p
    return f

G={}
for p in range(3,B+1,2):
    if s[p]!=p or p==5 or (p not in (3,41) and p%3!=1):continue
    c={p}
    for q,v in factors(p+1).items():
        if q in (2,5):continue
        if v!=1 or q not in G or not c.isdisjoint(G[q]):break
        c.update(G[q])
    else:G[p]=frozenset(c)
G={p:c for p,c in G.items() if 7 not in c or p==7 or 41 in c}
assert sorted(G)==[3,7,19,31,37,41,61,73,79,127,151,157,163,199,313,379,397,409,487,499,607,619,631,739,757,991,997]
ch={p:{q for q in factors(p+1) if q not in (2,5)} for p in G}
assert all(cc<=G.keys() for cc in ch.values())
adj={p:set(cc) for p,cc in ch.items()}
for p,cc in ch.items():
    for q in cc:adj[q].add(p)
todo=set(G);components=[]
while todo:
    c={min(todo)};todo-=c;stack=list(c)
    while stack:
        for q in sorted(adj[stack.pop()]&todo):
            todo.remove(q);c.add(q);stack.append(q)
    components.append(sorted(c))
assert len(components)==7
F=Q(1);R=0;counts=[]
for c in components:
    fmax=Q(0);rmax=-1;best=None;count=0
    for mask in range(1<<len(c)):
        A={p for i,p in enumerate(c) if mask>>i&1}
        if not ({3,7,41}&set(c))<=A:continue
        if any(not ch[p]<=A for p in A):continue
        children=[q for p in A for q in ch[p]]
        if len(children)!=len(set(children)):continue
        f=prod(Q(p+1,p) for p in A);r=len(A)-len(children)
        if f>fmax:fmax=f;best=sorted(A)
        rmax=max(rmax,r);count+=1
    assert count>0
    F*=fmax;R+=rmax;counts.append(count)
    print(c,best,fmax,rmax,count)
assert R==7 and sum(counts)==31
assert F==Q(171798691840000000,91174449403139467)
T=Q(0);t=0
while 2*5**t<=B:
    h=1
    while 2**h*5**t<=B or (h+t)%2!=1:h+=1
    T+=Q(16,3*2**h*5**t);t+=1
def all_h(j):return Q(2,3) if j%2==0 else Q(1,3)
T+=(Q(4,5**t)*all_h(t)+Q(4,5**(t+1))*all_h(t+1))*Q(25,24)
assert T==Q(2303,144000)
beta=Q(2*R,B)+T
assert beta==Q(4319,144000) and beta<1
U=F/(1-beta)
assert U==Q(24739011624960000000000,12735338267079923890027)
assert U<Q(1600,819)
assert pow(2,20,25)==1 and [r for r in range(20) if pow(2,r,25)==24]==[10]
assert (2**10+1)%41==0
print('GLOBAL_41_EXCLUSION_CERTIFICATE_ACCEPTED',U)
