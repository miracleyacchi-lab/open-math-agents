#!/usr/bin/env python3
"""Independent exact verifier. No third-party packages; no floating-point decisions."""
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
import json

def spf_table(n):
    s=list(range(n+1))
    for i in range(2,isqrt(n)+1):
        if s[i]==i:
            for j in range(i*i,n+1,i):
                if s[j]==j:s[j]=i
    return s

def factors(n,s):
    f={}
    while n>1:
        p=s[n];f[p]=f.get(p,0)+1;n//=p
    return f

def closures(B,b,s):
    G={}
    for p in range(3,B+1,2):
        if s[p]!=p or p==5 or (p!=3 and p!=b and p%3!=1):continue
        c={p}
        for q,v in factors(p+1,s).items():
            if q in (2,5):continue
            if v!=1 or q not in G or not c.isdisjoint(G[q]):break
            c.update(G[q])
        else:G[p]=frozenset(c)
    return G

def smooth_tail(B):
    total=Q(0);t=0
    while 2*5**t<=B:
        h=1
        while 2**h*5**t<=B or (h+t)%2!=1:h+=1
        total+=Q(16,3*2**h*5**t);t+=1
    def all_h(j):return Q(2,3) if j%2==0 else Q(1,3)
    return total+(Q(4,5**t)*all_h(t)+Q(4,5**(t+1))*all_h(t+1))*Q(25,24)

def required(a,e):return Q(2**(a+1),2**a+1)*Q(5**e,5**e+1)

def log_upper(p):return sum((Q((-1)**(i+1),i*p**i) for i in range(1,14)),Q(0))
def log_lower(x):
    t=(x-1)/(x+1)
    assert 0<=t<1
    return 2*sum((t**(2*i+1)/(2*i+1) for i in range(12)),Q(0))
def ceil(x):return -(-x.numerator//x.denominator)

def graph(B,b,source,forbid,s,base=None):
    G=closures(B,b,s) if base is None else base
    G={p:c for p,c in G.items() if (c-{p}).isdisjoint(source) and c.isdisjoint(forbid)}
    ch={p:{q for q in factors(p+1,s) if q not in (2,5)} for p in G}
    assert all(cc<=G.keys() and cc.isdisjoint(source) for cc in ch.values())
    return G,ch

def prove_41():
    B=1000;s=spf_table(B+1);G=closures(B,41,s)
    # 41 is present; its child 7 cannot occur through any other parent.
    G={p:c for p,c in G.items() if 7 not in c or p==7 or 41 in c}
    assert sorted(G)==[3,7,19,31,37,41,61,73,79,127,151,157,163,199,313,379,397,409,487,499,607,619,631,739,757,991,997]
    ch={p:{q for q in factors(p+1,s) if q not in (2,5)} for p in G}
    assert all(cc<=G.keys() for cc in ch.values())
    adj={p:set(cc) for p,cc in ch.items()}
    for p,cc in ch.items():
        for q in cc:adj[q].add(p)
    todo=set(G);components=[]
    while todo:
        c={min(todo)};todo-=c;stack=list(c)
        while stack:
            for q in sorted(adj[stack.pop()]&todo):todo.remove(q);c.add(q);stack.append(q)
        components.append(sorted(c))
    assert len(components)==7
    F=Q(1);R=0;counts=[]
    for c in components:
        fmax=Q(0);rmax=-1;best=None;count=0
        for mask in range(1<<len(c)):
            A={p for i,p in enumerate(c) if (mask>>i)&1}
            if not ({3,7,41}&set(c))<=A:continue
            if any(not ch[p]<=A for p in A):continue
            children=[q for p in A for q in ch[p]]
            if len(children)!=len(set(children)):continue
            f=prod(Q(p+1,p) for p in A);r=len(A)-len(children)
            if f>fmax:fmax=f;best=sorted(A)
            rmax=max(rmax,r);count+=1
        assert count>0
        F*=fmax;R+=rmax;counts.append(count)
        print('41_component',c,'max_set',best,'max_product',fmax,'max_roots',rmax,'feasible',count)
    assert R==7 and F==Q(171798691840000000,91174449403139467)
    beta=Q(2*R,B)+smooth_tail(B)
    assert beta==Q(4319,144000) and beta<1
    U=F/(1-beta)
    assert U==Q(24739011624960000000000,12735338267079923890027)
    assert U<required(6,3)
    print('41_exact_upper',U,'decimal',float(U),'required_6_3',required(6,3),'feasible_component_subsets',sum(counts))
    print('GLOBAL_41_EXCLUSION_CERTIFICATE_ACCEPTED')

def expected_cases():
    # (B, exceptional b, parentless, forced, forbidden)
    out=[]
    for p in [7,13,19,31,37,61,73,79,103,127,157,199,313,397,499]:
        out.append((100000,None,(3,),(3,),(p,)))
    for b,ps in [(23,[19,31]),(29,[19,31,37]),(47,[19,31,37,61,79]),(59,[19,31,37,61,73,79,127,157])]:
        for p in ps:out.append((1000000 if b==59 else 100000,b,(13,),tuple(sorted({3,7,13,b})),(p,)))
    for forbidden in [(19,31),(19,61),(19,79)]:out.append((100000,11,(13,),(3,7,11,13),forbidden))
    return out

def verify_duals():
    data=json.loads(Path(__file__).with_name('erdos1052_global_followup_certificate.json').read_text())
    D=data['scale'];assert D==10**10
    expect=expected_cases();seen=set();spfs={};bases={};weights={}
    L=log_lower(required(14,41));assert L>Q(69308,100000)
    for entry in data['cases']:
        B,b,src,forced,forbid=entry['B'],entry['b'],tuple(entry['source']),tuple(entry['forced']),tuple(entry['forbid'])
        case=(B,b,src,forced,forbid)
        assert case in expect and case not in seen;seen.add(case)
        if B not in spfs:spfs[B]=spf_table(B+1)
        s=spfs[B]
        if (B,b) not in bases:bases[B,b]=closures(B,b,s)
        G,ch=graph(B,b,set(src),set(forbid),s,bases[B,b]);assert len(G)==entry['eligible'] and set(forced)<=G.keys()
        Y={int(p):v for p,v in entry['dual'].items()}
        assert Y.keys()<=G.keys() and all(type(y) is int and y>=0 for y in Y.values())
        assert 2*D%B==0
        total=0
        for p in G:
            if p not in weights:weights[p]=ceil(D*log_upper(p))
            w=weights[p]+(2*D//B)*(int(p not in src)-len(ch[p]))
            c=w+Y.get(p,0)-sum(Y.get(q,0) for q in ch[p])
            total+=c if p in forced else max(c,0)
        U=Q(total,D)+smooth_tail(B)
        # In the no-b model we also allow a single sourced exceptional prime
        # b>=2^21+1 removed from P, to cover the high-v2(a) branch.
        extra=Q(1,2**21+1) if b is None else Q(0)
        assert U+extra<L
        print(f'b={b!s:>4} forbid={forbid!s:>10} B={B} eligible={len(G)} upper={float(U):.12f} margin={float(L-U-extra):.12f}')
    assert seen==set(expect)
    print('DUAL_CERTIFICATES_ACCEPTED',len(seen),'lower_log',float(L))

if __name__=='__main__':
    prove_41();verify_duals()
    print('ERDOS1052_GLOBAL_FOLLOWUP_EXACT_CERTIFICATES_ACCEPTED')
