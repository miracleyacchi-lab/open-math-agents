#!/usr/bin/env python3
"""Exact arithmetic controls for the half-source no-carry theorem.
No floating-point arithmetic, and no assertion of primality from probable tests.
The analytic input (Matveev) is a paper theorem, not checked by this program.
"""
from fractions import Fraction as F
from collections import Counter
from math import gcd, prod
import json


def log_interval(z, terms):
    # log((1+z)/(1-z)) = 2 sum z^(2k+1)/(2k+1)
    # strict upper bound by geometric estimate of the positive remainder.
    assert 0 < z < 1
    power=z; s=F(0)
    for k in range(terms):
        s+=power/(2*k+1); power*=z*z
    return 2*s, 2*(s+power/((2*terms+1)*(1-z*z)))


def alpha_intervals():
    l2,u2=log_interval(F(1,3),160)
    l5,u5=log_interval(F(2,3),160)
    a=(l5/u2,u5/l2)
    # Independent smaller-argument identity log(5)=2 log(2)+log(5/4).
    l2b,u2b=log_interval(F(1,3),80)
    l54,u54=log_interval(F(1,9),80)
    b=(2+l54/u2b,2+u54/l2b)
    assert max(a[0],b[0])<min(a[1],b[1])
    assert all(2<lo<hi<3 for lo,hi in (a,b))
    return a,b


def cap_certificates():
    # Matveev with two logs, degree 1, A_1=1,A_2=2, ln2>1/2.
    C=2**33
    assert 2*F(7,5)*30**5*32*2<C
    # If X >= 2^40 and n=bitlength(X)>=41, the lower bound
    # 2^(n-1) >= 2^34*(n+3)+1 follows at n=41, then by doubling.
    assert 2**40 >= 2**34*44+1
    assert 2*2**34 >= 2**34
    assert 2**35*43+2<2**41
    intervals=alpha_intervals(); U=2**40-1; rows=[]
    for p,q in ((4332386572582,1865857337323),(339,146),(65,28)):
        assert gcd(p,q)==1 and q>U
        for lo,hi in intervals:
            # Exact rational certificate for |alpha-p/q|<1/(2Uq).
            assert max(abs(lo-F(p,q)),abs(hi-F(p,q)))*2*U*q<1
        # For 1<=w<=U, |w alpha-j|>1/(2q). If 0<j-w alpha<1,
        # then 1-2^(-gap)>=gap/2>1/(4q). Comparison to 2^-m.
        mmax=(4*q-1).bit_length()-1
        amax=4*mmax+2
        rows.append(dict(w_cap=U,p=p,q=q,m_cap=mmax,a_cap=amax,X_cap=amax//2))
        U=amax//2
    gaps=[(1-F(5**w,2**(5**w).bit_length()),w) for w in range(1,U+1)]
    delta,w=min(gaps)
    m=0
    while F(1,2**(m+1))>delta:m+=1
    assert (delta,w,m)==(F(3,128),3,5)
    return dict(matveev_C=C,initial_X_cap=2**40-1,initial_a_strict_cap=2**41,
                rational_reductions=rows,small_budget_cap=U,min_relative_gap=str(delta),
                attaining_w=w,final_m_cap=m,final_a_cap=4*m+2)


def factor(n):
    out=Counter(); d=2
    while d*d<=n:
        while n%d==0:out[d]+=1;n//=d
        d=3 if d==2 else d+2
    if n>1:out[n]+=1
    return out


def closure(n):
    f=factor(n); w=f.pop(5,0)
    assert 2 not in f
    if any(k!=1 for k in f.values()):return None
    roots=sorted(f); nodes={}; stack=roots[:]
    while stack:
        p=stack.pop()
        if p in nodes:return None
        f=factor(p+1); h=f.pop(2,0); t=f.pop(5,0)
        if any(k!=1 for k in f.values()):return None
        cs=sorted(f)
        assert h>=1 and all(q<p for q in cs)
        assert p+1==2**h*5**t*prod(cs)
        nodes[p]=(h,t,cs);stack.extend(cs)
    assert n==5**w*prod(roots)
    return w,roots,nodes


def small_source_controls():
    rows=[]
    for a in range(2,23,4):
        f=closure(2**a+1)
        if f is None:rows.append(dict(a=a,unique_supply=False));continue
        w,roots,nodes=f; X=w+sum(t for h,t,cs in nodes.values());Y=a-sum(h for h,t,cs in nodes.values())
        assert 1<=X<=4
        rows.append(dict(a=a,unique_supply=True,X=X,Y=Y,roots=roots,nodes=sorted(nodes)))
    return rows


def borrow_controls(max_m=500):
    # Relaxed arithmetic only: no prime forest presumed. Exhaust the
    # possibilities 1<=w<=a/2 for small m, j=ceil(w log_2 5).
    pows=[5**w for w in range(2*max_m+2)]; count=0; passed=[]
    for m in range(3,max_m+1):
        s=2*m+1; numerator=(1<<s)-(1<<(m+1))+1
        for w in range(1,2*m+2):
            p=pows[w];j=p.bit_length();count+=1
            if (p<<s)>=(numerator<<j):
                assert m<=5
                passed.append(dict(m=m,w=w,j=j))
    return dict(tests=count,relaxed_borrow_cases=passed)


def record_controls(N=50000,pair_N=2000):
    # Exact lower records of T(w)=5^w/2^floor(log2(5^w)); comparison by shifts.
    powers=[]; ys=[0]; bestp=1;besty=0;records=[];p=1
    for w in range(1,N+1):
        p*=5;y=p.bit_length()-1;ys.append(y)
        if w==1 or p<(bestp<<(y-besty)):
            records.append(w);bestp,besty=p,y
        if w<=pair_N:powers.append(p)
    # Independently verify record equivalence by all ordered positive splits
    # of x through pair_N, using the floor-addition identity.
    excluded=[];tested=0;valid=0
    for x in range(2,pair_N+1):
        count=0
        for u in range(1,x):
            v=x-u;tested+=1
            assert ys[x]-ys[u]-ys[v] in (0,1)
            no_carry=(ys[u]+ys[v]==ys[x]);count+=no_carry
            if no_carry:
                assert powers[u-1]<<(ys[x]-ys[u])<powers[x-1]
        valid+=count
        if not count:excluded.append(x)
    assert [1]+excluded==[x for x in records if x<=pair_N]
    return dict(record_range=N,record_values=records,pair_range=pair_N,ordered_splits_tested=tested,
                ordered_no_carry_splits=valid,record_equivalence=True)


def low_transfer_controls():
    # Direct integer next-label scan with trial factorization, independent
    # of the prior subset/smooth multiplier and modular-screen enumerators.
    # This deliberately retains the needed parity restriction only for b=1.
    rows=[]
    for x in range(1,5):
        Y=(5**x).bit_length()-1
        for b in (1,2,4):
            w,roots,base=closure((5**b+1)//2)
            assert w==0
            h0=sum(h for h,t,cs in base.values())
            f0=prod((F(p+1,p) for p in base),start=F(1))
            T=F(2**(Y+1),5**x)/f0; L=T*F(5**41,5**41+1)
            count=Counter(); maxcap=0
            def dfs(front,last,H,F0):
                nonlocal maxcap
                count['prefixes']+=1
                if F0>=T:return
                if not H:
                    count['terminal']+=1
                    if F0>=L:
                        q=F0/(T-F0)
                        if q.denominator==1:
                            z=q.numerator;e=0
                            while z>1 and z%5==0:z//=5;e+=1
                            assert z!=1 or e<41 or e%b!=0 or e//b%2==0, 'OPEN terminal'
                    return
                assert F0<L,'OPEN near-target'
                hi=(H*L/(L-F0)).__floor__();maxcap=max(maxcap,hi)
                lo=max(last+1,1+(F0/(T-F0)).__floor__())
                assert hi<10000,'OPEN resource cap'
                for p in range(lo,hi+1):
                    count['labels_scanned']+=1
                    if p in base or p in (2,5) or b==1 and p%3!=1:continue
                    if factor(p)!=Counter({p:1}):continue
                    c=factor(p+1);h=c.pop(2,0);c.pop(5,0)
                    if not 1<=h<=H or any(k!=1 or q not in front for q,k in c.items()):continue
                    count['prime_extensions']+=1
                    dfs(tuple(q for q in front if q not in c)+(p,),p,H-h,F0*F(p+1,p))
            if Y<=h0:count['base_budget']+=1
            elif T<=1:count['base_ratio']+=1
            else:dfs((),1,Y-h0,F(1))
            rows.append(dict(x=x,b=b,Y=Y,maxcap=maxcap,counts=dict(count),excluded=True))
    return dict(rows=rows,total=dict(sum((Counter(r['counts']) for r in rows),Counter())),all_excluded=True)


def pure_charged_gap():
    # Uniform abundance interval for W_charged=1, m>=16 and no carry.
    # Forest/path argument is in README; exact comparisons here.
    lo=F(5,4)/(1+F(1,2**16)+F(1,2**33))
    hi=F(5,4)/(1-F(1,2**16))
    tail=F(3072,3071)
    cases={
      'no_13': ('upper', F(8,7)*F(224,222)*F(16,15)*F(64,63)*tail),
      '13_and_31': ('lower', F(16,13)*F(32,31)),
      '13_103_127': ('lower', F(128,103)*F(128,127)),
      '13_103_no_127': ('upper', F(128,103)*F(824,822)*tail),
      '13_no_103_no_31': ('upper', F(16,13)*F(1664,1662)*F(128,127)*F(3302,3300)*tail),
    }
    for kind,q in cases.values():
        assert q<lo if kind=='upper' else q>hi
    # Factoring the disallowed first unary parents and missing Mersenne leaves.
    comps={55:5,25:5,415:5,205:5,253:11,1015:5,511:7,2047:23}
    assert all(1<d<n and n%d==0 for n,d in comps.items())
    small=[]
    for m in range(3,16):
        s=2*m+1
        if s%5==0:continue # existing 5 not dividing s when e is odd
        halves=[2**s+eps*2**(m+1)+1 for eps in (-1,1)]
        charged=[z for z in halves if z%5==0]
        assert len(charged)==1 and charged[0]%25!=0
        data=closure(charged[0])
        if data is None:small.append(dict(s=s,reason='ordinary_supply_collision'));continue
        w,roots,nodes=data;W=w+sum(t for h,t,cs in nodes.values())
        assert W>1 or 3 in nodes
        small.append(dict(s=s,W=W,has_three=3 in nodes,reason='budget_or_three'))
    assert F(25,16)>F(3,2) and F(125,64)>F(3,2)
    return dict(status='PURE_CHARGED_GAP_EXACT_COMPARISONS_ACCEPTED',m_threshold=16,
                target_lower=str(lo),target_upper=str(hi),cases={k:[v[0],str(v[1])] for k,v in cases.items()},
                composite_divisors=comps,small_s=small,W_charged_lower_bound_odd_e=4)


def main():
    print(json.dumps(dict(status='HALF_TRANSFER_NO_CARRY_ARITHMETIC_ACCEPTED',caps=cap_certificates(),
                          small_binary_sources=small_source_controls(),borrow_controls=borrow_controls(),
                          records=record_controls(),low_transfer=low_transfer_controls(),pure_charged=pure_charged_gap()),indent=2,sort_keys=True))

if __name__=='__main__':main()
