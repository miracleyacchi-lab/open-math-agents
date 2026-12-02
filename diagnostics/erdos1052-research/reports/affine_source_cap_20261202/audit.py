"""Exact integer/rational regression for affine-source finiteness.
No finite search below is used to certify a global cap or exclude H2 solutions.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod
import json


def v2(n):
    assert n>0
    return (n & -n).bit_length()-1


def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c


def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return a


def rem(a,b):
    a=trim(a); b=trim(b)
    assert b
    while len(a)>=len(b):
        x=a[-1]/b[-1]; j=len(a)-len(b)
        for i,c in enumerate(b): a[j+i]-=x*c
        a=trim(a)
    return a


def gcd_poly(a,b):
    while b: a,b=b,rem(a,b)
    return [x/a[-1] for x in a]


def peval(a,x):
    y=Q(0)
    for c in reversed(a): y=y*x+c
    return y


def check_form(b,H,m,R,V,coeffs):
    U=b**H; k=len(coeffs); c=m-k*H; D=b**max(0,-c)
    labels=[A*U+B*V for A,B in coeffs]
    assert k>=2 and all(p>1 and gcd(p,b)==1 for p in labels)
    assert gcd(U,V)==1 and R*prod(labels)==b**m+1
    assert all(B!=0 for A,B in coeffs)
    f=[Q(R)]
    for A,B in coeffs: f=mul(f,[Q(A),Q(B)])
    f=[D*x for x in f]; f[0]-=b**max(0,c)
    z=Q(V,U)
    assert peval(f,z)==Q(D,U**k)
    derivative=[i*f[i] for i in range(1,len(f))]
    g=gcd_poly(f,derivative)
    assert len(f)-len(g)>=2  # at least two distinct algebraic roots
    # Independently test the scaled integer form at the exact pair.
    assert D*R*prod(labels)-b**max(0,c)*U**k==D
    return c


def factor(n):
    out=[]; d=2
    while d*d<=n:
        while n%d==0:
            out.append(d); n//=d
        d=3 if d==2 else d+2
    if n>1: out.append(n)
    return out


def elementary_bound(H,k,s,C):
    t=v2(k)
    J=s*C*2**t+1
    return t+(k*J).bit_length()-1


counts={'source_forms':0,'negative_c':0,'mixed_slope_signs':0,'common_residue_controls':0,
        'root_of_unity':0,'square_cofactor_source_controls':0,'modular_expansion':0}
examples=[]; max_c=0; min_c=0
# Test actual source products (not unitary-perfect solutions), including variable
# signs of affine slopes, negative exponent offsets, repeated ordinary factors in R.
for b,lim in [(2,31),(5,15)]:
    for m in range(1,lim):
        N=b**m+1; fs=factor(N); assert prod(fs)==N
        for k in range(2,min(4,len(set(fs)))+1):
            for ps in combinations(sorted(set(fs)),k):
                R=N//prod(ps)
                assert R*prod(ps)==N
                for H in range(1,min(6,m)+1):
                    U=b**H
                    for mode in (0,1,2):
                        # V=1. Choose floor/ceiling quotients with alternating signs.
                        A=[p//U+int(mode==1 or (mode==2 and i%2==1)) for i,p in enumerate(ps)]
                        coeffs=list(zip(A,[p-a*U for p,a in zip(ps,A)]))
                        c=check_form(b,H,m,R,1,coeffs)
                        counts['source_forms']+=1
                        counts['negative_c']+=c<0
                        counts['mixed_slope_signs']+=mode==2
                        min_c=min(min_c,c); max_c=max(max_c,c)
                    residues={p%U for p in ps}
                    if len(residues)==1 and min(ps)>=U:
                        r=ps[0]%U; C=(max(ps)+U-1)//U
                        c=check_form(b,H,m,R,r,[(p//U,1) for p in ps])
                        assert 0<=c<=(R*C**k).bit_length()-1
                        counts['common_residue_controls']+=1
                        if b==2:
                            s=1
                            # R is small in these controls; integer kth root via binary search.
                            lo,hi=1,R+1
                            while hi-lo>1:
                                mid=(lo+hi)//2
                                if mid**k<=R: lo=mid
                                else: hi=mid
                            s=lo
                            if s**k==R:
                                assert H<=elementary_bound(H,k,s,C)
                                counts['square_cofactor_source_controls']+=1
                                if len(examples)<8: examples.append([m,H,k,R,list(ps),C])
# Exhaustive modular lemma at small H for all odd residues and k in [2,16].
for H in range(1,12):
    U=2**H
    for k in range(2,17):
        t=v2(k)
        for x in range(1,U,2):
            if pow(x,k,U)!=1 or H<=t+1: continue
            V=2**(H-t)
            eps=[e for e in ([1] if k%2 else [-1,1]) if x%V==e%V]
            assert eps
            counts['root_of_unity']+=1
# Verify the expansion mod V^2 independently on non-source tuples; when the
# congruence holds, positivity forces V<=sum j. Includes large exponents without
# enumerating labels or assuming primality.
for k in range(2,10):
    for H in (3,4,7,16,63,127):
        V=2**H
        for eps in ([1] if k%2 else [-1,1]):
            for js in ([i+1 for i in range(k)],[V]+[1]*(k-1),[V-k+1]+[1]*(k-1),[V]*k):
                if min(js)<=0: continue
                P=prod(V*j+eps for j in js)
                assert (P-1-eps**(k-1)*V*sum(js))%(V*V)==0
                if P%(V*V)==1: assert V<=sum(js) and sum(js)%V==0
                counts['modular_expansion']+=1
assert counts['source_forms'] and counts['negative_c'] and counts['square_cofactor_source_controls']
print(json.dumps({'status':'PASS','counts':counts,'offset_range':[min_c,max_c],
                  'sample_power_cofactor_controls':examples,
                  'scope':'Exact regression only; general cap is mathematical/S-unit proof, not a finite exponent search.'},indent=2,sort_keys=True))
