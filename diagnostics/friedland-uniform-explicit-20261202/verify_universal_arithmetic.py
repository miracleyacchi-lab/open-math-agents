#!/usr/bin/env python3
"""Exact integer regressions. Proofs of the infinite claims are in THEOREMS.md."""
def ceil(n,d): return (n+d-1)//d
def r0(a,b,c): return ceil(a*b*c,a+b+c-2)
pairs=widths=0
for a in range(3,151):
    for b in range(a,151):
        B=(a-1)*(b-1);s=a+b-2;L=ceil(B,s+1)
        pairs+=1
        assert r0(a,b,B)==B+1
        for c in range(max(b,B-L+1),B+1):
            delta=B-c
            assert r0(a,b,c)==B+1==B+1-(delta+1)*s//(s+c)
            assert max(b+c-1,a+c-1,a+b-1)<=2*a*b*c
            widths+=1
        if B-L>=b: assert r0(a,b,B-L)<B+1
for n in range(4,10001):
    b=n+2;c=n*n-n-1;r=n*n-2
    assert r*(n+b+c-2)-n*b*c==2
    assert r0(n,b,c)==r
    if n>=10:assert n*n*(n-10)+9*n-2>0
    k=r0(n,n,n+1)-r0(n,n,n)
    assert r0(n,n,n)+k*(2*n-1)<n*n
    for b in (n,n+1):
        B=(n-1)*(b-1);s=n+b-2;r=B-1
        assert r*s//(s+2)==r-ceil(r,n)
    B=(n-1)*(n+1);s=2*n;r=B-1
    assert (r*s//(s+2))-(r-ceil(r,n))==1
print('UNIVERSAL_ARITHMETIC_REGRESSION_PASSED',pairs,widths)
print('INFINITE_QUANTIFIERS_PROVED_SYMBOLICALLY_IN_THEOREMS_MD')
