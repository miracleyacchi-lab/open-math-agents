#!/usr/bin/env python3
"""Exact integer/rational audit for H2 seven-forcing, all parity branches.
The mathematical unbounded-forest proof is in the matching .md file.
This checks finite primality, geometric-series arithmetic and inequalities;
it is NOT a Lean proof or a solution of the original H2 a-bound.
"""
from fractions import Fraction
from math import prod, isqrt

B=1000
EXPECTED=(3,19,31,37,61,73,79,127,151,157,199,313,379,397,487,499,607,619,631,739,757,991,997)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factors(n):
    orig=n;out=[];d=2
    while d*d<=n:
        if n%d:
            d+=1;continue
        k=0
        while n%d==0:
            n//=d;k+=1
        out.append((d,k));d+=1
    if n>1:out.append((n,1))
    assert prod(p**e for p,e in out)==orig
    assert all(prime(p) for p,e in out)
    return out

def individual(p):
    seen=set()
    def dfs(q):
        if q in seen or q==7 or not prime(q) or (q!=3 and q%3!=1):
            return False
        seen.add(q)
        for r,e in factors(q+1):
            if r in (2,5):continue
            if e!=1 or not dfs(r):return False
        return True
    return dfs(p)

def dynamic():
    desc={3:frozenset((3,))}
    for p in range(7,B+1,2):
        if p==7 or not prime(p) or p%3!=1:continue
        s={p};ok=True
        for q,e in factors(p+1):
            if q in (2,5):continue
            if e!=1 or q not in desc or not s.isdisjoint(desc[q]):
                ok=False;break
            s.update(desc[q])
        if ok:desc[p]=frozenset(s)
    return tuple(sorted(desc))

def leaf_bound():
    # For leaves L=2**h*5**t-1>B, sum over ALL h+t odd.
    power=1;T=0
    while power<=B:
        power*=5;T+=1
    assert T==5
    blocks=[]
    for t in range(T):
        q=5**t
        h=max(1,(B//q).bit_length())
        if (h+t)%2!=1:h+=1
        blocks.append(Fraction(16,3*(2**h)*q))
    assert tuple(blocks)==(
        Fraction(1,384),Fraction(1,240),Fraction(1,600),
        Fraction(1,375),Fraction(8,1875))
    tail=Fraction(35 if T%2 else 55,18*5**T)
    assert tail==Fraction(7,11250)
    return sum(blocks,Fraction(0))+tail

def ratio(a,e):
    return Fraction(2**(a+1),2**a+1)*Fraction(5**e,5**e+1)

def main():
    a=dynamic()
    b=tuple(p for p in range(3,B+1,2) if individual(p))
    assert a==b==EXPECTED,(a,b)
    small=prod(Fraction(p+1,p) for p in a)
    assert small==Fraction(
        54231647464214118919045120000000000,
        33304768454256353961362510982225303)
    leaf=leaf_bound()
    assert leaf==Fraction(2303,144000)
    boundary=Fraction(2*(len(a)-1),B)
    assert boundary==Fraction(11,250)
    beta=boundary+leaf
    assert beta==Fraction(8639,144000) and beta<1
    good=small/(1-beta)
    # Unique bad-mod3 b has b>=11, b!=17 (3^2 divides 18).
    # First supported parent of b is >=43, if it exists.
    assert not prime(21) and prime(43) and 2*23-1>=43
    assert (17+1)%9==0
    special=Fraction(12,11)/(1-Fraction(1,21))
    assert special==Fraction(63,55)
    U=good*special
    assert U==Fraction(
        32799300386356699122238488576000000000000,
        16529944796700845871401299779904997211071)
    assert U<ratio(7,6)==Fraction(2000000,1007877)
    assert U<ratio(7,41)==Fraction(
        5820766091346740722656250000000,
        2933120413217693567276000976627)
    # Exact small-a source and 2/5-budget controls.
    assert 2**3+1==9 and 2**4+1==17 and (17+1)%9==0
    assert 2**5+1==3*11 and (11+1)%3==0
    assert (5**2+1)%13==0 and (13+1)%7==0
    assert 5**4+1==2*313
    assert 313+1==2*157 and 157+1==2*79 and 79+1==80
    five=prod(Fraction(p+1,p) for p in (3,7,13,19,31))
    assert five==Fraction(40960,22971)<ratio(6,3)
    assert 2+1+1+4>6
    print("SEVEN_FREE_GOOD_PREFIX_CANDIDATES",len(a),a)
    print("SEVEN_FREE_GOOD_TAIL_RECIPROCAL_BOUND",beta)
    print("SEVEN_FREE_BAD_PARENT_CHAIN_FACTOR",special)
    print("SEVEN_FREE_ALL_PARITY_PRODUCT_UPPER",U)
    print("H2_REQUIRED_PRODUCT_AT_A7_E41",ratio(7,41))
    print("H2_SEVEN_FORCING_ALL_PARITY_ARITHMETIC_ACCEPTED")
    print("ORIGINAL_H2_UNIFORM_DYADIC_BOUND_NOT_PROVED")

if __name__=="__main__":main()
