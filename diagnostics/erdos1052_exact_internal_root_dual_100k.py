#!/usr/bin/env python3
"""Exact rational dual certificate for FINITELY INTERNALLY ROOTED H2 forests.

When e is odd, any actual H2 prime support P consists of 3 and
primes 1 (mod 3). If the ENTIRE P lies at most 100,000, every
successor tree has a root compatible with one of the source orders.

For all such internally sourced, pairwise-disjoint prime subtrees,
prod(1+1/p) < 39911/20000. All 92 dual constraints and the comparison
with log(39911/20000) are checked using exact Python Fractions.

A prime <=100,000 can instead have a parent ABOVE 100,000.
Consequently this bound DOES NOT apply to an arbitrary truncated P,
and it DOES NOT prove the H2 upper bound for a=v2(n).

SciPy was used only to DISCOVER the fixed dual numbers; NOT TO VERIFY.
"""
from fractions import Fraction
from math import isqrt, prod
B=100000
T=Fraction(39911,20000)
# For odd e: a=2*(odd), and the owner-accepted exclusions
# a != d*(odd), d in {10,14,18,38}, forbid these factors of a/2.
A_BANNED=(5,7,9,19)
# e odd, e=1 mod6; original H2 excludes 5,7,13,19,29,31,37.
# Previously owner-accepted auxiliary results also exclude
# 11,43,61 and 67 from odd e.
E_BANNED=(3,5,7,11,13,19,29,31,37,43,61,67)
# Fixed, exact 14-coordinate linear-programming dual witness.
DUAL={
 3:Fraction(143930041153,500000000000),
 7:Fraction(10925844987,50000000000),
 19:Fraction(40391581703,500000000000),
 31:Fraction(10048037949,200000000000),
 79:Fraction(2764725657,125000000000),
 127:Fraction(1169614723,250000000000),
 199:Fraction(1278262347,250000000000),
 397:Fraction(483043407,200000000000),
 499:Fraction(3506139331,1000000000000),
 1249:Fraction(430185007,500000000000),
 1279:Fraction(31887707,40000000000),
 1459:Fraction(11482907869,1000000000000),
 1999:Fraction(593926341,1000000000000),
 15493:Fraction(249572849,250000000000),
}
CONTROL_ROOTS=(3,313,397,823,1993,15493,31981,49957,63949,72949)

def spf_sieve(n):
    spf=list(range(n+2))
    for p in range(2,isqrt(n+1)+1):
        if spf[p]==p:
            for x in range(p*p,n+2,p):
                if spf[x]==x:spf[x]=p
    return spf

def factor(n,spf):
    out=[]
    while n>1:
        p=spf[n];k=0
        while n%p==0:n//=p;k+=1
        out.append((p,k))
    return out

def order(base,p,spf):
    n=p-1
    for q,k in factor(n,spf):
        while n%q==0 and pow(base,n//q,p)==1:n//=q
    assert pow(base,n,p)==1
    assert all(pow(base,n//q,p)!=1 for q,k in factor(n,spf))
    return n

def log_upper(p):
    x=Fraction(1,p)
    return x-x*x/2+x**3/3-x**4/4+x**5/5

def main():
    spf=spf_sieve(B)
    descendants={3:frozenset((3,))}
    for p in range(7,B+1,2):
        if spf[p]!=p or p%3!=1:continue
        seen={p};valid=True
        for q,k in factor(p+1,spf):
            if q in (2,5):continue
            if k!=1 or q not in descendants or seen.intersection(descendants[q]):
                valid=False;break
            seen.update(descendants[q])
        if valid:descendants[p]=frozenset(seen)
    assert len(descendants)==450
    roots=[]
    for p in descendants:
        if p==3:
            roots.append(p);continue
        o2,o5=order(2,p,spf),order(5,p,spf)
        m2=o2//4 if o2%4==0 and (o2//4)%2==1 else 0
        m5=o5//2 if o5%2==0 and (o5//2)%2==1 else 0
        allowed2=m2>0 and all(m2%d for d in A_BANNED)
        allowed5=m5>0 and all(m5%d for d in E_BANNED)
        if allowed2 or allowed5:roots.append(p)
    assert len(roots)==92
    assert len(DUAL)==14 and set(DUAL).issubset(descendants)
    # Exact dual feasibility: for every permitted root r,
    # sum_{p in subtree(r)} dual[p] >= sum log_upper(1/p).
    for root in roots:
        left=sum((DUAL.get(p,Fraction()) for p in descendants[root]),Fraction())
        right=sum((log_upper(p) for p in descendants[root]),Fraction())
        assert left>=right,(root,left-right)
    M=sum(DUAL.values(),Fraction())
    assert M==Fraction(689963693394,10**12)
    # For T>1: log T = 2 sum_{k>=0} z^(2k+1)/(2k+1),
    # z=(T-1)/(T+1). A finite partial sum is a rigorous lower bound.
    z=(T-1)/(T+1)
    log_T_lower=sum((2*z**(2*k+1)/(2*k+1) for k in range(15)),Fraction())
    assert M<log_T_lower
    # Alternating-series bound log(1+x) <=
    # x-x^2/2+x^3/3-x^4/4+x^5/5 for x in (0,1).
    # Hence ANY disjoint union of permitted descendant trees
    # has log abundancy <= M < log T.
    chosen=set()
    for r in CONTROL_ROOTS:
        assert r in roots and not chosen.intersection(descendants[r])
        chosen.update(descendants[r])
    assert len(chosen)==30
    control=prod(Fraction(p+1,p) for p in sorted(chosen))
    assert Fraction(199,100)<control<T
    # Existing independently audited even-a exclusions imply a>=242
    # in the H2 odd-e branch, so any ACTUAL full support has
    # prod(1+1/p) >= F(242,41), strictly greater than T.
    actual_lower=(Fraction(2**243,2**242+1)*
                  Fraction(5**41,5**41+1))
    assert actual_lower>T
    print("EXACT_INDIVIDUAL_ELIGIBLE_PRIMES",len(descendants))
    print("EXACT_SOURCE_ORDER_COMPATIBLE_ROOTS",len(roots))
    print("EXACT_SPARSE_DUAL_SUPPORT",len(DUAL))
    print("EXACT_DUAL_WEIGHT_SUM",M)
    print("EXACT_DUAL_ALL_92_ROOT_CONSTRAINTS_ACCEPTED")
    print("CLOSED_30_PRIME_POSITIVE_CONTROL_RATIO",control)
    print("FINITE_INTERNAL_ROOT_SUPPORT_PRODUCT_STRICTLY_BELOW",T)
    print("ANY_ACTUAL_H2_ODD_E_SUPPORT_MUST_HAVE_PRIME_GT_100000")
    print("EXTERNAL_PARENT_CASE_NOT_BOUNDED_HERE")
    print("ORIGINAL_H2_A_UPPER_BOUND_UNPROVED")

if __name__=="__main__":
    main()
