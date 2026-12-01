#!/usr/bin/env python3
"""Exact 47-prime mock forest: even COMMON source-root order compatibility
does not establish the original H2 unitary-perfect balance.

All 47 odd primes form a closed, collision-free successor forest.
All 14 roots can be sourced with ONE fixed a,e satisfying every
DISPLAYED original H2 exponent filter. Its exact product lies between
the previous finite-prefix target K=2(1-beta) and 2.

NOT an actual unitary-perfect n: the TRUE sources also force other
primes, some selected nonroots already lie in a source, and 2/5-adic
budgets fail. No conjecture is disproved or solved.
Verification uses ONLY exact standard-library integer arithmetic.
"""
from math import isqrt,lcm,prod
from collections import defaultdict
from fractions import Fraction
P=(3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,
   823,997,1249,1279,1459,1993,1999,2503,2539,9739,12799,
   15991,19477,20479,24979,31981,38953,49957,51199,63949,
   72949,102397,125149,126949,255847,317599,409579,635197,
   639949,819157)
ROOTS=(3,823,1993,38953,49957,63949,72949,102397,125149,
       126949,255847,635197,639949,819157)
A=3149241772646884164364116498962973363834
E=5841817
H2_D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
A_BANNED=(5,7,9,19)
E_BANNED=(3,5,7,11,13,19,29,31,37,43,61,67)
K=Fraction(817383079353887,409600000000000)
EXACT_RATIO=Fraction(
 12379400392853802748991242240000000000000000000000000000000000000,
 6191044562869833471992969629213982983215278521458774502472942823)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factor(n):
    original=n;out=[];d=2
    while d*d<=n:
        if n%d:d+=1;continue
        k=0
        while n%d==0:n//=d;k+=1
        out.append((d,k));d+=1
    if n>1:out.append((n,1))
    assert original==prod(q**k for q,k in out)
    assert all(prime(q) for q,k in out)
    return tuple(out)

def order(base,p):
    k=p-1
    for q,_ in factor(k):
        while k%q==0 and pow(base,k//q,p)==1:k//=q
    assert pow(base,k,p)==1
    assert all(pow(base,k//q,p)!=1 for q,_ in factor(k))
    return k

def vp(n,p):
    j=0
    while n%p==0:n//=p;j+=1
    return j

def main():
    assert len(P)==len(set(P))==47
    assert all(prime(p) and p!=5 and (p==3 or p%3==1) for p in P)
    parents={p:[] for p in P}
    for p in P:
        for q,k in factor(p+1):
            if q in (2,5):continue
            assert k==1 and q in parents and q<p,(p,q,k)
            parents[q].append(p)
            assert len(parents[q])==1
    assert tuple(p for p in P if not parents[p])==ROOTS
    roots2=[];roots5=[]
    for q in ROOTS:
        o2,o5=order(2,q),order(5,q)
        m2=o2//4 if o2%4==0 and (o2//4)%2==1 else 0
        m5=o5//2 if o5%2==0 and (o5//2)%2==1 else 0
        ok2=m2>0 and all(m2%d for d in A_BANNED)
        ok5=m5>0 and all(m5%d for d in E_BANNED)
        assert ok2!=ok5,(q,o2,o5)
        (roots2 if ok2 else roots5).append((q,m2 if ok2 else m5))
    assert (len(roots2),len(roots5))==(11,3)
    assert A==2*lcm(*(m for _,m in roots2))
    assert E==lcm(*(m for _,m in roots5))
    assert A%4==2 and E%6==1 and E>=41 and E%8!=0
    assert all(E%(2*d)!=d for d in H2_D)
    assert all(E%d for d in (11071,11497,18013))
    assert A%6 not in (3,5) and A%10!=5 and A%14!=7
    assert all(A%2**(k+1)!=2**k for k in (
        2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
        21,22,23,25,26,27,28,29,30,31,32))
    for q,_ in roots2:
        assert pow(2,A,q)==q-1 and pow(5,E,q)!=q-1
    for q,_ in roots5:
        assert pow(5,E,q)==q-1 and pow(2,A,q)!=q-1
    value=prod(Fraction(p+1,p) for p in P)
    assert value==EXACT_RATIO and K<value<2
    # Source EXHAUSTION fails: 277 is forced by a source,
    # but it is not even a member of the mock P.
    assert 277 not in parents and prime(277)
    assert pow(2,A,277)==276 or pow(5,E,277)==276
    # Source uniqueness fails: 13 already has a parent 103.
    assert parents[13] and pow(2,A,13)==12
    cost2=sum(vp(p+1,2) for p in P)
    cost5=sum(vp(p+1,5) for p in P)
    assert cost2==127 and cost5==37 and cost2<A and cost5<E
    print("EXACT_COMMON_A_E_SOURCE_COMPATIBLE_47_PRIME_FOREST_ACCEPTED")
    print("ROOTS",len(ROOTS),"SOURCE2",len(roots2),"SOURCE5",len(roots5))
    print("COMMON_EXPONENTS_A_AND_E",A,E)
    print("EXACT_LOCAL_PRODUCT",value)
    print("LOCAL_PRODUCT_BETWEEN_K_AND_2",K<value<2)
    print("MISSING_SOURCE_PRIME_277_AND_DUPLICATED_NONROOT_13")
    print("DYADIC_BUDGET",cost2,"REQUIRED",A)
    print("FIVE_SUCCESSOR_BUDGET",cost5,"REQUIRED",E)
    print("NOT_AN_H2_SOLUTION_OR_UPPER_BOUND")

if __name__=="__main__":
    main()
