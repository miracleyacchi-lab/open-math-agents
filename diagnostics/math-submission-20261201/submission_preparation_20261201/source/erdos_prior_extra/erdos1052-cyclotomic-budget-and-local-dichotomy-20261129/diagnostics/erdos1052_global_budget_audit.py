#!/usr/bin/env python3
"""Erdos1052 H2 exact Lean-exclusion and forest-budget audit, stdlib only.
No unconditional solution to the original open H2 is claimed.
"""
from fractions import Fraction
from math import gcd, prod, isqrt
from decimal import Decimal, localcontext

D=(5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)
R=(2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32)
L=(11497,18013,11071)
CERT={(11497,1):45989,(11497,2):735809,(11497,4):1011737,
      (18013,1):4935563,(18013,2):72053,(18013,4):288209,
      (11071,1):2435621,(11071,2):974249,(11071,4):1771361}

def prime_trial(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def fac_small(n):
    out={};p=2;orig=n
    while p*p<=n:
        if n%p: p+=1;continue
        k=0
        while n%p==0:n//=p;k+=1
        out[p]=k;p+=1
    if n>1:out[n]=1
    assert prod(q**k for q,k in out.items())==orig
    return out

def v(n,p):
    j=0
    while n%p==0:n//=p;j+=1
    return j

# Lucas/Pratt recursive primality certificate for 4*5^39 - 1.
# (g, complete prime factorization of n-1)
PRATT={
3:(2,{2:1}),5:(2,{2:2}),7:(3,{2:1,3:1}),11:(2,{2:1,5:1}),
13:(2,{2:2,3:1}),23:(5,{2:1,11:1}),29:(2,{2:2,7:1}),
47:(5,{2:1,23:1}),53:(2,{2:2,13:1}),
61:(2,{2:2,3:1,5:1}),97:(5,{2:5,3:1}),197:(2,{2:2,7:2}),
241:(7,{2:4,3:1,5:1}),283:(3,{2:1,3:1,47:1}),
991:(6,{2:1,3:2,5:1,11:1}),1783:(10,{2:1,3:4,11:1}),
3539:(2,{2:1,29:1,61:1}),4729:(17,{2:3,3:1,197:1}),
7079:(7,{2:1,3539:1}),14159:(13,{2:1,7079:1}),
188999:(13,{2:1,53:1,1783:1}),
4067599:(6,{2:1,3:1,29:1,97:1,241:1}),
18110774130392214853:(6,{2:2,3:1,7:1,283:1,991:1,188999:1,4067599:1}),
7275957614183425903320312499:(3,{2:1,3:1,4729:1,14159:1,18110774130392214853:1}),
}
def lucas_prime(n,verified):
    if n in verified:return
    a,F=PRATT[n]
    assert prod(p**k for p,k in F.items())==n-1
    for p in F:lucas_prime(p,verified)
    assert pow(a,n-1,n)==1
    assert all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in F)
    verified.add(n)

def check_exclusions():
    assert [t for t in range(2,45) if t not in R]==[20,24]+list(range(33,45))
    for a in (2**20,2**24,2**33):
        e=46
        assert e>=41 and e%8 and all(e%l for l in L)
        assert all(e%(2*d)!=d for d in D)
        assert a%6 not in (3,5) and a%10!=5 and a%14!=7
        assert all(a%2**(r+1)!=2**r for r in R)
        print("EXPONENT_ONLY_SURVIVOR",a,e)
    for l in L:
        assert prime_trial(l)
        for b in (1,2,4):
            m=CERT[l,b]
            assert prime_trial(m) and m%3==2
            assert pow(5,b*l,m)==m-1
            k=2*b*l
            assert pow(5,k,m)==1
            assert pow(5,k//2,m)!=1 and pow(5,k//l,m)!=1
            print("LEAN_ODD_DIVISOR_CERT",l,b,m,k)
    assert 5**6+1==2*13*601 and prime_trial(601)
    assert (13+1)%7==(601+1)%7==0
    # Odd e starts at 43; tau=1 from the upstream odd-e support lemma.
    # Even e starts at 44 since e=42 is excluded with d=6; tau<=2.
    assert 43%6==1 and 42%(2*6)==6
    assert min(e-1 for e in range(41,100) if e%2 and e%6==1)==42
    assert min(e-2 for e in range(41,100) if e%2==0 and all(e%(2*d)!=d for d in D))==42
    print("ORIGINAL_H2_FIVE_SUCCESSOR_VALUATION_GE42_ACCEPTED")

def check_known(a,e,P):
    P=set(P);parents={};trees={}
    roots=(set(fac_small(2**a+1))|set(fac_small(5**e+1)))-{2,5}
    for p in P:
        fs=fac_small(p+1)
        children=[q for q in fs if q not in (2,5)]
        assert all(fs[q]==1 and q in P and q<p for q in children)
        for q in children:
            assert q not in parents
            parents[q]=p
        trees[p]=children
    assert P-set(parents)==roots
    total=set()
    for g in roots:
        T=set();stack=[g]
        while stack:
            p=stack.pop()
            assert p not in T
            T.add(p);stack.extend(trees[p])
        assert not total.intersection(T)
        total|=T
        U=sum(v(p+1,2) for p in T)
        V=sum(v(p+1,5) for p in T)
        assert prod((Fraction(p+1,p) for p in T),start=Fraction(1))==Fraction(2**U*5**V,g)
        print("TREE_TELESCOPE_ACCEPTED",a,e,g,U,V)
    assert total==P
    assert sum(v(p+1,2) for p in P)==a
    assert sum(v(p+1,5) for p in P)==e-v(2**a+1,5)

def check_low_abundance():
    Q=4*5**39-1
    assert Q==7275957614183425903320312499
    verified={2};lucas_prime(Q,verified)
    assert len(verified)==25
    assert Q%3==1 and Q+1==2**2*5**39
    assert prime_trial(499) and 499+1==2**2*5**3
    P=(3,499,Q)
    assert sum(v(p+1,5) for p in P)==42
    assert sum(v(p+1,2) for p in P)==6
    assert all(p==3 or p%3==1 for p in P)
    abund=prod((Fraction(p+1,p) for p in P),start=Fraction(1))
    assert abund < Fraction(27,20)
    # Stronger: (a,e)=(6,43) passes the H2 exponent-only restrictions
    # AND satisfies BOTH the 2- and 5-adic budgets; the forest still
    # fails SOURCE EXHAUSTION because 13 | 2^6+1, but 13 is omitted.
    a_mock,e_mock=6,43
    assert e_mock>=41 and e_mock%6==1 and e_mock%8 and all(e_mock%l for l in L)
    assert all(e_mock%(2*d)!=d for d in D)
    assert a_mock%6 not in (3,5) and a_mock%10!=5 and a_mock%14!=7
    assert all(a_mock%2**(r+1)!=2**r for r in R)
    assert sum(v(p+1,2) for p in P)==a_mock
    assert v(2**a_mock+1,5)+sum(v(p+1,5) for p in P)==e_mock
    assert (2**a_mock+1)%13==0 and 13 not in P
    required=Fraction(2**(a_mock+1),2**a_mock+1)*Fraction(5**e_mock,5**e_mock+1)
    assert abund != required
    print("EXACT_BOTH_VALUATION_BUDGETS_WITH_MISSING_SOURCE_13_ACCEPTED",a_mock,e_mock)
    with localcontext() as ctx:
        ctx.prec=60
        print("PRATT_CERTIFIED_LARGE_PRIME",Q)
        print("LOCAL_SINGLE_LEAF_V5",39)
        print("LOCAL_SINGLE_LEAF_LOG",ctx.ln(Decimal(Q+1)/Decimal(Q)))
        print("THREE_ROOT_LOCAL_FOREST_V5",42)
        print("THREE_ROOT_LOCAL_FOREST_ABUNDANCY",Decimal(abund.numerator)/Decimal(abund.denominator))
    print("BUDGET_ALONE_DOES_NOT_FORCE_ABUNDANCY_TO_TWO_ACCEPTED")

if __name__=="__main__":
    check_exclusions()
    for a,e,P in ((2,1,(3,)),(6,1,(3,7,13)),
                   (18,4,(3,7,11,13,19,37,79,109,157,313))):
        check_known(a,e,P)
    check_low_abundance()
    print("H2_GLOBAL_BUDGET_AUDIT_ALL_ACCEPTED")
    print("ORIGINAL_H2_UNIFORM_DYADIC_BOUND_REMAINS_OPEN")
