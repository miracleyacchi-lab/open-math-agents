#!/usr/bin/env python3
"""Exact audit of forced 13 and 19 in the 3-sourced Erdős 1052 H2 branch.

The mathematical infinite-forest proof is in the companion .md note.
Finite integer/rational regression is not a Lean proof or a H2 solution.
"""
from fractions import Fraction
from math import isqrt, prod

CASES = ((19, 2_000, Fraction(47,25), Fraction(1,20)),
         (13, 50_000, Fraction(1961,1000), Fraction(11,1000)))

def prime(n):
    return n >= 2 and all(n % j != 0 for j in range(2, isqrt(n)+1))

def factor(n):
    original=n; out=[]; j=2
    while j*j <= n:
        if n%j:
            j+=1; continue
        v=0
        while n%j == 0:
            n//=j; v+=1
        out.append((j,v)); j+=1
    if n>1: out.append((n,1))
    assert prod(p**v for p,v in out)==original and all(prime(p) for p,v in out)
    return tuple(out)

def admissible_dfs(p, omitted):
    seen=set()
    def visit(q):
        if q in seen or q==omitted or not prime(q) or (q!=3 and q%3!=1):
            return False
        seen.add(q)
        for r,v in factor(q+1):
            if r in (2,5): continue
            if v!=1 or not visit(r): return False
        return True
    return visit(p)

def admissible_dp(limit, omitted):
    # Bottom-up full disjoint descendant closures; separate from DFS.
    D={3:frozenset((3,))}
    for p in range(7,limit+1,2):
        if p==omitted or not prime(p) or p%3!=1: continue
        s={p}; ok=True
        for q,v in factor(p+1):
            if q in (2,5): continue
            if v!=1 or q not in D or not s.isdisjoint(D[q]):
                ok=False; break
            s.update(D[q])
        if ok: D[p]=frozenset(s)
    return tuple(sorted(D))

def leaf_bound(B):
    # 4 sum_(h>=1,t>=0,h+t odd,2^h*5^t>B) 1/(2^h*5^t)
    T=1
    while 5**T<=B: T+=1
    out=[]
    for t in range(T):
        h=max(1,(B//5**t).bit_length())
        if (h+t)%2!=1: h+=1
        out.append(Fraction(16,3*2**h*5**t))
    out.append(Fraction(35 if T%2 else 55,18*5**T))
    return sum(out,Fraction(0)),tuple(out)

def required(a,e):
    return Fraction(2**(a+1),2**a+1)*Fraction(5**e,5**e+1)

def check_case(omitted,B,small_bound,beta_bound):
    S=admissible_dp(B,omitted)
    independent=tuple(p for p in range(3,B+1,2)
                      if admissible_dfs(p,omitted))
    assert S==independent and omitted not in S and S[0]==3
    small=prod([Fraction(p+1,p) for p in S])
    leaf,blocks=leaf_bound(B)
    beta=Fraction(2*(len(S)-1),B)+leaf
    assert small<small_bound and beta<beta_bound<1
    U=small/(1-beta)
    short=small_bound/(1-beta_bound)
    assert U<short<required(7,6)
    print(f"NO_{omitted}_PRIME_COUNT",len(S))
    print(f"NO_{omitted}_INDEPENDENT_DFS_DP_ACCEPTED")
    print(f"NO_{omitted}_PREFIX_PRODUCT_LT",small_bound)
    print(f"NO_{omitted}_LEAF_BLOCKS",blocks)
    print(f"NO_{omitted}_EXACT_RECIPROCAL_TAIL",beta)
    print(f"NO_{omitted}_UNIFORM_PRODUCT_LT",short)
    return len(S),beta

def main():
    assert required(7,6)==Fraction(2_000_000,1_007_877)
    count19,beta19=check_case(*CASES[0])
    count13,beta13=check_case(*CASES[1])
    assert count19==38 and beta19==Fraction(32161,720000)
    assert count13==263 and beta13==Fraction(12548179,1152000000)
    assert Fraction(188,95)<Fraction(1961,989)<required(7,6)
    # Exact modular certificate for unique 19-source obstruction:
    assert pow(2,9,19)==18 and pow(2,18,19)==1
    assert pow(2,6,19)!=1 and pow(2,2,19)!=1
    assert pow(5,9,19)==1 and pow(5,3,19)!=1
    # For q≡37(mod57), the first 3 positive terms are 37,94,151.
    assert 37%19==18 and 37%3==1
    assert 94%19==18 and 94%3==1
    assert 151%19==18 and 151%3==1
    assert not prime(94)
    print("THREE_SOURCED_GLOBAL_13_AND_19_FORCING_EXACT_AUDIT_ACCEPTED")
    print("ORIGINAL_ERDOS1052_H2_STILL_OPEN")

if __name__=="__main__":
    main()
