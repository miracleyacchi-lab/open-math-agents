#!/usr/bin/env python3
"""Exact arithmetic controls for even-a/e 3-support structure in H2.

Under original squarefree odd-support balance and a,e both even:
  - 3 divides neither source;
  - if 3 in P, its unique predecessor b is 2 mod 3;
  - 9 cannot divide b+1, hence b mod 9 is 2 or 5;
  - |P| even iff b mod 9 is 2;
  - b divides 2^a+1 iff v5(2^a+1) is even;
  - b never divides 5^e+1.
The universal implications are proved arithmetically in the
accompanying research note; finite checks are positive controls,
NOT general theorem proofs or an H2 upper bound.
"""
from math import isqrt,prod

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factor(n):
    assert n>=1
    original=n;d=2;out=[]
    while d*d<=n:
        if n%d:
            d+=1;continue
        k=0
        while n%d==0:
            n//=d;k+=1
        out.append((d,k));d+=1
    if n>1:out.append((n,1))
    assert prod(q**k for q,k in out)==original
    assert all(prime(q) for q,k in out)
    return out

def vp(n,p):
    j=0
    while n%p==0:j+=1;n//=p
    return j

def source_tests():
    for a in (2,4,6,10,14,18,22):
        assert a%2==0
        v=2**a+1
        fac=factor(v)
        f=vp(v,5)
        bad=[p for p,k in fac if p not in (2,5) and p%3==2]
        # Source factorization has an exact mod-3 parity, whether or
        # not this exponent can belong to any actual balance.
        assert len(bad)%2 == (1-f%2),(a,f,fac,bad)
        assert all(k==1 for p,k in fac if p not in (2,5))
        if len(bad)>1:
            # The parent no_pair_bad theorem would exclude this exponent.
            assert a==14 and bad==[29,113]
            print("TWO_SOURCE_ALREADY_FORBIDDEN_BY_TWO_BAD_PRIMES",a,bad)
        else:
            assert len(bad)==(1 if f%2==0 else 0)
            print("TWO_SOURCE_BAD_ROOT_PARITY_CONTROL",a,f,bad)
    for e in (2,4,6,8):
        fac=factor(5**e+1)
        bad=[q for q,k in fac if q!=2 and q%3==2]
        # As e is even, (5^e+1)/2 is 1 mod 3. Bad prime
        # factors occur in an even number, so a nonempty pair
        # is an immediate obstruction to the actual balance.
        assert e%2==0 and len(bad)%2==0
        assert all(k==1 for q,k in fac if q not in (2,5))
        if bad:
            assert e==8 and bad==[17,11489]
            print("FIVE_SOURCE_ALREADY_FORBIDDEN_BY_TWO_BAD_PRIMES",e,bad)
        else:
            print("EVEN_FIVE_SOURCE_HAS_NO_BAD_ODD_PRIMES",e,fac)

def known_unitary_perfect_control():
    a,e=18,4
    P=(3,7,11,13,19,37,79,109,157,313)
    assert all(prime(p) for p in P)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    bad=tuple(p for p in P if p%3==2)
    assert bad==(11,)
    b=bad[0]
    assert b%9==2 and len(P)%2==0
    assert 3 not in [p for p,k in factor(2**a+1)]
    assert 3 not in [p for p,k in factor(5**e+1)]
    assert vp(2**a+1,5)==1
    assert (2**a+1)%b !=0 and (5**e+1)%b !=0
    assert (109+1)%b==0 and (b+1)%3==0
    print("KNOWN_BIG_UNITARY_PERFECT_BAD_PRIME_CONTROL",a,e,b,
          "bad_mod9",b%9,"support_cardinality",len(P))

if __name__=="__main__":
    source_tests()
    known_unitary_perfect_control()
    print("EVEN_EVEN_THREE_PREDECESSOR_ARITHMETIC_CONTROLS_ACCEPTED")
    print("NOT_A_LEAN_PROOF_OR_A_UNIFORM_BOUND_ON_A")
