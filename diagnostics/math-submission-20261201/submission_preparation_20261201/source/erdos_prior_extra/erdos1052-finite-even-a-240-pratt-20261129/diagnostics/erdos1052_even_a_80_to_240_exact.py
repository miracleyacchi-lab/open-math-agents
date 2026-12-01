#!/usr/bin/env python3
"""Exact finite even-a obstruction for 80<=a<=240, conditional on the
published one-repeated-five unitary-perfect balance and 8 not dividing e.

All 81 even values of a and the 3 possible e-parity classes are ruled
out using deterministic integer arithmetic. No SymPy, probabilistic
primality test or floating-point comparison. The large a=128 source
factor has a complete recursive Lucas-Pratt primality certificate.

This does NOT prove the official H2 uniform upper bound on a.
"""
from functools import lru_cache
from math import gcd,isqrt,prod
from collections import deque, Counter

# For each (prime n), a witness g and COMPLETE prime factorization of n-1.
# Sorted recursive verification is an exact Lucas primality certificate.
PRATT = {
    2:(1,()),
    3:(2,((2,1),)),
    5:(2,((2,2),)),
    7:(3,((2,1),(3,1))),
    17:(3,((2,4),)),
    137:(3,((2,3),(17,1))),
    181:(2,((2,2),(3,2),(5,1))),
    449:(3,((2,6),(7,1))),
    823:(3,((2,1),(3,1),(137,1))),
    52673:(3,((2,6),(823,1))),
    1896229:(2,((2,2),(3,2),(52673,1))),
    18533742247:(6,((2,1),(3,3),(181,1),(1896229,1))),
    116503103764643:(2,((2,1),(7,1),(449,1),(18533742247,1))),
    59649589127497217:(3,((2,9),(116503103764643,1))),
}

@lru_cache(None)
def prime_trial(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def check_pratt():
    verified=set()
    for p,(g,fac) in sorted(PRATT.items()):
        if p==2:
            assert fac==()
        else:
            assert 2<=g<p and prod(q**e for q,e in fac)==p-1
            assert all(q in verified and e>=1 for q,e in fac)
            assert pow(g,p-1,p)==1
            assert all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q,e in fac)
        verified.add(p)
    p=59649589127497217
    assert p in verified and pow(2,128,p)==p-1
    assert (p+1)%3==0 and (p+1)%733==0
    assert (733+1)%367==0 and (367+1)%23==0 and (23+1)%3==0
    assert all(prime_trial(q) for q in (733,367,23,3))
    # From p|2^128+1, P must contain p, 733, 367, 23.
    # Then 3|p+1 and 3|23+1 forces 3^2 in successor product.
    print("A128_PRATT_FULLY_FACTORED_LUCAS_CERTIFICATE_ACCEPTED",len(PRATT))
    print("A128_SOURCE_SUCCESSOR_COLLISION_ACCEPTED",p,733,367,23,3)

@lru_cache(None)
def factor(n):
    assert n>0
    original=n;out=[];d=2
    while d*d<=n:
        if n%d:
            d=3 if d==2 else d+2
            continue
        e=0
        while n%d==0:n//=d;e+=1
        out.append((d,e))
        d=3 if d==2 else d+2
    if n>1:out.append((n,1))
    assert prod(p**e for p,e in out)==original
    assert all(prime_trial(p) for p,e in out)
    return tuple(out)

def sieve(limit):
    buf=bytearray(b'\x01')*(limit+1)
    buf[0:2]=b'\x00\x00'
    for p in range(2,isqrt(limit)+1):
        if buf[p]:buf[p*p:limit+1:p]=b'\x00'*((limit-p*p)//p+1)
    return [p for p in range(3,limit+1,2) if buf[p]]

def vp(n,p):
    i=0
    while n%p==0:
        n//=p;i+=1
    return i

def exclude(a,typ,seed,d,roots):
    assert a%2==0 and a>=80 and prime_trial(seed)
    assert pow(5,d,seed)==seed-1
    parent={seed:[("five",d)]}
    queue=deque([seed]);visited=set()
    for p in roots:
        assert prime_trial(p) and p not in (2,5)
        assert pow(2,a,p)==p-1
        if pow(2,a,p*p)==p*p-1:return "SOURCE_SQUARE"
        parent.setdefault(p,[]).append(("two",a))
        queue.append(p)
    while queue:
        p=queue.popleft()
        if len(parent[p])>1:return "DUPLICATE_PRIME"
        if p in visited:continue
        visited.add(p)
        if typ=="odd" and p%3==2:return "ODD_E_FORBIDDEN_MOD3"
        for q,k in factor(p+1):
            if q in (2,5):continue
            if k>1:return "SUCCESSOR_SQUARE"
            parent.setdefault(q,[]).append(("successor",p))
            if len(parent[q])>1:return "DUPLICATE_PRIME"
            queue.append(q)
    budget=sum(vp(p+1,2) for p in visited)
    if budget>a:return "TWO_ADIC_EXCESS"
    if budget==a:
        eforced=vp((1<<a)+1,5)+sum(vp(p+1,5) for p in visited)
        if eforced<5:return "SATURATED_E_LT5"
    return "UNRESOLVED"

def main():
    check_pratt()
    prime_roots=sieve(2_000_000)
    # Extra root certificates just above the small-prime cutoff.
    # These are deterministically trial-divided in exclude().
    extra={106:(15358129,),142:(148587949,),166:(13063537,)}
    reasons={}
    for a in range(80,241,2):
        if a==128:
            reasons[a]=("A128_PRATT_COLLISION",)*3
            continue
        roots=tuple(p for p in prime_roots if p!=5 and pow(2,a,p)==p-1)
        roots+=extra.get(a,())
        assert roots,("NO_CERTIFIED_SOURCE_ROOT",a)
        row=[]
        for typ,seed,d in (("odd",3,1),("e2",13,2),("e4",313,4)):
            result=exclude(a,typ,seed,d,roots)
            assert result!="UNRESOLVED",(a,typ,roots)
            row.append(result)
        reasons[a]=tuple(row)
    assert len(reasons)==81
    print("CHECKED_EVEN_A_80_TO_240=81; PARITY_CLASSES=3; EXCLUDED=243_OF_243")
    print("REASONS",dict(Counter(x for row in reasons.values() for x in row)))
    print("ALL_EVEN_A_80_TO_240_EXACT_CERTIFICATES_ACCEPTED")
    print("IF_8_NOT_DIVIDES_E_AND_E_AT_LEAST_5: COMBINED_WITH_A_2_TO_78_GIVES_A_AT_LEAST_242")

if __name__=="__main__":
    main()
