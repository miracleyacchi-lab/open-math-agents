#!/usr/bin/env python3
"""Exact arithmetic for uniform all-parity prime-tail compactness of Erdős 1052.
The original H2 uniform upper bound remains UNSOLVED. This is NOT a Lean proof.
"""
from fractions import Fraction
from math import prod, isqrt


def count_primes(B):
    sieve = bytearray(b"\x01") * (B + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(B) + 1):
        if sieve[p]:
            sieve[p*p:B+1:p] = b"\x00" * ((B-p*p)//p+1)
    return sum(sieve)


def smooth_leaf_reciprocal_tail(B):
    """Exact 4 * sum_{h>=1,t>=0, 2^h*5^t>B} 1/(2^h*5^t).
    The infinite t tail is summed as a geometric series, never truncated.
    """
    assert B >= 3
    T = 0
    while 5**T <= B:
        T += 1
    result = Fraction(0)
    for t in range(T):
        f = 5**t
        h = max(1, (B//f).bit_length())
        assert 2**h*f > B and (h==1 or 2**(h-1)*f <= B)
        result += Fraction(4, 2**(h-1)*f)
    result += Fraction(5, 5**T)
    return result



def smooth_leaf_tail_by_h(B):
    """Independent exact sum, reversing the infinite h,t summation order."""
    H=1
    while 2**H<=B:
        H+=1
    result=Fraction(0)
    for h in range(1,H):
        t=0
        while 2**h * 5**t<=B:
            t+=1
        # Inner geometric t-series gives (5/4)*5^-t.
        result+=Fraction(5,2**h*5**t)
    # For all h>=H, the entire t>=0 series is permitted.
    result+=Fraction(10,2**H)
    return result

def beta(B):
    return Fraction(2*count_primes(B),B)+smooth_leaf_reciprocal_tail(B)


def exact_balance(a,e,P):
    return ((2**a+1)*(5**e+1)*prod(p+1 for p in P)
            == 2**(a+1)*5**e*prod(P))



def ordinary_children(p):
    """Full small-number factorization; discard distinguished primes 2 and 5."""
    x=p+1
    out=[]
    d=2
    while d*d<=x:
        if x%d:
            d+=1
            continue
        if d not in (2,5):
            out.append(d)
        while x%d==0:
            x//=d
        d+=1
    if x>1 and x not in (2,5):
        out.append(x)
    return tuple(out)


def check_finite_graph(P):
    supported=set(P)
    parents={}
    leaves=[]
    for p in P:
        children=ordinary_children(p)
        if not children:
            leaves.append(p)
        for q in children:
            assert q in supported and q<p
            assert q not in parents
            parents[q]=p
    for p in P:
        q=p
        while ordinary_children(q):
            q=ordinary_children(q)[0]
            assert q<p
        assert q in leaves
    lengths=[]
    for ell in leaves:
        q=ell
        depth=1
        while q in parents:
            q=parents[q]
            depth+=1
            assert depth<=len(P)
        lengths.append(depth)
    max_chain=max(lengths,default=0)
    mersenne_count=sum(1 for ell in leaves if ((ell+1)&ell)==0)
    plus_five_count=sum(1 for ell in leaves if (ell+1)%5==0)
    for ell in leaves:
        v=ell+1
        while v%2==0: v//=2
        while v%5==0: v//=5
        assert v==1
    return tuple(sorted(leaves)),max_chain,mersenne_count,plus_five_count

def check():
    B_values=(100,1000,10000,100000,1000000)
    upper=[]
    for B in B_values:
        leaf=smooth_leaf_reciprocal_tail(B)
        assert leaf==smooth_leaf_tail_by_h(B)
        bound=beta(B)
        assert leaf>0 and bound>=leaf
        upper.append(bound)
        print(f"B={B} pi_B={count_primes(B)} leaf_tail={leaf} "
              f"beta={bound} beta_decimal={float(bound):.9f}")
    assert all(upper[i]>upper[i+1] for i in range(len(upper)-1))
    assert upper==[
        Fraction(277,400),
        Fraction(5873,16000),
        Fraction(1597149,6400000),
        Fraction(49230973,256000000),
        Fraction(8041050021,51200000000),
    ]
    controls=((2,1,(3,)), (6,1,(3,7,13)),
              (18,4,(3,7,11,13,19,37,79,109,157,313)))
    for a,e,P in controls:
        assert exact_balance(a,e,P)
        for B in B_values:
            actual=sum((Fraction(1,p) for p in P if p>B),Fraction(0))
            assert actual<=beta(B)
        leaves,depth,m,plus=check_finite_graph(P)
        assert plus<=e and len(P)<=(m+e)*depth
        print("KNOWN_CONTROL_ACCEPTED",a,e,len(P),
              "terminal_leaves",leaves,"max_chain",depth,"mersenne_leaves",m)
    for e in range(1,7):
        for P in ((),(3,),(3,7,13),(3,7,11,13,19,37)):
            H=Fraction(5**e+1,5**e)*prod(Fraction(p+1,p) for p in P)
            assert H!=2
    print("INFINITE_LIMIT_UNIFORM_TAIL_EXACT_AUDIT_ACCEPTED")
    print("ORIGINAL_ERDOS1052_H2_UNIFORM_A_BOUND_REMAINS_OPEN")


if __name__=="__main__":
    check()
