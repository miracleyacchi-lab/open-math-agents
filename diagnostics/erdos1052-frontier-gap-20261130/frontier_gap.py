"""Exact audit of frontier denominators; Python 3 standard library only.
Usage: python frontier_gap.py replay_fermat_20261130.zip
The archived candidate lists are conditional inputs, not an exhaustive H2 search.
"""
import json, sys, zipfile
from fractions import Fraction as F
from math import isqrt, prod


def factor(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def frontier(S):
    S = set(S)
    owned = set()
    u = v = 0
    for p in sorted(S):
        assert p not in (2, 5) and factor(p) == {p: 1}
        fac = factor(p+1)
        u += fac.pop(2, 0)
        v += fac.pop(5, 0)
        for q, k in fac.items():
            assert k == 1 and q in S and q not in owned
            owned.add(q)
    roots = S-owned
    R = prod(roots)
    B = 2**u*5**v
    D = prod(S)
    assert F(B,R) == prod((F(p+1,p) for p in S), start=F(1))
    assert F(B,R).denominator == R
    return B,R,u,v,D,len(roots)


def epsilon(m):
    return F(4*(m+1)**2+8,2**m)


def gap(B,R,z,G):
    d = 2*R-B
    assert 0 < G <= B < 2*R and z > 0
    N = d*z-B
    assert N > 0 and N % G == 0
    exact = F(2*z,z+1)-F(B,R)
    bound = F(d*G,4*R*R)
    assert exact >= bound
    return exact,bound


def digitcount(x):
    return len(str(x))


def verify_prefix(S,a,e):
    B,R,u,v,D,r = frontier(S)
    assert u <= a and v <= e
    # All genuine exact-balance prefixes are strictly below both source targets.
    for z,G in ((2**a,2**u),(5**e,(2 if S else 1)*5**v)):
        gap(B,R,z,G)
    return B,R,u,v,D,r


def admissible_a(u):
    return u + ((2-u)%4)


def admissible_e(v):
    E = max(41,v+1)
    return E + ((1-E)%6)


def candidate_record(S):
    B,R,u,v,D,r = frontier(S)
    A,E = admissible_a(u),admissible_e(v)
    assert A > 0 and E >= 41
    verify_prefix(S,A,E)
    delta = 2-F(B,R)
    # If the complete prefix is S, the unseen support must account for this
    # much abundancy. The exponent corrections are bounded by these rationals.
    required = delta-F(2,2**A)-F(2,5**E)
    assert required > 0
    m = max(S).bit_length()
    while epsilon(m) >= required:
        m += 1
    # K25 then excludes every completion with no additional prime <= 2^m.
    # This is independent of the tailored previous branch-search majorant.
    gb5 = F((2*R-B)*2*5**v,4*R*R)
    gb2 = F((2*R-B)*2**u,4*R*R)
    old = F(1,4*D*D)
    return dict(size=len(S),frontier_count=r,full_denominator_digits=digitcount(D),
                reduced_denominator_digits=digitcount(R),u=u,v=v,A=A,E=E,
                deficit=str(delta),universal_next_cutoff=2**m,
                weighted_gap_improvement_five_digits=digitcount((gb5/old).numerator//(gb5/old).denominator),
                weighted_gap_improvement_two_digits=digitcount((gb2/old).numerator//(gb2/old).denominator))


def main():
    tests=0
    for R in range(1,65):
        for B in range(1,2*R):
            for b in (2,5):
                for h in range(1,8):
                    z=b**h
                    if (2*R-B)*z <= B: continue
                    G=1
                    while B%(G*b)==0 and z%(G*b)==0: G*=b
                    gap(B,R,z,G);tests+=1
    P={3,7,11,13,19,37,79,109,157,313}
    a,e=18,4
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    controls=0
    for m in range(11):
        S={p for p in P if p<=2**m}
        B,R,u,v,D,r=verify_prefix(S,a,e)
        assert 0<=prod((F(p+1,p) for p in P),start=F(1))-F(B,R)<=epsilon(m)
        controls+=1
    # Genuine two-source partition of the (18,4) control.
    D5={79,157,313}; D2=P-D5
    B2,R2,u2,v2,_,_=frontier(D2)
    B5,R5,u5,v5,_,_=frontier(D5)
    c=factor(2**a+1).get(5,0)
    X,Y=c+v2,u5
    T=F(5**X,2**Y)
    assert 1<T<2
    assert F(B2,R2)*(1+F(1,2**a))==T
    assert F(B5,R5)*(1+F(1,5**e))==2/T
    transfer_controls=0
    for m in range(11):
        for D,target,scale,is_binary in ((D2,T,2**a,True),(D5,2/T,5**e,False)):
            S={p for p in D if p<=2**m}
            B,R,u,v,_,_=frontier(S)
            z=target-F(B,R)
            # Cancellation leaves a positive integer in the numerator.
            lower=F(5**v,2**Y*R) if is_binary else F(2**u,5**X*R)
            assert z>=lower and z<=epsilon(m)+F(2,scale)
            transfer_controls+=1
    with zipfile.ZipFile(sys.argv[1]) as z:
        S=set(json.loads(z.read('prior_result.json'))['prefix'])
        remaining=json.loads(z.read('fermat_result.json'))['remaining']
    assert len(S)==68 and len(set(remaining))==69
    root=candidate_record(S)
    rows=[dict(p=p,**candidate_record(S|{p})) for p in remaining]
    print(json.dumps(dict(status='EXACT_FRONTIER_GAP_AUDIT_ACCEPTED',
        rational_cases=tests,actual_balance_prefix_controls=controls,transfer_prefix_controls=transfer_controls,
        conditional_base=root,conditional_candidates=len(rows),
        cutoff_min=min(r['universal_next_cutoff'] for r in rows),
        cutoff_max=max(r['universal_next_cutoff'] for r in rows),
        new_exclusions=0,rows=rows),indent=2))


if __name__=='__main__':main()
