#!/usr/bin/env python3
"""Exact all-tail Graham certificate; standard library only."""
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
import json


def ratio(x):
    return {"numerator":x.numerator,"denominator":x.denominator}


def spf_table(n):
    s = list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if s[p] == p:
            for k in range(p*p,n+1,p):
                if s[k] == k:
                    s[k] = p
    return s


def factors(n,s):
    out = {}
    while n>1:
        p = s[n]
        out[p] = out.get(p,0)+1
        n //= p
    return out


def smooth_tail(B):
    """Exact sum 2/(2^h 5^t) over h>=1,t>=0,2^h5^t>B+1."""
    t,p5 = 0,1
    terms = []
    total = Q(0)
    while 2*p5 <= B+1:
        h = 1
        while 2**h*p5 <= B+1:
            h += 1
        term = Q(4,2**h*p5)
        total += term
        terms.append({"t":t,"first_h":h,"sum_over_h":ratio(term)})
        t += 1
        p5 *= 5
    remaining = Q(5,2*p5)
    total += remaining
    return total,{"terms":terms,"remaining_t_from":t,"remaining_sum":ratio(remaining)}


def ordered_prefix(B,s,sources):
    sources = set(sources)
    closure,children,minleaf,pathprod,paths = {},{},{},{},{}
    for p in range(3,B+1,2):
        if p == 5 or s[p] != p or (p != 3 and p%3 != 1):
            continue
        ff = factors(p+1,s)
        ch = {q:k for q,k in ff.items() if q not in (2,5)}
        nodes = {p}
        for q,k in ch.items():
            if k != 1 or q not in closure or not nodes.isdisjoint(closure[q]):
                break
            nodes.update(closure[q])
        else:
            if not (nodes-{p}).isdisjoint(sources):
                continue
            closure[p] = frozenset(nodes)
            children[p] = tuple(sorted(ch))
            if not ch:
                minleaf[p] = p
                pathprod[p] = Q(p+1,p)
                paths[p] = [p]
            else:
                q = min(ch,key=lambda z:minleaf[z])
                minleaf[p] = minleaf[q]
                pathprod[p] = Q(p+1,p)*pathprod[q]
                paths[p] = [p]+paths[q]
    best,bestpath = {},{}
    for p,l in minleaf.items():
        if pathprod[p] > best.get(l,Q(0)):
            best[l] = pathprod[p]
            bestpath[l] = paths[p]
    leaves = sorted(p for p,ch in children.items() if not ch)
    assert leaves == sorted(best)
    for l,path in bestpath.items():
        assert path[-1] == l
        assert all(minleaf[p] == l for p in path)
        assert all(q in children[p] for p,q in zip(path,path[1:]))
        assert prod(Q(p+1,p) for p in path) == best[l]
    S,tail = smooth_tail(B)
    assert S<1
    prefix = prod(best.values())
    upper = prefix*Q(B+2,B)**len(best)/(1-S)
    return {
        "B":B,"source_constraints":sorted(sources),
        "admissible_vertices":len(closure),"small_leaves":leaves,
        "maximizing_paths":[{"leaf":l,"path":bestpath[l],"product":ratio(best[l])} for l in leaves],
        "prefix_product":ratio(prefix),"tail_sum":ratio(S),
        "tail_geometric_certificate":tail,"global_upper":ratio(upper),
    },upper


def correction_controls():
    s = spf_table(2**18+2)
    rows = []
    for a,e,P in [
        (2,1,{3}),
        (6,1,{3,7,13}),
        (18,4,{3,7,11,13,19,37,79,109,157,313}),
    ]:
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P) == 2**(a+1)*5**e*prod(P)
        ch = {p:{q:k for q,k in factors(p+1,s).items() if q not in (2,5)} for p in P}
        incoming = {q:0 for q in P}
        for p,cc in ch.items():
            for q,k in cc.items():
                assert k == 1 and q in P
                incoming[q] += 1
        assert all(i<=1 for i in incoming.values())
        roots = sorted(p for p,i in incoming.items() if not i)
        source_roots = {p for p in factors(2**a+1,s) if p not in (2,5)}|{p for p in factors(5**e+1,s) if p not in (2,5)}
        assert set(roots) == source_roots
        leaves = sorted(p for p,cc in ch.items() if not cc)
        correction = Q(1)
        for p,cc in ch.items():
            if cc:
                ff = factors(p+1,s)
                M = 2**ff.get(2,0)*5**ff.get(5,0)
                rho = Q(M*prod(q-1 for q in cc),p-1)
                assert 0<rho<=1
                assert (rho == 1) == (len(cc) == 1 and M == 2)
                correction *= rho
        F = prod(Q(p+1,p) for p in P)
        right = prod(Q(g-1,g) for g in roots)*prod(Q(l+1,l-1) for l in leaves)*correction
        assert F == right
        rows.append({"a":a,"e":e,"roots":roots,"leaves":leaves,
                     "F":ratio(F),"internal_correction":ratio(correction)})
    return rows


def main():
    pure = Q(4,3)*Q(16,15)/(1-Q(1,48))
    mixed_sum = Q(2,3)*Q(5,24)+Q(4,3)*Q(1,24)
    assert pure == Q(1024,705) and mixed_sum == Q(7,36)
    no_three = pure/(1-mixed_sum)
    assert no_three == Q(12288,6815)
    assert no_three < Q(400,221)
    assert Q(400,221) == Q(2**5,2**4+1)*Q(5**2,5**2+1)
    prior_pure = Q(4,3)*Q(16,15)*Q(64,63)/(1-Q(1,3072))
    assert prior_pure == Q(4194304,2902095)
    assert 2**11-1 == 23*89
    assert mixed_sum-Q(1,10)-Q(1,25) == Q(49,900)
    prior_mixed = Q(10,9)/(1-Q(49,900))
    assert prior_mixed == Q(1000,851)
    prior_no_three = prior_pure*prior_mixed
    assert prior_no_three == Q(4194304000,2469682845)
    assert prior_no_three < Q(17,10) < no_three

    B = 10000
    s = spf_table(B+1)
    source13,U13 = ordered_prefix(B,s,(13,))
    unrestricted,U0 = ordered_prefix(B,s,())
    assert len(source13["small_leaves"]) == 14
    assert U13 < Q(199,100)
    assert Q(199,100) < Q(2**9,2**8+1)*Q(5**41,5**41+1)
    assert U0>2  # This certificate does not close the general case.

    weights = []
    for w in range(1,101):
        count = sum(1 for h in range(1,w+1) for t in range(w//2+1) if h+2*t<=w)
        assert count == (w+1)**2//4
        # Weight one gives the integer 1, not an ordinary prime leaf.
        possible_terminal_count = count-1
        weights.extend([w]*(possible_terminal_count-len(weights)))
    W = 0
    for L,w in enumerate(weights,1):
        W += w
        assert 2*L <= W
        assert 64*L**3 <= 81*W**2

    result = {
        "ok":True,
        "no_three_global_upper":ratio(no_three),
        "prior_PR44_stronger_no_three_upper":ratio(prior_no_three),
        "comparison_R_4_2":ratio(Q(400,221)),
        "source13_no_bad_prime_certificate":source13,
        "no_bad_prime_without_source13_control":unrestricted,
        "exact_root_correction_controls":correction_controls(),
        "weight_count_controls_through":100,
        "smallest_weight_cube_controls":len(weights),
        "leaf_cube_bound_constant":ratio(Q(81,64)),
        "source13_gap_already_implied_by_prior_global_followup":True,
        "all_tail_ranges_accounted_for":True,
        "original_h2_proved":False,
    }
    Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"ok":True,"source13_global_upper_decimal":float(U13),
                      "no_source13_control_decimal":float(U0),
                      "no_three_upper_decimal":float(no_three),
                      "all_tail_ranges_accounted_for":True,
                      "original_h2_proved":False},indent=2))


if __name__ == "__main__":
    main()
