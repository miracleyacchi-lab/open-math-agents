#!/usr/bin/env python3
"""Exact controls for five_source.md; Python standard library only."""
from collections import Counter
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import json


def factor(n):
    original = n
    ans = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            ans[d] = ans.get(d, 0)+1
            n //= d
        d += 1
    if n > 1:
        ans[n] = ans.get(n, 0)+1
    assert prod(p**k for p, k in ans.items()) == original
    return ans


def complete_source(n):
    source = factor(n)
    visits = Counter({p:k for p,k in source.items() if p not in (2,5)})
    if any(k != 1 for k in visits.values()):
        return {"collision":"source multiplicity", "source":source}
    roots = sorted(visits)
    todo = roots[:]
    children = {}
    H = T = 0
    while todo:
        p = todo.pop()
        successor = factor(p+1)
        ordinary = {q:k for q,k in successor.items() if q not in (2,5)}
        for q,k in ordinary.items():
            visits[q] += k
            if visits[q] != 1:
                return {"collision":"successor multiplicity", "prime":q,
                        "parent":p, "source":source}
            todo.append(q)
        children[p] = sorted(ordinary)
        H += successor.get(2,0)
        T += successor.get(5,0)
    return {"source":source, "roots":roots, "children":children,
            "leaves":sorted(p for p,ch in children.items() if not ch),
            "H":H, "T":T}


def divisors(n):
    return [d for d in range(1,n+1) if n%d == 0]


def packets(B, v):
    out = {}
    for d in divisors(v):
        previous = prod(out[c] for c in out if d%c == 0)
        q,r = divmod(B**d+1, previous)
        assert r == 0
        out[d] = q
    assert prod(out.values()) == B**v+1
    return out


def poly_mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out


def main():
    base = {}
    expected = {
        1:({3:[]},[3],2,0),
        2:({13:[7],7:[]},[7],4,0),
        4:({313:[157],157:[79],79:[]},[79],6,1),
    }
    for b, (children, leaves, H, T) in expected.items():
        row = complete_source(5**b+1)
        assert "collision" not in row
        assert (row["children"],row["leaves"],row["H"],row["T"]) == (children,leaves,H,T)
        base[b] = row
    source_collision = complete_source(5**3+1)
    successor_collision = complete_source(5**6+1)
    assert source_collision["collision"] == "source multiplicity"
    assert successor_collision["collision"] == "successor multiplicity"
    assert successor_collision["prime"] == 7
    # A shared factor between two cyclotomic packets is forbidden, not a
    # reason to count two roots with the same prime label.
    overlap = packets(25, 13)
    assert overlap[1]%13 == 0 and overlap[13]%13 == 0
    assert (pow(5,26,13**2)+1)%(13**2) == 0

    # The base-five Aurifeuillean split is on the minus source. Substituting
    # -x gives a sum of squares for the plus-source packet Phi_10(x).
    a5 = poly_mul([1,3,1],[1,3,1])
    b5 = [0]+[5*c for c in poly_mul([1,1],[1,1])]
    b5 += [0]*(len(a5)-len(b5))
    assert [x-y for x,y in zip(a5,b5)] == [1,1,1,1,1]
    a10 = poly_mul([1,-3,1],[1,-3,1])
    b10 = [0]+[5*c for c in poly_mul([-1,1],[-1,1])]
    b10 += [0]*(len(a10)-len(b10))
    assert [x+y for x,y in zip(a10,b10)] == [1,-1,1,-1,1]
    assert factor(521) == {521:1} and 521 == 11**2+20**2
    assert 781 == 11*71 == 41**2-30**2

    packet_controls = 0
    for b in (1,2,4):
        B = 5**b
        for v in range(1,66,2):
            rows = packets(B,v)
            assert rows[1] == B+1
            for d,N in rows.items():
                if d>1:
                    assert N>1 and N%2 == 1 and N%5 != 0
            if v>1:
                Q = (B**v+1)//(B+1)
                assert Q>1 and Q%4 == 1 and Q%5 == 1
            packet_controls += 1

    balances = []
    for a,e,P in [
        (2,1,{3}),
        (6,1,{3,7,13}),
        (18,4,{3,7,11,13,19,37,79,109,157,313}),
    ]:
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P) == 2**(a+1)*5**e*prod(P)
        two = complete_source(2**a+1)
        five = complete_source(5**e+1)
        assert "collision" not in two and "collision" not in five
        assert set(two["children"]).isdisjoint(five["children"])
        assert set(two["children"])|set(five["children"]) == P
        assert two["H"]+five["H"] == a
        for row in (two,five):
            L = len(row["leaves"])
            r = len(row["roots"])
            assert L-r == sum(max(0,len(ch)-1) for ch in row["children"].values())
        balances.append({"a":a,"e":e,"L2":len(two["leaves"]),"L5":len(five["leaves"])})

    result = {
        "ok":True,
        "scope":"Exact controls; the universal paper proof is not a finite scan",
        "base_closures":base,
        "source_collision_example":source_collision,
        "successor_collision_example":successor_collision,
        "cyclotomic_packet_controls":packet_controls,
        "aurifeuillean_polynomial_identities_checked":2,
        "aurifeuillean_plus_packet_control":{"Phi10_at_5":521,"is_prime":True},
        "packet_odd_parameter_range":[1,65],
        "packet_bases":[5,25,625],
        "shared_packet_factor_example":{"b":2,"v":13,"shared_ordinary_prime":13},
        "known_balance_controls":balances,
        "L5_ge_three_for_all_H2_proved":False,
        "original_h2_proved":False,
    }
    Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"ok":True,"packet_controls":packet_controls,
                      "base_one_leaf_exponents":[1,2,4],
                      "original_h2_proved":False},indent=2))


if __name__ == "__main__":
    main()
