#!/usr/bin/env python3
"""Exact audits for the fixed-e leaf/forest reduction in Erdos 1052.

Standard library only. These are finite arithmetic controls and exact
identities, NOT a proof of the full fixed-e finiteness claim or of H2.

The local star and chain examples are deliberately not asserted to satisfy
complete source coverage or the original balance. In particular the
7223544607 star cannot even be a dyadic source root (its order of 2 is odd).

Historical context for ancestor/leaf product estimates:
S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part (1989),
https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf
The exact root/branch slack identity here is derived directly in the note.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod
import json


def prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def factor(n):
    assert n >= 1
    out = {}
    for d in (2, 5):
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
    d = 3
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def abundance(P):
    return prod((F(p + 1, p) for p in P), start=F(1))


def forest(P):
    P = set(P)
    assert all(prime(p) and p not in (2, 5) for p in P)
    children, A, U, V, supplier = {}, {}, {}, {}, {}
    for p in sorted(P):
        fs = factor(p + 1)
        U[p], V[p] = fs.get(2, 0), fs.get(5, 0)
        assert U[p] >= 1
        A[p] = 2**U[p] * 5**V[p]
        children[p] = {q for q in fs if q not in (2, 5)}
        assert all(fs[q] == 1 and q in P and q < p for q in children[p])
        assert A[p] * prod(children[p]) == p + 1
        for q in children[p]:
            assert q not in supplier, ("collision", q, supplier.get(q), p)
            supplier[q] = p
    roots = P - supplier.keys()
    leaves = {p for p in P if not children[p]}
    branch = {p for p in P if len(children[p]) >= 2}
    marked_five = {p for p in P if V[p]}
    total_V = sum(V.values())
    assert len(marked_five) <= total_V
    assert len(leaves) == len(roots) + sum(len(children[p])-1 for p in branch)
    positive_leaves = {p for p in leaves if V[p] > 0}
    mersenne_leaves = leaves - positive_leaves
    assert len(positive_leaves) <= total_V
    for p in mersenne_leaves:
        assert p == 2**U[p] - 1 and prime(U[p])

    root_factor = prod((F(g-1, g) for g in roots), start=F(1))
    leaf_factor = prod((F(l+1, l-1) for l in leaves), start=F(1))
    slack = {}
    for p in P - leaves:
        slack[p] = F(A[p] * prod(q-1 for q in children[p]), p-1)
        assert 0 < slack[p] <= 1
        assert (slack[p] == 1) == (A[p] == 2 and len(children[p]) == 1)
    exact = root_factor * leaf_factor * prod(slack.values(), start=F(1))
    assert abundance(P) == exact
    assert abundance(P) <= root_factor * leaf_factor <= leaf_factor

    marked = roots | leaves | branch | marked_five
    assert len(marked) <= 2*len(leaves) + total_V
    @lru_cache(None)
    def chain_length(p):
        if p in marked:
            return 0
        assert len(children[p]) == 1 and V[p] == 0 and p not in roots
        return 1 + chain_length(next(iter(children[p])))
    height = max((chain_length(p) for p in P), default=0)
    assert len(P-marked) <= height * (len(marked)-len(roots))
    assert len(P) <= (2*len(leaves)+total_V)*(height+1)

    return dict(P=sorted(P), roots=sorted(roots), leaves=sorted(leaves),
                mersenne_leaves=sorted(mersenne_leaves),
                positive_five_leaves=sorted(positive_leaves),
                U=sum(U.values()), V=total_V, F=str(abundance(P)),
                root_factor=str(root_factor), leaf_potential=str(leaf_factor),
                internal_slacks={str(p):str(slack[p]) for p in sorted(slack)},
                marked_vertices=len(marked), longest_unmarked_chain=height)


def closure(source):
    """Full deterministic closure, used only for small known positive controls."""
    fs = factor(source)
    todo = []
    seen_suppliers = {}
    for p, v in fs.items():
        if p not in (2, 5):
            assert v == 1
            todo.append(p)
            seen_suppliers[p] = "source"
    result = set()
    while todo:
        p = todo.pop()
        assert p not in result
        result.add(p)
        for q, v in factor(p+1).items():
            if q in (2, 5):
                continue
            assert v == 1 and q not in seen_suppliers
            seen_suppliers[q] = p
            todo.append(q)
    return result


def exact_order_two(p, order):
    assert prime(p) and (p-1) % order == 0
    assert pow(2, order, p) == 1
    assert all(pow(2, order//q, p) != 1 for q in factor(order))
    return order


def mersenne_bounds():
    # A prime M_r requires r prime. Beyond r=7, r=9 is not prime,
    # and r=11 gives 2047=23*89. Hence every remaining Mersenne
    # exponent is an odd integer >=13.
    assert 2**11-1 == 23*89
    assert not prime(9)
    potential_tail_sum = F(1, 2**12) / (1-F(1, 4))
    direct_tail_sum = F(1, 2**13) / (1-F(1, 4))
    assert potential_tail_sum == F(1, 3072)
    assert direct_tail_sum == F(1, 6144)
    potential = F(4,3)*F(16,15)*F(64,63)/(1-potential_tail_sum)
    direct = F(8,7)*F(32,31)*F(128,127)/(1-direct_tail_sum)
    assert potential == F(4194304,2902095) < F(3,2)
    assert direct == F(201326592,169294937) < F(6,5)
    M = [2**r-1 for r in (3,5,7,13,17,19)]
    assert all(prime(p) for p in M)
    assert abundance(M) < direct
    assert prod((F(p+1,p-1) for p in M), start=F(1)) < potential
    # Every odd-exponent Mersenne prime has odd order of 2.
    for r in (3,5,7,13,17,19):
        p = 2**r-1
        assert exact_order_two(p,r) == r
        assert all(pow(2,a,p) != p-1 for a in range(r))
    return dict(excluding_three_direct_upper=str(direct),
                excluding_three_leaf_potential_upper=str(potential),
                including_three_direct_upper=str(F(4,3)*direct),
                including_three_leaf_potential_upper=str(2*potential))


def leaf_tail_bound(B,V):
    """All component leaves >B, at most V positive-five leaves.

    The Mersenne tail is bounded by all odd exponents beginning at r.
    Product(1-x) >=1-sum(x) gives a rational upper bound.
    """
    assert isinstance(B,int) and B >= 3 and V >= 0
    r = 3
    while 2**r-1 <= B:
        r += 2
    xsum = F(8, 3*2**r)
    assert xsum < 1 and xsum < F(8,3*(B+1))
    # Every ordinary prime leaf >B is >=B+1.
    # (l+1)/(l-1) <= (B+2)/B.
    return (1/(1-xsum)) * F(B+2,B)**V


def no_three_forest_bound():
    """Uniform bound for every complete forest not containing the prime 3.

    A mixed leaf 2^u*5^v-1 (u,v>=1) requires u+v odd: otherwise it
    is a multiple of 3 larger than 3. Sum x=2/(2^u*5^v) over this
    entire parity class. Separate the leaf 19 and remove composite 49.
    Combining this with the Mersenne potential controls all ancestors.
    No bound on the total five-adic valuation is used here.
    """
    even_u = F(1,4)/(1-F(1,4))
    odd_u = F(1,2)/(1-F(1,4))
    even_v = F(1,25)/(1-F(1,25))
    odd_v = F(1,5)/(1-F(1,25))
    all_mixed_parameters = 2*(even_u*odd_v + odd_u*even_v)
    assert all_mixed_parameters == F(7,36)
    assert prime(19) and 49 == 7**2 and not prime(49)
    remaining_parameters = all_mixed_parameters - F(1,10) - F(1,25)
    assert remaining_parameters == F(49,900)
    mixed_potential = F(10,9)/(1-remaining_parameters)
    assert mixed_potential == F(1000,851)
    mersenne_potential = F(4194304,2902095)
    all_leaf_potential = mersenne_potential * mixed_potential
    assert all_leaf_potential == F(4194304000,2469682845) < F(17,10)
    return dict(mixed_leaf_potential_upper=str(mixed_potential),
                no_three_forest_upper=str(all_leaf_potential),
                simple_strict_upper="17/10")


def no_three_k9_budget_exclusion():
    """A concrete exact consequence, with no large-a assumption.

    For a genuine solution, a = U2+U5 >= m = U5. Therefore
    F(S2) = (5^k/2^m)/(1+2^-a) >= 5^k/(2^m+1).
    A nonempty no-3 forest has a strictly subunit root factor in its
    leaf identity, so F(S2) is strictly below the universal leaf bound.
    The empty forest also satisfies that strict bound (its product is 1).
    For k=9, m=floor(log2(5^9))=20, the lower bound is too large.
    """
    k, m = 9, 20
    upper_num, upper_den = 4194304000, 2469682845
    assert 2**m < 5**k < 2**(m+1)
    lower = F(5**k, 2**m+1)
    upper = F(upper_num, upper_den)
    cross_left = 5**k * upper_den
    cross_right = upper_num * (2**m+1)
    assert lower == F(1953125,1048577) > upper
    assert cross_left == 4823599306640625
    assert cross_right == 4398050705408000
    assert cross_left-cross_right == 425548601232625 > 0
    return dict(k=k, m=m, abundance_lower=str(lower),
                forest_upper=str(upper),
                displayed_upper_numerator=upper_num,
                displayed_upper_denominator=upper_den,
                cross_left=cross_left, cross_right=cross_right,
                positive_difference=cross_left-cross_right,
                conclusion="k=9 is impossible for a genuine solution with 3 not in S2")


def main():
    examples = []
    for a,e,n in [(2,1,60),(6,1,87360),
                  (18,4,146361946186458562560000)]:
        S2,S5 = closure(2**a+1),closure(5**e+1)
        assert not S2 & S5
        P = S2 | S5
        assert n == 2**a * 5**e * prod(P)
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P) == 2**(a+1)*5**e*prod(P)
        # Empty S2 for n=60 is allowed.
        examples.append(dict(a=a,e=e,S2=forest(S2),S5=forest(S5)))
    print(json.dumps({"known_complete_source_controls":examples},indent=2))
    print("EXACT_LEAF_ROOT_SLACK_IDENTITIES_ACCEPTED")

    star3 = forest({55117,7,31,127})
    assert star3["V"] == 0 and star3["U"] == 16
    assert len(star3["roots"]) == 1 and len(star3["leaves"]) == 3
    assert exact_order_two(55117,6124) == 6124
    assert pow(2,3062,55117) == 55116
    assert star3["F"] == str(F(65536,55117))
    star4 = forest({7223544607,7,31,127,8191})
    assert star4["V"] == 0 and len(star4["leaves"]) == 4
    assert 7223544607 % 8 == 7
    assert pow(2,(7223544607-1)//2,7223544607) == 1
    assert ((7223544607-1)//2) % 2 == 1
    chain = forest({41149,823,103,13,7})
    assert chain["V"] == 2 and chain["U"] == 11
    assert len(chain["roots"]) == len(chain["leaves"]) == 1
    assert pow(2,20574,41149) == 41148
    print(json.dumps({"local_controls_not_full_balance":{
        "three_leaf_partial_dyadic_source":star3,
        "four_leaf_not_a_dyadic_source_root":star4,
        "one_leaf_five_vertex_chain":chain}},indent=2))
    print("LOCAL_CONTROLS_ARE_NOT_ASSERTED_TO_SOLVE_E")
    print("LEAF_MARKING_AND_UNARY_CHAIN_CONTROLS_ACCEPTED")

    print(json.dumps({"mersenne_bounds":mersenne_bounds()},indent=2))
    print(json.dumps({"universal_no_three_bound":no_three_forest_bound()},indent=2))
    print("UNIVERSAL_NO_THREE_FOREST_UPPER_BOUND_ACCEPTED")
    print(json.dumps({"no_three_k9_budget_exclusion":no_three_k9_budget_exclusion()},indent=2))
    print("K9_EXCLUDED_WHEN_THREE_ABSENT_FROM_S2")
    tails = []
    for B in (100,1000,10000,1000000):
        bound = leaf_tail_bound(B,42)
        assert bound > 1
        tails.append(dict(B=B,V=42,rational_upper=str(bound)))
    assert leaf_tail_bound(1000000,42) < F(10001,10000)
    # The single Mersenne leaf 8191 also obeys its component bound.
    assert abundance({8191}) <= leaf_tail_bound(1000,0)
    print(json.dumps({"uniform_large_leaf_bounds":tails},indent=2))
    print("MERSENNE_AND_FIXED_FIVE_BUDGET_LEAF_TAILS_ACCEPTED")
    print("FIXED_E_FOREST_AUDIT_COMPLETED_NOT_A_PROOF_OF_FULL_FIXED_E_FINITENESS")


if __name__ == "__main__":
    main()

