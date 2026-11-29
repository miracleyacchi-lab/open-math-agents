#!/usr/bin/env python3
"""Exact audit: uniform vertex-product tails without a leaf-count bound.

THEOREM. Let S be a finite complete successor forest of distinct odd
primes other than 5. Every vertex q satisfies
    q+1 = 2^u(q) * 5^v(q) * product(children(q)), u(q)>=1,
and every child has at most one parent. Put V=sum(v(q)). For integer
X>=3 and R=floor(log2(X+1)),
    sum(1/p for p in S if p>X)
      < epsilon(X,V) = 2*(V+R-1)/X + 4/2^R.
Hence log product(1+1/p for p in S if p>X) < epsilon(X,V).
For fixed V, epsilon tends to zero independently of the numbers of
roots, leaves, branches, and vertices, and independently of all heights.

PROOF. Choose one child at every nonleaf. Retained edges have indegree
and outdegree at most one, and every nonleaf retains one outgoing edge.
They therefore partition all vertices into paths, each terminating at
one original leaf. Paths and original leaves are in bijection.
Along a path read upward, q_(j+1)>=2*q_j-1. If its first vertex above
X is Q, then q_j>=2^j*(Q-1)+1, so its reciprocal sum is strictly below
2/(Q-1)<=2/X. There are at most V mixed leaves (positive v).
Every other leaf is 2^r-1, with r prime. The small ones have 2<=r<=R,
so there are at most R-1. For a larger Mersenne leaf, the entire path
has reciprocal sum <2/(2^r-2)<=4/2^r. Summing over every integer
r>=R+1 gives 4/2^R. Adding these three contributions proves the bound.

The proof does not assume infinitely many or finitely many Mersenne
primes. It gives continuity of abundance products under pointwise
subsequential convergence at fixed V; it does NOT imply finite support,
finitely many branches in a limit, irrationality of every limit, H2,
or general fixed-e finiteness.

All numeric checks below use integers and Fraction. Prime checks are
complete trial division. Local controls are explicitly not asserted
to satisfy the original global balance.
"""

from fractions import Fraction as F
from math import isqrt, prod
import json


def prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    return all(n % d for d in range(3, isqrt(n)+1, 2))


def factor(n):
    assert n >= 1
    fs = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            fs[d] = fs.get(d,0)+1
            n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        fs[n] = fs.get(n,0)+1
    return fs


def forest_data(P):
    P = set(P)
    assert all(prime(p) and p not in (2,5) for p in P)
    children, valuations, supplier = {}, {}, {}
    for q in sorted(P):
        fs = factor(q+1)
        assert fs.get(2,0) >= 1
        valuations[q] = fs.get(5,0)
        children[q] = {p for p in fs if p not in (2,5)}
        for p in children[q]:
            assert p in P and fs[p] == 1 and p < q
            assert p not in supplier
            supplier[p] = q
        assert q+1 == 2**fs[2] * 5**valuations[q] * prod(children[q])
    leaves = {p for p in P if not children[p]}
    for p in leaves:
        if valuations[p] == 0:
            assert (p+1) & p == 0
            r = (p+1).bit_length()-1
            assert p == 2**r-1 and prime(r)
    return children, valuations, leaves


def retained_paths(P, children, leaves, choose):
    """Paths are listed from the original leaf upward to their new top."""
    retained_parent = {}
    for q in sorted(P):
        if children[q]:
            p = choose(children[q])
            assert p not in retained_parent
            retained_parent[p] = q
    paths = []
    seen = set()
    for leaf in sorted(leaves):
        path = [leaf]
        while path[-1] in retained_parent:
            path.append(retained_parent[path[-1]])
        assert not seen.intersection(path)
        seen.update(path)
        assert all(b >= 2*a-1 for a,b in zip(path,path[1:]))
        assert all(children[q] for q in path[1:])
        paths.append(path)
    assert seen == set(P)
    assert len(paths) == len(leaves)
    assert {path[0] for path in paths} == leaves
    return paths


def epsilon(X,V):
    assert isinstance(X,int) and X >= 3 and isinstance(V,int) and V >= 0
    R = (X+1).bit_length()-1
    assert 2**R <= X+1 < 2**(R+1)
    return R, F(2*(V+R-1),X)+F(4,2**R)


def audit_tail(P, children, valuations, leaves, choose, X):
    V = sum(valuations.values())
    R, bound = epsilon(X,V)
    paths = retained_paths(P,children,leaves,choose)
    mixed_count = small_mersenne_count = 0
    actual_tail = F(0)
    for path in paths:
        leaf = path[0]
        tail = [p for p in path if p > X]
        reciprocal = sum((F(1,p) for p in tail),start=F(0))
        actual_tail += reciprocal
        assert reciprocal < F(2,X)
        if tail:
            Q = tail[0]
            assert Q-1 >= X
            assert all(p >= 2**j*(Q-1)+1 for j,p in enumerate(tail))
            assert reciprocal < F(2,Q-1) <= F(2,X)
        if valuations[leaf] > 0:
            mixed_count += 1
        elif leaf <= X:
            r = (leaf+1).bit_length()-1
            assert 2 <= r <= R
            small_mersenne_count += 1
        else:
            r = (leaf+1).bit_length()-1
            assert r >= R+1 and tail == path
            assert reciprocal < F(2,2**r-2) <= F(4,2**r)
    assert mixed_count <= V
    assert small_mersenne_count <= R-1
    assert actual_tail == sum((F(1,p) for p in P if p>X),start=F(0))
    assert actual_tail < bound
    tail_product = prod((F(p+1,p) for p in P if p>X),start=F(1))
    if bound < 1:
        # Since log(product)<=sum(1/p)<bound, the rational consequence
        # product < 1/(1-bound) also follows without evaluating logs.
        assert tail_product < 1/(1-bound)
    return dict(X=X,R=R,V=V,reciprocal_sum=str(actual_tail),
                epsilon=str(bound),tail_product=str(tail_product))


def main():
    controls = {
        "empty_forest": set(),
        "prime_three_singleton": {3},
        "complete_S2_a6_e1": {7,13},
        "complete_S2_a18_e4": {3,7,11,13,19,37,109},
        "complete_S5_a18_e4": {79,157,313},
        "local_three_leaf_star": {55117,7,31,127},
        "local_four_leaf_star_not_dyadic_source": {7223544607,7,31,127,8191},
        "local_one_leaf_chain": {41149,823,103,13,7},
        "partial_S2_a22_not_global_solution": {7,19,151,199,397,2113},
    }
    output = []
    for name,P in controls.items():
        children, valuations, leaves = forest_data(P)
        selections = {}
        for label,choose in (("minimum_child",min),("maximum_child",max)):
            paths = retained_paths(P,children,leaves,choose)
            tails = [audit_tail(P,children,valuations,leaves,choose,X)
                     for X in (3,7,31,1000,10**6)]
            selections[label] = dict(paths=paths,tails=tails)
        output.append(dict(control=name,P=sorted(P),leaves=sorted(leaves),
                           selections=selections))
    print(json.dumps({"finite_forest_controls":output},indent=2))
    print("RETAINED_PATHS_PARTITION_ALL_VERTICES_BY_ORIGINAL_LEAVES")
    print("LEAF_COUNT_FREE_RECIPROCAL_TAIL_BOUND_ACCEPTED")

    certificates = []
    for X in (1000,10**6,10**8):
        R,bound = epsilon(X,42)
        certificates.append(dict(X=X,V=42,R=R,epsilon=str(bound),
                                 rational_product_upper=str(1/(1-bound))))
    R,bound = epsilon(10**6,42)
    assert R == 19
    assert bound == F(2*(42+19-1),10**6)+F(4,2**19)
    assert bound < F(13,100000)
    assert 1/(1-bound) < F(100013,100000)
    print(json.dumps({"uniform_exact_tail_certificates":certificates},indent=2))
    print("FOR_X_1000000_V_42_TAIL_PRODUCT_IS_LESS_THAN_1_00013")
    print("NO_MERSENNE_FINITENESS_ASSUMPTION_USED")
    print("LOCAL_PRODUCT_COMPACTNESS_DOES_NOT_PROVE_FINITE_SUPPORT_OR_H2")


if __name__ == "__main__":
    main()
