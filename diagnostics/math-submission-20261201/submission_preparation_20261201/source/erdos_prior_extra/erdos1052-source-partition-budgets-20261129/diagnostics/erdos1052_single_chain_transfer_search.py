#!/usr/bin/env python3
"""Exact source-A prime-chain tree for bounded transfer budget d.

This enumerates a structurally bounded tree, NOT an a-cutoff box. For each
fixed d the independent proof in ERDOS1052_SINGLE_CHAIN_UNIFORM_BOUND_20261129.md shows
the tree is finite. The proof uses irrationality of any infinite prime
chain with only finitely many factors of 5 in its transition multipliers.

Every exact original balance with transfer d and source-A forest empty or
one unbranched chain is contained here. Source-B compatibility is NOT
asserted for a surviving source-A endpoint. This does NOT prove full H2.

Only exact integer arithmetic, Fraction, and deterministic trial division
are used. No probable-prime oracle or numerical optimizer is used.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from math import isqrt
import json
from typing import NamedTuple


class Node(NamedTuple):
    primes: tuple[int, ...]
    value: Fraction
    cost2: int
    cost5: int


def is_prime(n: int) -> bool:
    """A deterministic exhaustive divisor test, without a size cutoff."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    limit = isqrt(n)
    d = 5
    while d <= limit:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def vp(n: int, p: int) -> int:
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def multipliers(q: int, remaining5: int, upper: Fraction):
    """All p=2^s 5^t q-1 <= upper; q=1 denotes a leaf."""
    bound = upper.numerator // upper.denominator
    f5 = 1
    for t in range(remaining5 + 1):
        candidate_plus_one = 2 * f5 * q
        s = 1
        while candidate_plus_one - 1 <= bound:
            p = candidate_plus_one - 1
            if p != 5 and is_prime(p):
                yield p, s, t
            candidate_plus_one *= 2
            s += 1
        f5 *= 5


def audit_node(node: Node, d: int, target: Fraction) -> None:
    """Independent elementary consistency checks on each retained node."""
    assert node.primes
    assert node.cost5 <= d
    assert len(node.primes) == len(set(node.primes))
    assert list(node.primes) == sorted(node.primes)
    value = Fraction(1)
    sum2 = sum5 = 0
    previous = 1
    for p in node.primes:
        s, t = vp(p + 1, 2), vp(p + 1, 5)
        assert s >= 1
        assert p + 1 == 2**s * 5**t * previous
        value *= Fraction(p + 1, p)
        sum2 += s
        sum5 += t
        previous = p
    assert (value, sum2, sum5) == (node.value, node.cost2, node.cost5)
    q = node.primes[-1]
    assert node.value < target <= node.value * Fraction(q, q - 1)


def enumerate_transfer(d: int, *, include_nodes: bool = False) -> dict:
    assert d >= 1
    numerator = 5**d
    b = numerator.bit_length() - 1
    assert 2**b < numerator < 2 ** (b + 1)
    target = Fraction(numerator, 2**b)
    stack: list[Node] = []
    for p, s, t in multipliers(1, d, (target + 1) / (target - 1)):
        value = Fraction(p + 1, p)
        if value < target <= value * Fraction(p, p - 1):
            stack.append(Node((p,), value, s, t))

    count = 0
    max_length = max_prime = max_cost2 = 0
    max_a = b  # Covers the empty P_A case without an unnecessary assumption.
    endpoint_candidates = []
    node_records = []
    if 2**b + 1 == 5**d:
        endpoint_candidates.append({"a": b, "u": d, "chain": []})

    while stack:
        node = stack.pop()
        audit_node(node, d, target)
        count += 1
        q = node.primes[-1]
        a = b + node.cost2
        u = d - node.cost5
        max_length = max(max_length, len(node.primes))
        max_prime = max(max_prime, q)
        max_cost2 = max(max_cost2, node.cost2)
        max_a = max(max_a, a)
        if 2**a + 1 == 5**u * q:
            endpoint_candidates.append({"a": a, "u": u, "chain": list(node.primes)})

        if include_nodes:
            node_records.append({
                "chain": list(node.primes),
                "F": str(node.value),
                "cost2": node.cost2,
                "cost5": node.cost5,
                "a_if_terminal": a,
            })

        # Necessary for a possible next prime p:
        # target <= F * (p+1)/(p-1), hence p <= (target+F)/(target-F).
        upper = (target + node.value) / (target - node.value)
        for p, s, t in multipliers(q, d - node.cost5, upper):
            assert p > q
            value = node.value * Fraction(p + 1, p)
            if value < target <= value * Fraction(p, p - 1):
                stack.append(Node(node.primes + (p,), value, node.cost2 + s, node.cost5 + t))

    result = {
        "d": d,
        "b": b,
        "target_R": str(target),
        "complete_tree": True,
        "nodes": count,
        "max_chain_length": max_length,
        "max_prime": max_prime,
        "max_sourceA_two_cost": max_cost2,
        "safe_a_bound_for_transfer_d_single_chain": max_a,
        "sourceA_endpoint_a_bound": max((item["a"] for item in endpoint_candidates), default=None),
        "no_sourceA_endpoint": not endpoint_candidates,
        "sourceA_endpoint_candidates_only": sorted(endpoint_candidates, key=lambda x: (x["a"], x["chain"])),
    }
    if include_nodes:
        result["nodes_detail"] = node_records
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-d", type=int, default=8)
    parser.add_argument("--include-nodes", action="store_true")
    args = parser.parse_args()
    if args.max_d < 1:
        parser.error("--max-d must be at least 1")
    cumulative_bound = 0
    endpoint_bound = None
    total_nodes = 0
    for d in range(1, args.max_d + 1):
        result = enumerate_transfer(d, include_nodes=args.include_nodes)
        cumulative_bound = max(cumulative_bound, result["safe_a_bound_for_transfer_d_single_chain"])
        total_nodes += result["nodes"]
        if result["sourceA_endpoint_a_bound"] is not None:
            endpoint_bound = max(endpoint_bound or 0, result["sourceA_endpoint_a_bound"])
        print(json.dumps(result, sort_keys=True), flush=True)
    print(json.dumps({
        "max_d": args.max_d,
        "all_trees_complete": True,
        "total_nodes": total_nodes,
        "safe_a_bound_for_d_at_most_max_d_single_chain": cumulative_bound,
        "stronger_sourceA_endpoint_a_bound": endpoint_bound,
        "scope": "Exact balance, d bounded as stated, P_A empty or one unbranched chain only. Full H2 open.",
    }, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
