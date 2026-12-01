#!/usr/bin/env python3
"""Independent reader of the root certificate; does not import its generator."""
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json

T = {1: Q(1), 2: Q(4, 7), 3: Q(1, 7), 4: Q(11, 14)}


def factor25(n):
    u = v = 0
    while n % 2 == 0:
        u += 1
        n //= 2
    while n % 5 == 0:
        v += 1
        n //= 5
    return u, v, n


def smooth_by_integer_stripping(limit):
    result = []
    for n in range(2, limit + 1, 2):
        u, v, rem = factor25(n)
        if rem == 1 and (u + v) % 2 == 1:
            result.append(n)
    return result


def frac(record):
    return Q(record["numerator"], record["denominator"])


def main():
    root = Path(__file__).resolve().parent.parent / "root"
    cert_path = root / "exact_forest_potential_certificate.json"
    data = json.loads(cert_path.read_text())
    h = data["cutoff"]
    assert h == 100000
    # Trial division, independently of the generator's Eratosthenes sieve.
    small_primes = []
    for n in range(2, isqrt(h) + 1):
        if all(n % p for p in small_primes if p * p <= n):
            small_primes.append(n)
    def prime(n):
        return n >= 2 and all(n % p for p in small_primes if p * p <= n)
    ordinary = {q for q in range(7, h + 1, 6) if prime(q)}
    theta = {int(q): Q(*value) for q, value in data["potential_certificate"].items()}
    assert set(theta) == ordinary and len(theta) == 4784
    multipliers = smooth_by_integer_stripping(2 * (h + 1))
    assert len(multipliers) == 36
    def value(p):
        return theta[p] if p <= h else T[p % 5]
    transitions = 0
    for q in sorted(ordinary):
        assert Q(1, q + 1) <= theta[q] <= T[q % 5] <= 1
        candidates = [Q(1, q + 1)]
        for m in multipliers:
            p = m * q - 1
            if p % 5 == 0 or (p <= h and p not in ordinary):
                continue
            candidate = (1 + value(p)) / m
            assert candidate <= theta[q]
            candidates.append(candidate)
            transitions += 1
        assert theta[q] == max(candidates)
        assert Q(1, h + 1) <= theta[q]
    assert transitions == data["constraints_checked"] == 159189

    # Independently enumerate leaves by factoring each ordinary prime's p+1.
    leaves = []
    for q in sorted(ordinary):
        u, v, rem = factor25(q + 1)
        if rem == 1:
            assert (u + v) % 2 == 1
            leaves.append((q, u, v))
    assert len(leaves) == data["leaves_below_cutoff"] == 20
    assert leaves == [(r["prime"], r["u"], r["v"]) for r in data["leaves"]]
    finite_product = Q(4, 3) * prod(Q(q + 1) / (q - theta[q]) for q, _, _ in leaves)
    assert finite_product == frac(data["finite_leaf_product"])
    for row in data["leaves"]:
        q = row["prime"]
        assert frac(row["theta"]) == theta[q]
        assert frac(row["factor"]) == Q(q + 1) / (q - theta[q])

    # Tail partition by u; the generator instead partitions by v.
    u_cut = 1
    while 2 ** u_cut <= h + 1:
        u_cut += 1
    reciprocal_tail = Q(0)
    for u in range(1, u_cut):
        v = 0 if u % 2 else 1
        while 2 ** u * 5 ** v <= h + 1:
            v += 2
        reciprocal_tail += Q(25, 24 * 2 ** u * 5 ** v)
    first_odd = u_cut if u_cut % 2 else u_cut + 1
    first_even = u_cut if u_cut % 2 == 0 else u_cut + 1
    reciprocal_tail += Q(25, 24) * Q(4, 3 * 2 ** first_odd)
    reciprocal_tail += Q(5, 24) * Q(4, 3 * 2 ** first_even)
    assert reciprocal_tail == Q(271369, 4608000000)
    assert reciprocal_tail == frac(data["smooth_reciprocal_tail"])
    epsilon = Q(2 * (h + 2), h) * reciprocal_tail
    assert epsilon == Q(4522907123, 38400000000000) < 1
    assert epsilon == frac(data["tail_factor_excess_sum_bound"])
    tail_factor = 1 / (1 - epsilon)
    assert tail_factor == frac(data["tail_product_upper_bound"])
    cap = finite_product * tail_factor
    assert cap == frac(data["universal_forest_upper_bound"]) < Q(401, 200)
    source_target = Q(2) / ((1 + Q(1, 2 ** 14)) * (1 + Q(1, 5 ** 41)))
    assert source_target == frac(data["target_a14_e41"])
    mandatory_leaves = [q for q, _, _ in leaves
                        if cap / (Q(q + 1) / (q - theta[q])) < source_target]
    assert mandatory_leaves == data["mandatory_leaves_a14_e41"] == [7, 19, 31, 79, 127, 199, 499]

    threshold = source_target / cap
    mandatory = set(mandatory_leaves)
    queue = list(mandatory_leaves)
    edges = []
    alternatives = {}
    saved = data["necessary_structure_a14_e41"]
    assert threshold == frac(saved["local_factor_lower_bound"])
    saved_rows = {row["child"]: row for row in saved["local_alternatives"]}
    while queue:
        q = queue.pop(0)
        tq = value(q)
        root_factor = 1 - tq / q
        branch_factor = root_factor * (1 + Q(1, (2 * q - 1) ** 2))
        row = saved_rows[q]
        assert frac(row["theta"]) == tq
        assert frac(row["root_factor_upper_bound"]) == root_factor
        assert frac(row["branch_factor_upper_bound"]) == branch_factor
        assert row["root_excluded"] == (root_factor < threshold)
        assert row["branch_excluded"] == (branch_factor < threshold)
        if root_factor >= threshold or branch_factor >= threshold:
            continue
        denominator = tq - (1 - threshold) * q
        assert denominator > 0
        bound = 2 * threshold / denominator
        max_m = bound.numerator // bound.denominator
        assert max_m == row["unary_multiplier_upper_bound"]
        remaining = []
        for m in smooth_by_integer_stripping(max_m):
            p = m * q - 1
            if p % 5 == 0 or (p <= h and not prime(p)):
                continue
            eta = m * (q - tq) / (p - value(p))
            if eta >= threshold:
                remaining.append((p, m, eta))
        assert remaining
        assert [(p, m) for p, m, _ in remaining] == [
            (r["parent"], r["multiplier"]) for r in row["remaining_unary_candidates"]]
        for (p, m, eta), r in zip(remaining, row["remaining_unary_candidates"]):
            assert frac(r["eta_upper_bound"]) == eta
            assert r["parent_primality_checked"] == (p <= h)
        if len(remaining) == 1:
            p, m, _ = remaining[0]
            edges.append((p, q, m))
            if p not in mandatory:
                mandatory.add(p)
                queue.append(p)
        else:
            alternatives[q] = [(p, m) for p, m, _ in remaining]
    assert sorted(mandatory) == saved["forced_vertices_excluding_3"]
    assert edges == [(r["parent"], r["child"], r["multiplier"]) for r in saved["forced_unary_edges"]]
    assert len(edges) == 8
    assert alternatives == {61: [(487, 8), (1951, 32), (3049, 50)]}
    forced = {3} | mandatory
    valuation_cost = sum(factor25(p + 1)[0] for p in forced)
    assert len(forced) == 16 and valuation_cost == 38
    assert all(p not in forced and factor25(p + 1)[0] >= 1
               for p, _ in alternatives[61])
    assert min(a for a in range(valuation_cost + 1, 100) if a % 4 == 2) == 42
    note = (root / "EXACT_FOREST_POTENTIAL.md").read_text()
    for x in [cap.numerator, cap.denominator, finite_product.numerator,
              finite_product.denominator, source_target.numerator,
              source_target.denominator]:
        assert str(x) in note
    sources = [root / "EXACT_FOREST_POTENTIAL.md", root / "exact_forest_potential.py", cert_path]
    result = dict(
        status="INDEPENDENT_EXACT_FOREST_AUDIT_ACCEPTED",
        independent_algorithms=["trial division instead of sieve", "smooth integers by factor stripping", "geometric tail by u rather than v", "full final-potential constraints", "independent forced-structure reconstruction"],
        potential_count=len(theta), unary_constraints_checked=transitions,
        exact_smooth_tail=[reciprocal_tail.numerator, reciprocal_tail.denominator],
        mandatory_leaves=mandatory_leaves, forced_unary_edges=edges,
        multiple_parent_alternatives=alternatives,
        forced_vertex_count=len(forced), forced_2_budget=valuation_cost,
        a_lower_bound=42,
        root_source_sha256={p.name: sha256(p.read_bytes()).hexdigest() for p in sources},
        limitations=["odd-e only", "necessary alternatives, not existence", "universal cap remains above two", "no Lean kernel execution"],
    )
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
