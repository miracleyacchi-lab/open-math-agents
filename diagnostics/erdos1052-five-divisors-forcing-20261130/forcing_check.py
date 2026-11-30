#!/usr/bin/env python3
"""Exact one-solution Graham certificates, including every large prime.

Standard library only. Run:
    python -I -S research_phase4/forcing_check.py

All decisions use integers/Fraction. Decimal values are display-only.
The output is forcing_certificates.json beside this script.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json


def rational(x):
    return {"numerator": x.numerator, "denominator": x.denominator}


def encode(obj):
    if isinstance(obj, Q):
        return rational(obj)
    if isinstance(obj, dict):
        return {str(k): encode(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [encode(v) for v in obj]
    return obj


@lru_cache(None)
def spf_table(n):
    """Complete least-prime-divisor sieve; no probable-prime tests."""
    table = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if table[p] == p:
            for k in range(p * p, n + 1, p):
                if table[k] == k:
                    table[k] = p
    return table


def factor(n, table):
    out = {}
    while n > 1:
        p = table[n]
        out[p] = out.get(p, 0) + 1
        n //= p
    return out


@lru_cache(None)
def smooth_tail(B):
    """Sum 2/(2^h 5^t) over h>=1,t>=0,h+t odd,2^h 5^t>B+1."""
    assert B >= 3
    total, terms = Q(0), []
    t, p5 = 0, 1
    while 2 * p5 <= B + 1:
        h = 1
        while 2**h * p5 <= B + 1 or (h + t) % 2 == 0:
            h += 1
        # h then advances by 2, giving ratio 1/4.
        term = Q(8, 3 * 2**h * p5)
        total += term
        terms.append({"t": t, "first_h": h, "sum_over_h": term})
        t += 1
        p5 *= 5
    # For even t, sum over odd h is 4/(3*5^t);
    # for odd t, sum over even h is 2/(3*5^t).
    pair = Q(4 if t % 2 == 0 else 2, 3 * p5)
    pair += Q(4 if (t + 1) % 2 == 0 else 2, 15 * p5)
    remainder = pair * Q(25, 24)
    total += remainder
    assert total < 1
    return {
        "B": B,
        "sum": total,
        "terms": terms,
        "remaining_t_from": t,
        "remaining_sum": remainder,
    }


def build_prefix(B, bad, sources, forbidden):
    """All individually admissible descendant closures below B.

    A designated source is parentless. A designated exceptional prime
    bad is required to occur, and all other ordinary primes are 1 mod 3
    except 3. Sources need not exhaust the actual sources.
    """
    assert all(3 <= p <= B for p in sources)
    assert bad is None or 11 <= bad <= B
    table = spf_table(B + 1)
    sources, forbidden = set(sources), set(forbidden)
    closure, children, leafsets = {}, {}, {}
    for p in range(3, B + 1, 2):
        if p == 5 or table[p] != p or p in forbidden:
            continue
        if p != 3 and p != bad and p % 3 != 1:
            continue
        ff = factor(p + 1, table)
        cc = {q: k for q, k in ff.items() if q not in (2, 5)}
        nodes, leaves = {p}, set()
        for q, k in cc.items():
            if k != 1 or q not in closure or not nodes.isdisjoint(closure[q]):
                break
            nodes.update(closure[q])
            leaves.update(leafsets[q])
        else:
            if not (nodes - {p}).isdisjoint(sources):
                continue
            closure[p] = frozenset(nodes)
            children[p] = tuple(sorted(cc))
            leafsets[p] = frozenset(leaves or {p})

    required = sources | (set() if bad is None else {bad})
    missing = sorted(required - closure.keys())
    if missing:
        return {"blocked": True, "reason": "required closure is inadmissible",
                "required_vertices_rejected": missing}

    fixed = set()
    for source in sorted(sources):
        if not fixed.isdisjoint(closure[source]):
            return {"blocked": True, "reason": "designated source closures overlap"}
        fixed.update(closure[source])

    # Presence of bad fixes every incoming edge inside its descendants.
    required_parent = {}
    if bad is not None:
        for p in closure[bad]:
            for q in children[p]:
                assert q not in required_parent
                required_parent[q] = p

    eligible = {}
    for p, nodes in closure.items():
        if nodes & fixed:
            continue
        if any(q in required_parent and required_parent[q] != r
               for r in nodes for q in children[r]):
            continue
        eligible[p] = nodes
    if bad is not None and bad not in eligible:
        return {"blocked": True, "reason": "required exceptional closure conflicts with a source"}

    leaves = sorted(p for p in eligible if not children[p])
    assert all(leafsets[p] <= set(leaves) for p in eligible)
    return {"blocked": False, "closure": eligible, "children": children,
            "leafsets": leafsets, "leaves": leaves, "fixed": sorted(fixed)}


def optimize_prefix(B, bad, graph):
    """Exact maximum of product(prefix)*((B+2)/B)^number_of_prefix_roots.

    Whole descendant closures are packed with disjoint leaf masks.
    A common descendant forces a common leaf, so disjoint leaf masks
    are equivalent to disjoint closures. A required bad prime is
    included in one of the selected closures.
    """
    closure = graph["closure"]
    leafsets, leaves = graph["leafsets"], graph["leaves"]
    index = {p: i for i, p in enumerate(leaves)}
    full = (1 << len(leaves)) - 1
    extension = Q(B + 2, B)
    best, required_options = {}, []
    for p, nodes in closure.items():
        mask = sum(1 << index[l] for l in leafsets[p])
        weight = prod(Q(q + 1, q) for q in nodes) * extension
        if weight > best.get(mask, (Q(0), 0))[0]:
            best[mask] = (weight, p)
        if bad is not None and bad in nodes:
            required_options.append((mask, weight, p))

    by_bit = [[] for _ in leaves]
    for mask, (weight, p) in best.items():
        for i in range(len(leaves)):
            if mask >> i & 1:
                by_bit[i].append((mask, weight, p))
    choices = {}

    @lru_cache(None)
    def maximum(mask):
        if not mask:
            return Q(1)
        first = (mask & -mask).bit_length() - 1
        value, choice = Q(0), None
        for submask, weight, p in by_bit[first]:
            if submask & mask == submask:
                candidate = weight * maximum(mask ^ submask)
                if candidate > value:
                    value, choice = candidate, (submask, p)
        assert choice is not None
        choices[mask] = choice
        return value

    selected = []
    if bad is None:
        value, rest = maximum(full), full
    else:
        value, rest, root = Q(0), full, None
        for mask, weight, p in required_options:
            candidate = weight * maximum(full ^ mask)
            if candidate > value:
                value, rest, root = candidate, full ^ mask, p
        assert root is not None
        selected.append(root)
    while rest:
        mask, p = choices[rest]
        selected.append(p)
        rest ^= mask

    union = set()
    for p in selected:
        assert union.isdisjoint(closure[p])
        union.update(closure[p])
    assert set(leaves) <= union
    assert bad is None or bad in union
    direct = prod(Q(p + 1, p) for p in union) * extension**len(selected)
    assert value == direct
    return {
        "weighted_prefix_maximum": value,
        "selected_roots": sorted(selected),
        "selected_vertices": sorted(union),
        "selected_root_count": len(selected),
        "leaf_count": len(leaves),
        "distinct_leaf_masks": len(best),
        "dynamic_states": maximum.cache_info().currsize,
    }


@lru_cache(None)
def envelope(B, bad=None, sources=(), forbidden=()):
    graph = build_prefix(B, bad, sources, forbidden)
    header = {"B": B, "bad": bad, "parentless_sources": sources,
              "forbidden": forbidden}
    if graph["blocked"]:
        return header | graph
    optimum = optimize_prefix(B, bad, graph)
    fixed_product = prod(Q(p + 1, p) for p in graph["fixed"])
    tail = smooth_tail(B)["sum"]
    upper = fixed_product * optimum["weighted_prefix_maximum"] / (1 - tail)
    description = [(p, sorted(nodes)) for p, nodes in graph["closure"].items()]
    fingerprint = sha256(json.dumps(description, separators=(",", ":")).encode()).hexdigest()
    return header | {
        "blocked": False,
        "fixed_component_vertices": graph["fixed"],
        "fixed_component_product": fixed_product,
        "admissible_vertices": len(graph["closure"]),
        "admissible_closures_sha256": fingerprint,
        "eligible_leaves": graph["leaves"],
        "optimization": optimum,
        "smooth_tail_sum": tail,
        "global_upper": upper,
        "global_upper_decimal_display": float(upper),
    }


R0 = Q(2**15, 2**14 + 1) * Q(5**41, 5**41 + 1)
BASE_B = 100000
REFINED_B = 1000000


def absence_branch(source, forbidden):
    """Complete b-range certificate for one even-e source class."""
    general = envelope(BASE_B, None, (3, source), forbidden)
    if general["blocked"]:
        return {"source": source, "closed": True,
                "reason": "forbidden set contradicts a fixed source component",
                "no_bad_after_chain_removal": general,
                "unexcluded_bad_primes": []}
    upper = general["global_upper"]
    if upper >= R0:
        return {"source": source, "closed": False,
                "reason": "no finite large-b cutoff from this envelope",
                "no_bad_after_chain_removal": general,
                "unexcluded_bad_primes": None}

    threshold = (R0 + upper) / (R0 - upper)
    K = threshold.numerator // threshold.denominator + 1
    assert upper * Q(K + 1, K - 1) < R0
    assert K <= BASE_B
    table = spf_table(BASE_B + 1)
    small = [p for p in range(11, K) if table[p] == p and p % 3 == 2]
    rows, survivors = [], []
    for bad in small:
        row = envelope(BASE_B, bad, (source,), forbidden)
        # Only refine an actual unresolved close comparison.
        if (not row["blocked"] and
                R0 <= row["global_upper"] < R0 + Q(1, 200)):
            row = envelope(REFINED_B, bad, (source,), forbidden)
        excluded = row["blocked"] or row["global_upper"] < R0
        rows.append({"bad": bad, "excluded": excluded, "certificate": row})
        if not excluded:
            survivors.append(bad)
    return {
        "source": source,
        "closed": not survivors,
        "no_bad_after_chain_removal": general,
        "large_bad_from": K,
        "large_bad_upper": upper * Q(K + 1, K - 1),
        "small_bad_primes_exhausted": small,
        "small_bad_cases": rows,
        "unexcluded_bad_primes": survivors,
    }


def absence_test(forbidden):
    forbidden = tuple(sorted(forbidden))
    no_bad = envelope(BASE_B, None, (3,), forbidden)
    no_bad_excluded = no_bad["blocked"] or no_bad["global_upper"] < R0
    branches = [absence_branch(source, forbidden) for source in (13, 313)]
    return {
        "forbidden": forbidden,
        "all_H2_regimes_excluded": no_bad_excluded and all(b["closed"] for b in branches),
        "no_bad_case_excluded": no_bad_excluded,
        "no_bad_case": no_bad,
        "even_e_branches": branches,
    }


def small_direct_controls():
    """Independent subset enumeration checks the packing optimizer at B=100."""
    results = []
    for bad, sources, forbidden in [
        (None, (3,), ()),
        (None, (13,), (31,)),
        (11, (), ()),
        (23, (13,), (19,)),
    ]:
        B = 100
        graph = build_prefix(B, bad, sources, forbidden)
        assert not graph["blocked"]
        candidates = sorted(graph["closure"])
        assert len(candidates) <= 16
        exact = Q(0)
        feasible = 0
        for mask in range(1 << len(candidates)):
            chosen = {p for i, p in enumerate(candidates) if mask >> i & 1}
            if bad is not None and bad not in chosen:
                continue
            incoming = {p: 0 for p in chosen}
            valid = True
            for p in chosen:
                for q in graph["children"][p]:
                    if q not in chosen:
                        valid = False
                        break
                    incoming[q] += 1
                    if incoming[q] > 1:
                        valid = False
                        break
                if not valid:
                    break
            if not valid:
                continue
            feasible += 1
            roots = sum(v == 0 for v in incoming.values())
            value = prod(Q(p + 1, p) for p in chosen) * Q(B + 2, B)**roots
            exact = max(exact, value)
        packed = optimize_prefix(B, bad, graph)["weighted_prefix_maximum"]
        assert packed == exact
        results.append({"bad": bad, "sources": sources, "forbidden": forbidden,
                        "candidate_count": len(candidates),
                        "feasible_subsets": feasible, "exact_maximum": exact})
    return results


def balance_controls():
    controls = []
    for a, e, P, bad, sources in [
        (2, 1, {3}, None, (3,)),
        (6, 1, {3, 7, 13}, None, (3, 13)),
        (18, 4, {3, 7, 11, 13, 19, 37, 79, 109, 157, 313}, 11, (313,)),
    ]:
        assert ((2**a + 1) * (5**e + 1) * prod(p + 1 for p in P)
                == 2**(a + 1) * 5**e * prod(P))
        F = prod(Q(p + 1, p) for p in P)
        row = envelope(1000, bad, sources, ())
        assert not row["blocked"] and F <= row["global_upper"]
        controls.append({"a": a, "e": e, "support": sorted(P),
                         "F": F, "envelope": row["global_upper"],
                         "is_H2_counterexample": False})
    return controls


def main():
    singletons = [7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313, 397, 499]
    pairs = [(13, 19), (13, 31), (19, 31),
             (19, 61), (19, 79), (13, 61), (13, 127)]
    tests = [absence_test((p,)) for p in singletons]
    tests += [absence_test(pair) for pair in pairs]
    lookup = {tuple(t["forbidden"]): t for t in tests}
    for pair in combinations((13, 19, 31), 2):
        assert lookup[pair]["all_H2_regimes_excluded"]
    assert lookup[(7,)]["all_H2_regimes_excluded"]

    # This theorem needs neither 8∤e nor the other H2 exponent filters.
    seven_no_bad = envelope(10000, None, (3,), (7,))
    seven_global = seven_no_bad["global_upper"] * Q(6, 5)
    no_three = Q(12288, 6815)
    R63 = Q(1600, 819)
    assert no_three < R63 and seven_global < R63
    assert seven_global < Q(1937274, 10**6) < R63
    seven_theorem = {
        "scope": "ExactBalance, a>=6, e>=3; no restriction modulo 8",
        "no_three_upper_inherited_from_phase3": no_three,
        "no_bad_or_after_ancestor_removal": seven_no_bad,
        "minimum_exceptional_prime": 11,
        "all_bad_prime_multiplier": Q(6, 5),
        "global_upper_if_7_absent": seven_global,
        "global_upper_decimal_display": float(seven_global),
        "comparison_R_6_3": R63,
        "strict_comparison_verified": True,
    }

    # Reproduce the prior finite exceptional set in e=2 mod4.
    base_two = absence_branch(13, ())
    assert base_two["unexcluded_bad_primes"] == [11, 23, 29, 47, 59]
    # The unrestricted e=4 mod8 envelope remains insufficient.
    base_four = absence_branch(313, ())
    assert base_four["unexcluded_bad_primes"] is None

    out = {
        "ok": True,
        "schema": "erdos1052-global-forcing-v1",
        "arithmetic": "integer and fractions.Fraction; floats display-only",
        "proof_scope": "one finite actual support; all primes above each cutoff included",
        "comparison_R_14_41": R0,
        "base_cutoff": BASE_B,
        "refined_cutoff": REFINED_B,
        "tail_certificates": [smooth_tail(B) for B in (1000, 10000, BASE_B, REFINED_B)],
        "seven_forced_without_H2_residue_filters": seven_theorem,
        "at_least_two_of_13_19_31_verified": True,
        "absence_tests": tests,
        "e_2_mod_4_prior_exception_set_reproduction": base_two,
        "e_4_mod_8_unrestricted_limit": base_four,
        "independent_small_subset_controls": small_direct_controls(),
        "genuine_balance_controls": balance_controls(),
        "all_large_bad_primes_accounted_for_in_each_closed_branch": True,
        "all_infinite_smooth_tail_ranges_accounted_for": True,
        "lean_checked": False,
        "absolute_a_bound_proved": False,
        "original_H2_proved": False,
    }
    path = Path(__file__).with_name("forcing_certificates.json")
    path.write_text(json.dumps(encode(out), indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "ok": True,
        "seven_global_absence_upper": float(seven_global),
        "global_missing_sets_excluded": [t["forbidden"] for t in tests
                                          if t["all_H2_regimes_excluded"]],
        "certificate_file": str(path),
        "absolute_a_bound_proved": False,
        "original_H2_proved": False,
    }, indent=2))


if __name__ == "__main__":
    main()
