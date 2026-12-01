#!/usr/bin/env python3
"""Exact finite controls for SEGMENT_AUDIT.md.

These controls verify algebra and graph counts. They do not enumerate
ExactData solutions or prove a uniform bound for K from L.
Run from any working directory; the JSON is written beside this script.
"""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def forest_control(parent):
    n = len(parent)
    children = [[] for _ in range(n)]
    for child, par in enumerate(parent):
        if par is not None:
            assert par > child
            children[par].append(child)
    roots = {v for v in range(n) if parent[v] is None}
    leaves = {v for v in range(n) if not children[v]}
    branches = {v for v in range(n) if len(children[v]) >= 2}
    unary = {v for v in range(n) if len(children[v]) == 1}
    retained = set(range(n)) - branches

    # Count connected components independently of the closed formula.
    unvisited = set(retained)
    segments = []
    while unvisited:
        seed = min(unvisited)
        stack = [seed]
        component = set()
        while stack:
            v = stack.pop()
            if v not in unvisited:
                continue
            unvisited.remove(v)
            component.add(v)
            neighbors = list(children[v])
            if parent[v] is not None:
                neighbors.append(parent[v])
            stack.extend(w for w in neighbors if w in retained)
        segments.append(component)

    L, R, B, S = len(leaves), len(roots), len(branches), len(segments)
    RB = len(roots & branches)
    EBB = sum(parent[v] in branches for v in branches)
    assert L == R + sum(len(children[v]) - 1 for v in branches)
    assert S == L + B - RB - EBB
    assert B <= L - R
    assert S <= 2 * L - R
    if n:
        assert S >= 1 and R >= 1 and S <= 2 * L - 1
    else:
        assert L == R == B == S == 0

    # Every unary parent belongs to exactly one retained component.
    assert set().union(*(segment & unary for segment in segments)) == unary
    masks_checked = 0
    internal = sorted(set(range(n)) - leaves)
    # Exhaust all exceptional subsets for n <= 6. A branching vertex
    # is allowed either multiplier type, as in the actual definition.
    if n <= 6:
        for mask in range(1 << len(internal)):
            exceptional = {
                v for j, v in enumerate(internal) if mask & (1 << j)
            }
            K = len(exceptional)
            counts = [len(segment & unary & exceptional) for segment in segments]
            if n:
                largest = max(counts)
                assert largest * S >= max(K - B, 0)
                assert Fraction(max(K - B, 0), S) >= Fraction(
                    max(K - L + R, 0), 2 * L - R
                )
            else:
                assert K == 0
            masks_checked += 1
    return masks_checked


def segment_control(multipliers, bottom):
    vertices = [bottom]
    for multiplier in reversed(multipliers):
        vertices.append(multiplier * vertices[-1] - 1)
    vertices.reverse()
    top = vertices[0]
    A = 1
    beta = 0
    weighted_defect = 0
    for multiplier in multipliers:
        beta += A
        weighted_defect += A * (multiplier - 2)
        A *= multiplier
    delta = A - beta - 1
    k = sum(multiplier != 2 for multiplier in multipliers)
    assert top == A * bottom - beta
    assert delta == weighted_defect
    assert top - 1 == A * (bottom - 1) + delta
    assert 0 <= delta < A
    assert 3 * delta >= 2 * (4**k - 1)

    loss_sum = Fraction(0)
    factor_product = Fraction(1)
    for i, multiplier in enumerate(multipliers):
        q, z = vertices[i], vertices[i + 1]
        assert q + 1 == multiplier * z
        assert q > z >= 3
        loss = Fraction(multiplier - 2, q - 1)
        factor = Fraction(multiplier * (z - 1), q - 1)
        assert factor == 1 - loss
        reciprocal_step = Fraction(1, z - 1) - Fraction(1, q - 1)
        exact_slack = Fraction(z + multiplier - 3, (z - 1) * (q - 1))
        assert reciprocal_step - loss == exact_slack > 0
        loss_sum += loss
        factor_product *= factor

    assert factor_product == Fraction(A * (bottom - 1), top - 1)
    assert factor_product == 1 - Fraction(delta, top - 1)
    assert factor_product > Fraction(bottom - 1, bottom)
    reciprocal_bound = Fraction(1, bottom - 1) - Fraction(1, top - 1)
    assert loss_sum <= reciprocal_bound
    if multipliers:
        assert loss_sum < reciprocal_bound
    else:
        assert loss_sum == reciprocal_bound == 0
    assert loss_sum < Fraction(1, bottom - 1)


def is_prime_by_trial_division(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    forests = 0
    exceptional_subsets = 0
    for n in range(8):
        choices = [(None, *range(i + 1, n)) for i in range(n)]
        for parent in product(*choices):
            exceptional_subsets += forest_control(parent)
            forests += 1
    assert forests == 5914

    multiplier_alphabet = (2, 4, 8, 10, 20, 40)
    bottoms = (3, 7, 19, 31)
    segments = 0
    words = 0
    for length in range(6):
        for multipliers in product(multiplier_alphabet, repeat=length):
            words += 1
            for bottom in bottoms:
                segment_control(multipliers, bottom)
                segments += 1
    assert words == 9331
    assert segments == 37324

    # Previously recorded real local prime path. It has no claim to
    # satisfy complete sources or the ExactBalance equation.
    assert all(is_prime_by_trial_division(q) for q in (7933, 3967, 31))
    assert 7933 + 1 == 2 * 3967
    assert 3967 + 1 == 128 * 31
    assert 7933 == 256 * 31 - 3

    # Numerical full-source quotient with a composite integer successor.
    # This is expressly outside the ordinary-prime forest class.
    Q, remainder = divmod(5**5 + 1, 5 + 1)
    assert Q == 521 and remainder == 0
    assert Q + 1 == 2 * 261
    assert 261 == 3**2 * 29 and not is_prime_by_trial_division(261)

    result = {
        "status": "PASS",
        "forests_including_empty": forests,
        "maximum_forest_vertices": 7,
        "exceptional_subsets_checked": exceptional_subsets,
        "maximum_forest_vertices_for_all_exceptional_subsets": 6,
        "multiplier_words": words,
        "integer_segments_checked": segments,
        "multiplier_alphabet": multiplier_alphabet,
        "bottoms": bottoms,
        "maximum_segment_edges": 5,
        "verified_identities": [
            "S = L+B-R_B-E_BB",
            "S <= 2L-R and exceptional-step concentration",
            "top = A*bottom-beta",
            "Delta = sum(prefix*(M-2)) and 0 <= Delta < A",
            "3*Delta >= 2*(4^k-1)",
            "product(rho) = A*(bottom-1)/(top-1) > (bottom-1)/bottom",
            "sum(loss) <= 1/(bottom-1)-1/(top-1) < 1/(bottom-1)",
        ],
        "local_prime_control": [7933, 3967, 31],
        "integer_only_source_control": {"Q": Q, "composite_child": 261},
        "scope": {
            "finite_checks_are_sanity_controls_for_paper_proofs": True,
            "arbitrary_integer_segments_are_not_claimed_prime": True,
            "local_prime_control_is_not_claimed_ExactData": True,
            "claims_K_bound_from_L": False,
            "claims_actual_unbounded_family": False,
            "claims_H2_solved": False,
        },
    }
    output_path = Path(__file__).with_name("segment_check.json")
    output_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
