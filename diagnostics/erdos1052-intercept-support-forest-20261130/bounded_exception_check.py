#!/usr/bin/env python3
"""Exact finite controls for the all-parameter paper proof.

This script does not implement or claim to prove ESS finiteness. It verifies
the elementary identities and interfaces on explicitly bounded integer data.
Composite intermediate vertices are deliberately permitted and labeled.
"""

from itertools import product
from pathlib import Path
import json


def factor25(n):
    assert n > 0
    h = t = 0
    while n % 2 == 0:
        n //= 2
        h += 1
    while n % 5 == 0:
        n //= 5
        t += 1
    return h, t, n


def power2_exponent(n):
    h, t, rest = factor25(n)
    assert t == 0 and rest == 1
    return h


def block_form(multipliers):
    runs = []
    exceptional = []
    run = 0
    for M in multipliers:
        if M == 2:
            run += 1
        else:
            runs.append(run)
            exceptional.append(M)
            run = 0
    runs.append(run)
    return runs, exceptional


def expansion(multipliers, terminal):
    assert terminal >= 4 and factor25(terminal)[0] >= 1
    assert factor25(terminal)[2] == 1
    q = terminal - 1
    weights = [2, terminal]
    for M in reversed(multipliers):
        h, t, rest = factor25(M)
        assert h >= 1 and t >= 0 and rest == 1
        q = M * q - 1
        if M == 2:
            weights = [2 * w for w in weights]
        else:
            assert M >= 4
            weights = [2, M] + [M * w for w in weights]
    return q, weights


def audit(multipliers, terminal, signs=False):
    q, weights = expansion(multipliers, terminal)
    K = sum(M != 2 for M in multipliers)
    assert len(weights) == 2 * K + 2
    assert q - 1 == sum((-1 if j % 2 == 0 else 1) * w
                        for j, w in enumerate(weights))
    assert all(w >= 2 and factor25(w)[2] == 1 for w in weights)
    assert all(2 * x <= y for x, y in zip(weights, weights[1:]))
    prefix_sum = 0
    for w in weights:
        assert prefix_sum < w
        prefix_sum += w
    runs, exceptional = block_form(multipliers)
    recovered_runs = [power2_exponent(weights[0]) - 1]
    recovered_exceptional = []
    for i in range(K):
        assert (2 * weights[2 * i + 1]) % weights[2 * i] == 0
        recovered_exceptional.append(2 * weights[2 * i + 1] // weights[2 * i])
        assert weights[2 * i + 2] % weights[2 * i + 1] == 0
        recovered_runs.append(power2_exponent(weights[2 * i + 2] // weights[2 * i + 1]) - 1)
    assert recovered_runs == runs and recovered_exceptional == exceptional
    assert 2 * weights[-1] == terminal * weights[-2]
    sign_count = 0
    if signs:
        for choices in product([-1, 0, 1], repeat=len(weights)):
            if not any(choices):
                continue
            assert sum(c * w for c, w in zip(choices, weights)) != 0
            sign_count += 1
    return q, weights, sign_count


def integer_quotient_control(b, odd_multiplier):
    B = 5**b
    e = b * odd_multiplier
    assert odd_multiplier > 1 and odd_multiplier % 2 == 1
    assert (5**e + 1) % (B + 1) == 0
    Q = (5**e + 1) // (B + 1)
    q = Q
    multipliers = []
    vertices = [Q]
    while True:
        h, t, child = factor25(q + 1)
        M = 2**h * 5**t
        if child == 1:
            terminal = M
            break
        assert 1 < child < q
        multipliers.append(M)
        vertices.append(child)
        q = child
    q, weights, _ = audit(multipliers, terminal)
    assert q == Q and e > b
    signed_sum = sum((-1 if j % 2 == 0 else 1) * w
                     for j, w in enumerate(weights))
    assert 5**e - 5**b == (B + 1) * signed_sum
    # Integer-scaled terms of the normalized equation (10).
    terms = [5**e] + [(B + 1) * (1 if j % 2 == 0 else -1) * w
                      for j, w in enumerate(weights)]
    assert sum(terms) == 5**b
    for mask in range(1, 2**len(terms)):
        assert sum(x for j, x in enumerate(terms) if mask >> j & 1) != 0
    return {
        "b": b, "odd_multiplier": odd_multiplier, "e": e, "Q": Q,
        "vertices": vertices, "multipliers": multipliers, "terminal": terminal,
        "K": sum(M != 2 for M in multipliers), "weights": weights,
        "all_vertices_claimed_prime": False,
        "collision_free_source_claimed": False,
        "ExactBalance_claimed": False,
    }


def main():
    possible_multipliers = [2, 4, 8, 10, 20, 40]
    possible_terminals = [4, 8, 10, 16, 20, 40]
    count = 0
    signs_checked = 0
    maxK = 0
    for length in range(5):
        for multipliers in product(possible_multipliers, repeat=length):
            K = sum(M != 2 for M in multipliers)
            maxK = max(maxK, K)
            for terminal in possible_terminals:
                _, _, checked = audit(multipliers, terminal, signs=(length <= 2))
                signs_checked += checked
                count += 1
    controls = [integer_quotient_control(b, p) for b, p in
                [(1, 3), (1, 5), (2, 3), (4, 3), (1, 7), (2, 5), (4, 5)]]
    result = {
        "status": "pass",
        "scope": "finite algebra and nondegeneracy controls; ESS is an external paper theorem",
        "integer_chains_checked": count,
        "internal_length_range": [0, 4],
        "multipliers": possible_multipliers,
        "terminals": possible_terminals,
        "max_K_checked": maxK,
        "arbitrary_signed_subsums_checked": signs_checked,
        "complete_quotient_integer_controls": controls,
        "claims_all_exponent_computational_search": False,
        "claims_H2_solved": False,
    }
    target = Path(__file__).with_suffix(".json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items()
                      if k != "complete_quotient_integer_controls"}))
    print("Complete quotient controls:", [(x["b"], x["odd_multiplier"], x["K"])
                                           for x in controls])


if __name__ == "__main__":
    main()
