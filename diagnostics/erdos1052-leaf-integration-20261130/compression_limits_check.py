#!/usr/bin/env python3
"""Exact controls; the universal countermodel proof is in compression_limits.md."""
from pathlib import Path
import json


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def check(k):
    assert k >= 4 and k % 4 == 0
    a, x = 3 * k, 1 << k
    z = x * (x - 1)
    q = [z // (1 << j) + 1 for j in range(k)]
    g = q[0]
    assert (1 << a) + 1 == (x + 1) * g
    assert all(z % (1 << j) == 0 for j in range(k))
    assert all(p > 1 and p % 2 == 1 and p % 5 == 1 for p in q)
    assert all(q[j] + 1 == 2 * q[j + 1] for j in range(k - 1))
    assert all(q[j] > q[j + 1] for j in range(k - 1))
    assert q[-1] + 1 == 1 << (k + 1)
    costs = [v2(p + 1) for p in q]
    assert costs == [1] * (k - 1) + [k + 1]
    assert max(costs) == k + 1 and sum(costs) == 2 * k
    assert sum(costs[:-1]) == k - 1
    assert 2 * max(costs) <= a and 2 * sum(costs) > a
    A, D = 1 << (k - 1), x - 1
    assert 1 <= A <= D < 2 * A and A % 2 == 0
    assert g + D == A * (q[-1] + 1)
    assert g == (1 << (2 * k)) - D
    assert (x + 1) * D + 1 == 1 << (2 * k)
    return {"k": k, "a": a, "max_cost": max(costs),
            "path_cost": sum(costs), "unary_only_cost": sum(costs[:-1]), "J": 1}


def main():
    controls = [check(k) for k in list(range(4, 260, 4)) + [512, 1024, 2048]]
    assert [241, 121, 61, 31] == [
        (16 * 15) // (1 << j) + 1 for j in range(4)]
    assert 121 == 11 ** 2 and 17 + 1 == 2 * 3 ** 2
    result = {
        "status": "EXACT_ALGEBRAIC_PATH_CONTROLS_ACCEPTED",
        "controls": controls,
        "scope": "Composite-allowed paths with source identity, not complete prime forests",
        "universal_proof": "compression_limits.md, Sections 4 and 5",
        "not_proved": [
            "Unbounded family of prime-path or ExactBalance solutions",
            "Impossibility of full-source sublinear arithmetic estimates",
            "Asymptotic optimality of the coefficient 1/2",
        ],
    }
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(result["status"])


if __name__ == "__main__":
    main()
