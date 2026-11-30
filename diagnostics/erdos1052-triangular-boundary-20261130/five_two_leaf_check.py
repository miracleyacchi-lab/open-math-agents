#!/usr/bin/env python3
"""Exact certificates for five_two_leaf_attack.md; Python standard library only.

The order-cycle section checks fixed arithmetic certificates for an all-exponent
argument.  The later finite controls are explicitly sanity checks, not a proof
by enumeration and not assertions that the sampled sources have prime closures.
"""

from __future__ import annotations

import json
from math import gcd, isqrt, lcm
from pathlib import Path


def prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def distinct_prime_factors(n: int) -> list[int]:
    answer: list[int] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            answer.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        answer.append(n)
    return answer


def valuation(n: int, p: int) -> int:
    assert n > 0 and prime(p)
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def certify_order(base: int, modulus: int, order: int) -> dict:
    assert modulus > 1 and gcd(base, modulus) == 1 and order > 0
    assert pow(base, order, modulus) == 1
    factors = distinct_prime_factors(order)
    witnesses = {str(q): pow(base, order // q, modulus) for q in factors}
    assert all(value != 1 for value in witnesses.values())
    # If the actual order were a proper divisor of order, it would divide
    # order/q for at least one prime q|order.  These witnesses exclude that.
    return {
        "base": base,
        "modulus": modulus,
        "exact_order": order,
        "prime_factors_of_order": factors,
        "proper_divisor_power_residues": witnesses,
        "full_power_residue": 1,
    }


ORDERS = {
    7: (3, 6),
    31: (5, 3),
    151: (15, 75),
    101: (100, 25),
    331: (30, 165),
    23: (11, 22),
    13751: (1375, 6875),
    1801: (25, 900),
    22501: (22500, 5625),
}


def cycle(b: int, steps: list[tuple[str, int]]) -> dict:
    """Audit the symbolic implications supplied by equation (E_b).

    Known R_multiple|R and N_multiple|N are strengthened using the exact orders.
    R_to_N uses ell|2^R-1 and cancels 2^h and 5^b from (E_b).
    N_to_R additionally checks ell does not divide D=5^b+1.
    """
    denominator = 5**b + 1
    r_multiple = 4 * 5 ** (b - 1)
    n_multiple = 2
    trace: list[dict] = []
    if b == 1:
        assert r_multiple % 2 == 0 and denominator % 3 == 0
        assert pow(2, 2, 3) == 1 and gcd(5, 9) == 1
        certify_order(5, 9, 6)
        n_multiple = lcm(n_multiple, 6)
        trace.append({
            "rule": "special 3-adic denominator step",
            "details": "2|R gives 3|(2^R-1); 3|6 gives 9|(5^N-1); ord_9(5)=6",
            "R_multiple": r_multiple,
            "N_multiple": n_multiple,
        })
    for direction, ell in steps:
        assert prime(ell) and ell not in (2, 5)
        order2, order5 = ORDERS[ell]
        if direction == "R_to_N":
            assert r_multiple % order2 == 0
            n_multiple = lcm(n_multiple, order5)
        elif direction == "N_to_R":
            assert n_multiple % order5 == 0
            assert denominator % ell != 0
            r_multiple = lcm(r_multiple, order2)
        else:
            raise AssertionError(direction)
        trace.append({
            "rule": direction,
            "prime": ell,
            "R_multiple": r_multiple,
            "N_multiple": n_multiple,
        })
    forbidden_r_multiple = 4 * 5**b
    assert r_multiple % forbidden_r_multiple == 0
    return {
        "b": b,
        "denominator": denominator,
        "initial_R_multiple": 4 * 5 ** (b - 1),
        "forbidden_R_multiple": forbidden_r_multiple,
        "final_R_multiple": r_multiple,
        "final_N_multiple": n_multiple,
        "trace": trace,
        "contradiction": "5^(b+1)|(2^R-1), whereas (E_b) forces exact 5-valuation b",
    }


def main() -> None:
    order_certificates = [certify_order(5, 9, 6)]
    for ell, (order2, order5) in ORDERS.items():
        assert prime(ell)
        order_certificates.extend([
            certify_order(2, ell, order2),
            certify_order(5, ell, order5),
        ])
    for j in range(1, 6):
        order_certificates.append(certify_order(2, 5**j, 4 * 5 ** (j - 1)))

    cycles = [
        cycle(1, [("N_to_R", 31)]),
        cycle(2, [
            ("R_to_N", 31), ("N_to_R", 7), ("R_to_N", 151),
            ("N_to_R", 101),
        ]),
        cycle(4, [
            ("R_to_N", 31), ("N_to_R", 7), ("R_to_N", 331),
            ("N_to_R", 23), ("R_to_N", 13751),
            ("R_to_N", 1801), ("N_to_R", 22501),
        ]),
    ]

    # The counterexample is to an isolated implication only.  It is not an
    # entire cyclotomic Q-root and is not an ExactBalance example.
    assert prime(61) and prime(31)
    assert 61 + 1 == 2 * 31 and 31 + 1 == 2**5
    transport_order = certify_order(5, 61, 30)
    assert 30 % 3 == 0 and (61 - 1) % 3 == 0 and (5 - 1) % 3 != 0
    source15 = 5**15 + 1
    assert source15 == 2 * 3**2 * 7 * 61 * 521 * 7621
    assert source15 % 61 == 0
    assert (5**15 + 1) // 6 != 61

    # An actual prime quotient checks the direction of the audited inequality.
    quotient601 = (25**3 + 1) // 26
    assert quotient601 == 601 and prime(601) and 601 < 25**2
    certify_order(5, 601, 12)

    # Finite controls for the exact prefix formulas.  These are integer walks;
    # primality of their vertices is neither tested nor presumed.
    prefix_controls = []
    for s in range(3):
        b = 2**s
        B = 5**b
        for p in range(3, 152, 2):
            if not prime(p):
                continue
            assert (B**p + 1) % (B + 1) == 0
            Q = (B**p + 1) // (B + 1)
            assert B**p < Q * (B + 1)
            assert Q < B ** (p - 1)
            assert valuation(Q - 1, 5) == b
            m = s + valuation(p - 1, 2)
            assert valuation(Q - 1, 2) == m + 1
            prefix = [1 + (Q - 1) // 2**j for j in range(m + 1)]
            assert all(q % 5 == 1 for q in prefix)
            for j in range(m):
                assert prefix[j] + 1 == 2 * prefix[j + 1]
                assert valuation(prefix[j] + 1, 2) == 1
                assert valuation(prefix[j] + 1, 5) == 0
            first_reset_h = valuation(prefix[-1] + 1, 2)
            assert first_reset_h >= 2
            assert valuation(prefix[-1] + 1, 5) == 0
            prefix_controls.append({
                "b": b, "p": p, "prefix_length": m,
                "first_reset_v2": first_reset_h,
            })

    # A genuine prime-chain reset illustrating loss of an odd-divisor
    # invariant; this is not asserted to be a full source or an exact solution.
    assert all(prime(q) for q in [31, 3967, 7933])
    assert 3967 + 1 == 2**7 * 31 and 7933 + 1 == 2 * 3967
    assert (7933 - 1) % 661 == 0 and (3967 - 1) % 661 == 0
    assert (31 - 1) % 661 != 0

    result = {
        "status": "pass",
        "scope": "all-exponent pure-u=1 obstruction plus explicitly finite arithmetic controls",
        "order_certificates": order_certificates,
        "cycles": cycles,
        "transport_counterexample": {
            "chain": [61, 31], "prime_p": 3, "leaf_exponent_r": 5,
            "order_certificate": transport_order,
            "whole_quotient": False, "ExactBalance": False,
            "source_example_e": 15, "source_has_collision": True,
        },
        "size_control": {"b": 2, "p": 3, "Q": 601, "B_power_p_minus_1": 625},
        "finite_prefix_controls": prefix_controls,
        "finite_prefix_control_count": len(prefix_controls),
        "remaining_case": "a full prime unary Q-component with at least one internal pure reset",
        "claims_L5_ge_3": False,
        "claims_absolute_a_bound": False,
    }
    destination = Path(__file__).with_suffix(".json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "status": "pass",
        "order_certificate_count": len(order_certificates),
        "all_exponent_cycles": len(cycles),
        "finite_prefix_controls": len(prefix_controls),
        "output": str(destination),
    }))


if __name__ == "__main__":
    main()
