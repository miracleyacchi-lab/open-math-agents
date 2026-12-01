#!/usr/bin/env python3
"""Exact finite product and cross-multiplication certificates; no prime search."""
import json
from fractions import Fraction as Q

T = {1: Q(1), 2: Q(4, 7), 3: Q(1, 7), 4: Q(11, 14)}


def rational(x):
    return {"numerator": str(x.numerator), "denominator": str(x.denominator)}


def main():
    finite_product = Q(4, 3)
    pairs = []
    for u in range(1, 11):
        for v in range(7):
            if (u + v) % 2 != 1 or u + v < 3 or (u, v) == (1, 2):
                continue
            p = 2 ** u * 5 ** v - 1
            factor = Q(p + 1) / (p - T[p % 5])
            finite_product *= factor
            pairs.append(dict(u=u, v=v, label=p, factor=rational(factor)))
    assert len(pairs) == 33
    tail = Q(5, 2 ** 10) + Q(1, 5 ** 6)
    assert tail == Q(79149, 16000000)
    upper = finite_product / (1 - tail)
    assert upper < Q(21, 10)
    margin = 21 * upper.denominator - 10 * upper.numerator
    assert margin > 0

    f63 = Q(2) / ((1 + Q(1, 2 ** 6)) * (1 + Q(1, 5 ** 3)))
    f143 = Q(2) / ((1 + Q(1, 2 ** 14)) * (1 + Q(1, 5 ** 3)))
    assert f63 == Q(1600, 819)
    assert f63 - Q(84, 43) == Q(4, 35217)
    assert f143 == Q(409600, 206451)
    assert f143 > Q(63, 32)
    assert Q(21, 10) / (Q(8) / (7 - T[2])) == Q(27, 16)
    assert Q(21, 10) * (1 - T[2] / 7) == Q(27, 14)
    assert Q(27, 16) < Q(84, 43)
    assert Q(27, 14) < Q(84, 43)
    # The only non-2 smooth multipliers below 32 with odd u+v are 8 and 20.
    small_smooth = sorted({2 ** u * 5 ** v
                           for u in range(1, 6) for v in range(3)
                           if (u + v) % 2 == 1 and 2 ** u * 5 ** v < 32})
    assert small_smooth == [2, 8, 20]
    assert 8 * 7 - 1 == 55
    eta20 = Q(20) * (7 - T[2]) / (139 - T[4])
    assert eta20 == Q(40, 43)
    coarse32 = Q(45 * 32, 49 * 32 - 14)
    assert coarse32 == Q(240, 259) < Q(40, 43)
    assert Q(21, 10) * eta20 == Q(84, 43)
    assert Q(21, 10) / (Q(20) / (19 - T[4])) == Q(1071, 560)
    assert Q(1071, 560) < f63
    assert Q(21, 10) / (Q(32) / (31 - T[1])) == Q(63, 32)

    theta61 = (1 + T[2]) / 8
    theta31 = (1 + theta61) / 2
    assert theta61 == Q(11, 56) > Q(1, 7)
    assert theta31 == Q(67, 112) > Q(1, 4)
    assert 2 * 61 - 1 == 11 ** 2
    assert 8 * 61 - 1 == 487 and 487 % 5 == 2
    g31_old = Q(32) / (31 - T[1])
    g31_new = Q(32) / (31 - theta31)
    assert g31_new == Q(3584, 3405)
    assert g31_new / g31_old == Q(224, 227)

    print(json.dumps(dict(
        status="EXACT_BRANCH_FORCING_CERTIFICATE_ACCEPTED",
        candidate_pairs=pairs,
        finite_product=rational(finite_product),
        geometric_tail_upper=rational(tail),
        global_upper=rational(upper),
        bound="21/10",
        positive_cross_multiplication_margin=str(margin),
        source_lower_a6_e3=rational(f63),
        source_lower_a14_e3=rational(f143),
        forced_substructure=dict(leaves=[3, 7, 19, 31],
                                 child_of_13=7, multiplier_of_13=2,
                                 lower_bound_a=14,
                                 scope="exact balance, odd e>=3"),
        leaf31_improved_theta=rational(theta31),
        leaf31_cap_correction=rational(Q(224, 227)),
        note="General finite-product and tail argument is in THETA_BRANCH_FORCING.md; no Lean claim."
    ), indent=2))


if __name__ == "__main__":
    main()
