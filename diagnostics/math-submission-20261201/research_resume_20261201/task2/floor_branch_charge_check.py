#!/usr/bin/env python3
"""Sanity audit for the proved branch identity; optional root certificate use."""
from fractions import Fraction as Q
from pathlib import Path
import json


def main():
    checked = 0
    for q in range(2, 150):
        for r in range(2, 150):
            d = (r + 1) * (q * r - 1) - (2 * q - 1) ** 2 * (r + 1 - q)
            assert d == q * (r + 2 - 2 * q) ** 2 + (q - 2) * (r + 1)
            assert d >= 0
            ratio = (1 - Q(1, r * (r + 1))) / (1 - Q(1, q * r))
            assert ratio <= 1 + Q(1, (2 * q - 1) ** 2)
            loss = 1 - (1 - Q(1, q * (q + 1))) * (1 + Q(1, (2 * q - 1) ** 2))
            assert loss == Q((3 * q - 2) * (q - 1), q * (q + 1) * (2 * q - 1) ** 2)
            assert loss > 0
            if q >= 3:
                assert loss >= Q(1, 2 * q * (q + 1))
            checked += 1
    result = dict(status="FLOOR_BRANCH_CHARGE_ARITHMETIC_ACCEPTED",
                  sampled_pairs=checked,
                  note="General proof is in FLOORED_POTENTIAL_BRANCH_AUDIT.md; sampled pairs are a sanity audit only.")
    root_certificate = Path(__file__).resolve().parent.parent / "root" / "exact_forest_potential_certificate.json"
    if root_certificate.exists():
        data = json.loads(root_certificate.read_text())
        upper_record = data["universal_forest_upper_bound"]
        target_record = data["target_a14_e41"]
        upper = Q(upper_record["numerator"], upper_record["denominator"])
        target = Q(target_record["numerator"], target_record["denominator"])
        rows = []
        for q in [7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313, 397, 487, 499, 823]:
            theta = Q(*data["potential_certificate"][str(q)])
            correction = (1 - theta / q) * (1 + Q(1, (2 * q - 1) ** 2))
            gap = target - upper * correction
            rows.append(dict(q=q, theta=[theta.numerator, theta.denominator],
                             must_have_unary_parent_if_supported=gap > 0,
                             exact_gap=[gap.numerator, gap.denominator]))
        result["root_certificate_read_only_evaluation"] = rows
        result["conditional_scope"] = "root potential is valid, exact balance has odd e>=41 and a>=14; each listed q is supported"
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
