"""Exact rational certificate for the odd-e ordinary-prime forest.

Only the Python standard library is used.  All decisions and reported bounds
are integer/Fraction decisions.  Decimal strings are presentation only.

Run: python exact_forest_potential.py [--cutoff 100000] [--output PATH]
The mathematical extension from this finite certificate to arbitrary forests
and to the infinite smooth-leaf tail is proved in EXACT_FOREST_POTENTIAL.md.
"""

from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json


T = {1: Q(1), 2: Q(4, 7), 3: Q(1, 7), 4: Q(11, 14)}


def sieve(h):
    prime = bytearray(b"\x01") * (h + 1)
    prime[:2] = b"\x00\x00"
    for d in range(2, isqrt(h) + 1):
        if prime[d]:
            prime[d * d : h + 1 : d] = b"\x00" * ((h - d * d) // d + 1)
    return prime


def smooth_multipliers(limit):
    result = []
    for u in range(1, limit.bit_length() + 1):
        m, v = 1 << u, 0
        while m <= limit:
            if (u + v) % 2:
                result.append(m)
            m *= 5
            v += 1
    return sorted(result)


def build_potential(h, prime, multipliers):
    potential, choices = {}, {}
    for q in range(h, 6, -1):
        if not prime[q] or q % 3 != 1:
            continue
        best, choice = Q(1, q + 1), 0
        for m in multipliers:
            if Q(2, m) <= best:
                break
            p = m * q - 1
            if p % 5 == 0:
                continue
            if p <= h:
                if not prime[p]:
                    continue
                candidate = (1 + potential[p]) / m
            else:
                candidate = (1 + T[p % 5]) / m
            if candidate > best:
                best, choice = candidate, m
        assert Q(1, q + 1) <= best <= T[q % 5]
        potential[q], choices[q] = best, choice
    return potential, choices


def audit_potential(h, prime, multipliers, potential):
    """Check every retained constraint, without using maximizer choices."""
    expected = {q for q in range(7, h + 1) if prime[q] and q % 3 == 1}
    assert set(potential) == expected
    constraints = 0
    for q, theta in potential.items():
        assert Q(1, q + 1) <= theta <= T[q % 5]
        for m in multipliers:
            p = m * q - 1
            if p % 5 == 0:
                continue
            if p <= h:
                if not prime[p]:
                    continue
                parent_theta = potential[p]
            else:
                parent_theta = T[p % 5]
            assert (1 + parent_theta) / m <= theta
            constraints += 1
        # Omitted m>2(h+1): (1+theta(parent))/m < 1/(h+1) <= theta(q).
        assert Q(1, h + 1) <= theta
    return constraints


def leaf_pairs(h, prime):
    leaves = []
    for u in range(1, (h + 1).bit_length() + 1):
        t, v = 1 << u, 0
        while t <= h + 1:
            q = t - 1
            if q >= 7 and prime[q] and (u + v) % 2:
                leaves.append((q, u, v))
            t *= 5
            v += 1
    return sorted(leaves)


def reciprocal_smooth_tail(h):
    """Sum 1/(2^u 5^v) for u>=1,v>=0,u+v odd,2^u5^v>h+1."""
    v_cut, power5 = 0, 1
    while power5 <= h + 1:
        v_cut += 1
        power5 *= 5
    answer = Q(0)
    for v in range(v_cut):
        u = 1 if v % 2 == 0 else 2
        while (1 << u) * 5**v <= h + 1:
            u += 2
        answer += Q(4, 3 * (1 << u) * 5**v)
    even_v = v_cut if v_cut % 2 == 0 else v_cut + 1
    odd_v = v_cut if v_cut % 2 == 1 else v_cut + 1
    answer += Q(25, 24) * (Q(2, 3 * 5**even_v) + Q(1, 3 * 5**odd_v))
    return answer


def fraction_record(q):
    with localcontext() as context:
        context.prec = 32
        decimal = str(Decimal(q.numerator) / Decimal(q.denominator))
    return {"numerator": q.numerator, "denominator": q.denominator, "decimal": decimal}


def forced_structure(h, prime, potential, cap, target, leaves):
    """Necessary root/branch/unary alternatives, never an existence claim."""
    threshold = target / cap
    mandatory = set(leaves)
    pending = list(sorted(mandatory))
    records = []
    forced_edges = []
    while pending:
        q = pending.pop(0)
        theta = potential[q] if q <= h else T[q % 5]
        root_factor = (q - theta) / q
        branch_factor = root_factor * (1 + Q(1, (2 * q - 1) ** 2))
        item = {
            "child": q,
            "theta": fraction_record(theta),
            "root_factor_upper_bound": fraction_record(root_factor),
            "branch_factor_upper_bound": fraction_record(branch_factor),
            "root_excluded": root_factor < threshold,
            "branch_excluded": branch_factor < threshold,
        }
        if root_factor < threshold and branch_factor < threshold:
            positive = theta - (1 - threshold) * q
            assert positive > 0
            bound = 2 * threshold / positive
            max_m = bound.numerator // bound.denominator
            candidates = []
            for m in smooth_multipliers(max_m):
                p = m * q - 1
                if p % 5 == 0 or (p <= h and not prime[p]):
                    continue
                parent_theta = potential[p] if p <= h else T[p % 5]
                eta = m * (q - theta) / (p - parent_theta)
                if eta >= threshold:
                    candidates.append({"multiplier": m, "parent": p,
                                       "eta_upper_bound": fraction_record(eta),
                                       "parent_primality_checked": p <= h})
            item["unary_multiplier_upper_bound"] = max_m
            item["remaining_unary_candidates"] = candidates
            assert candidates, "These conditions already contradict the exact balance."
            if len(candidates) == 1:
                p, m = candidates[0]["parent"], candidates[0]["multiplier"]
                forced_edges.append({"parent": p, "child": q, "multiplier": m})
                if p not in mandatory:
                    mandatory.add(p)
                    pending.append(p)
        records.append(item)
    return {
        "local_factor_lower_bound": fraction_record(threshold),
        "forced_vertices_excluding_3": sorted(mandatory),
        "forced_unary_edges": forced_edges,
        "local_alternatives": records,
    }


def main():
    parser = ArgumentParser()
    parser.add_argument("--cutoff", type=int, default=100000)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    h = args.cutoff
    assert h >= 7
    prime = sieve(h)
    multipliers = smooth_multipliers(2 * (h + 1))
    potential, choices = build_potential(h, prime, multipliers)
    checked = audit_potential(h, prime, multipliers, potential)
    leaves = leaf_pairs(h, prime)
    finite_product = Q(4, 3)
    leaf_records = []
    for q, u, v in leaves:
        factor = Q(q + 1) / (q - potential[q])
        finite_product *= factor
        leaf_records.append({
            "prime": q, "u": u, "v": v,
            "theta": fraction_record(potential[q]),
            "first_multiplier": choices[q], "factor": fraction_record(factor),
        })
    reciprocal_tail = reciprocal_smooth_tail(h)
    # t=2^u5^v>=h+2 => 2/(t-2) <= 2(h+2)/(h*t).
    sum_factor_excess = Q(2 * (h + 2), h) * reciprocal_tail
    assert 0 <= sum_factor_excess < 1
    tail_factor = 1 / (1 - sum_factor_excess)
    universal_cap = finite_product * tail_factor
    reported_bound = Q(401, 200)
    if h == 100000:
        assert universal_cap < reported_bound
    target_h2_odd = Q(2 * (1 << 14) * 5**41, ((1 << 14) + 1) * (5**41 + 1))
    mandatory_leaves = [row[0] for row in leaves
                        if universal_cap / (Q(row[0] + 1) / (row[0] - potential[row[0]]))
                        < target_h2_odd]
    structure = forced_structure(h, prime, potential, universal_cap,
                                 target_h2_odd, mandatory_leaves)
    record = {
        "status": "EXACT_FOREST_POTENTIAL_CERTIFICATE_ACCEPTED",
        "scope": "odd-e exact balances; conditional mandatory-leaf list also assumes a>=14,e>=41",
        "cutoff": h,
        "potential_count": len(potential),
        "smooth_multiplier_count": len(multipliers),
        "constraints_checked": checked,
        "leaves_below_cutoff": len(leaves),
        "finite_leaf_product": fraction_record(finite_product),
        "smooth_reciprocal_tail": fraction_record(reciprocal_tail),
        "tail_factor_excess_sum_bound": fraction_record(sum_factor_excess),
        "tail_product_upper_bound": fraction_record(tail_factor),
        "universal_forest_upper_bound": fraction_record(universal_cap),
        "simple_upper_bound": fraction_record(reported_bound),
        "target_a14_e41": fraction_record(target_h2_odd),
        "mandatory_leaves_a14_e41": mandatory_leaves,
        "necessary_structure_a14_e41": structure,
        "leaves": leaf_records,
        "potential_certificate": {
            str(q): [theta.numerator, theta.denominator]
            for q, theta in sorted(potential.items())
        },
        "no_lean_verification_claimed": True,
    }
    if args.output:
        args.output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in record.items()
                      if k not in {"potential_certificate", "leaves",
                                   "necessary_structure_a14_e41"}}, indent=2))
    print(json.dumps({"forced_vertices_excluding_3": structure["forced_vertices_excluding_3"],
                      "forced_unary_edges": structure["forced_unary_edges"],
                      "multiple_unary_choices": [r for r in structure["local_alternatives"]
                           if len(r.get("remaining_unary_candidates", [])) > 1]}, indent=2))


if __name__ == "__main__":
    main()
