#!/usr/bin/env python3
"""Exact numerical audit of all 29 upstream dyadic exclusion certificates.

This file is self-contained and requires only Python's standard library.
It verifies source factors, successor edges, collision/square obstructions,
and primality by complete Lucas certificates plus complete trial division.
It does not execute Lean and does not prove the still-open uniform H2 bound.

Upstream provenance (accessed 2026-11-29):
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean
    Git blob SHA: f8a45ed409ecd994fdd0ad3d387956387a3cb379
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
    Git blob SHA: dd8a4a6af2d243cac340f70e7afbbe40cb9192bb
Target H2:
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
    Git blob SHA: bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8

The ancestor credits Adam M. Carter. Its H2_two_adic_classes,
H2_two_adic_r14 and H2_two_adic_high collect the exclusions. The table
below specializes those existing numerical witnesses to repeated prime 5.
In particular, classes 11, 28 and 32 use the appropriate alternative
certificates; the contradictions for 17, 19 and 32 are at primes 17,17,7.
The entries 20 and 24 are absent from the actual H2 exclusion list.
"""
from math import gcd, isqrt, prod

# n -> (Lucas witness, complete prime factorization of n - 1).
LUCAS_CERTIFICATES = {167772161: (3, {2: 25, 5: 1}),
 603867617: (3, {2: 5, 11: 1, 1715533: 1}),
 611065913: (3, {2: 3, 1013: 1, 75403: 1}),
 825753601: (23, {2: 19, 3: 2, 5: 2, 7: 1}),
 1009632977: (3, {2: 4, 11: 1, 5736551: 1}),
 1045429261: (6, {2: 2, 3: 1, 5: 1, 59: 1, 295319: 1}),
 2937316727: (5, {2: 1, 2833: 1, 518411: 1}),
 3853149761: (6, {2: 6, 5: 1, 719: 1, 16747: 1}),
 9661881871: (11, {2: 1, 3: 2, 5: 1, 127: 1, 845309: 1}),
 18533742247: (6, {2: 1, 3: 3, 181: 1, 1896229: 1}),
 52795084261: (11, {2: 2, 3: 1, 5: 1, 15377: 1, 57223: 1}),
 70525124609: (3, {2: 21, 33629: 1}),
 140091319777: (10, {2: 5, 3: 1, 2719: 1, 536699: 1}),
 159526159847: (5, {2: 1, 397: 1, 3257: 1, 61687: 1}),
 231828638827: (3, {2: 1, 3: 1, 29: 1, 139: 1, 2273: 1, 4217: 1}),
 1069660739759: (17, {2: 1, 13: 1, 73: 1, 563: 1, 1001017: 1}),
 4485296422913: (3, {2: 23, 503: 1, 1063: 1}),
 12704513261569: (11, {2: 33, 3: 1, 17: 1, 29: 1}),
 12810187352747: (2, {2: 1, 7: 2, 47: 1, 101: 1, 27536591: 1}),
 13562889751591: (6, {2: 1, 3: 1, 5: 1, 503: 1, 15643: 1, 57457: 1}),
 25409026523137: (5, {2: 34, 3: 1, 17: 1, 29: 1}),
 31065037602817: (5, {2: 19, 3: 1, 7: 1, 2821517: 1}),
 67280421310721: (3, {2: 8, 5: 1, 47: 1, 373: 1, 2998279: 1}),
 76861124116481: (7, {2: 29, 5: 1, 11: 1, 19: 1, 137: 1}),
 116503103764643: (2, {2: 1, 7: 1, 449: 1, 18533742247: 1}),
 151413703311361: (33, {2: 30, 3: 1, 5: 1, 7: 1, 17: 1, 79: 1}),
 206487726925483: (2, {2: 1, 3: 2, 18773: 1, 611065913: 1}),
 640126220763137: (3, {2: 32, 103: 1, 1447: 1}),
 643620696810643: (2, {2: 1, 3: 2, 127: 1, 50153: 1, 5613799: 1}),
 1095981164658689: (3, {2: 33, 7: 1, 11: 1, 1657: 1}),
 1238926361552897: (3, {2: 11, 157: 1, 3853149761: 1}),
 2327042503868417: (3, {2: 17, 14431: 1, 1230263: 1}),
 2405286912458753: (3, {2: 31, 7: 1, 53: 1, 3019: 1}),
 59649589127497217: (3, {2: 9, 116503103764643: 1}),
 204393464266227713: (3, {2: 27, 7: 2, 131: 2, 1811: 1}),
 761145015334071629: (2, {2: 2, 13: 1, 1439: 1, 3463: 1, 2937316727: 1}),
 2663848877152141313: (3, {2: 17, 19: 1, 1069660739759: 1}),
 1766730974551267606529: (11, {2: 36, 31: 1, 89: 1, 9318347: 1}),
 3352259691276003929527: (3, {2: 1, 3: 1, 7: 1, 127: 1, 991: 1, 628127: 1, 1009632977: 1}),
 8717008205877092841673: (10, {2: 3, 3: 2, 188107: 1, 643620696810643: 1}),
 46931635677864055013377: (5, {2: 33, 3: 1, 13: 1, 140091319777: 1}),
 64658705994591851009055774868504577: (3,
                                       {2: 24, 31: 1, 2252461: 1, 1045429261: 1, 52795084261: 1}),
 116928085873074369829035993834596371340386703423373313: (5,
                                                          {2: 16,
                                                           3: 3,
                                                           9959563: 1,
                                                           761145015334071629: 1,
                                                           8717008205877092841673: 1})}


# Each row: (r, Fermat source primes, ordered forced parent-child edges,
# repeated ordinary prime, successor parents witnessing the obstruction).
# A single final parent means the successor contains the prime squared.
CASES = [[2, [17], [], 3, [17]],
 [3, [257], [[257, 43], [43, 11]], 3, [257, 11]],
 [4, [65537], [], 3, [65537]],
 [5, [641], [[641, 107]], 3, [107]],
 [6, [67280421310721], [], 3, [67280421310721]],
 [7,
  [59649589127497217],
  [[59649589127497217, 13562889751591], [13562889751591, 1440437]],
  3,
  [59649589127497217, 1440437]],
 [8,
  [1238926361552897],
  [[1238926361552897, 206487726925483], [206487726925483, 11621]],
  3,
  [1238926361552897, 11621]],
 [9, [2424833], [], 3, [2424833]],
 [10, [45592577], [], 3, [45592577]],
 [11, [319489], [[319489, 43], [319489, 743], [43, 11]], 3, [743, 11]],
 [12, [26017793], [], 3, [26017793]],
 [13, [2663848877152141313], [], 3, [2663848877152141313]],
 [14,
  [116928085873074369829035993834596371340386703423373313],
  [[116928085873074369829035993834596371340386703423373313, 9661881871], [9661881871, 603867617]],
  3,
  [603867617]],
 [15, [2327042503868417], [], 3, [2327042503868417]],
 [16, [825753601], [[825753601, 113], [825753601, 3653777]], 3, [113, 3653777]],
 [17,
  [31065037602817],
  [[31065037602817, 67], [31065037602817, 231828638827], [231828638827, 1028941]],
  17,
  [67, 1028941]],
 [18, [13631489], [], 3, [13631489]],
 [19, [70525124609], [[70525124609, 3467]], 17, [3467]],
 [21, [4485296422913], [[4485296422913, 10487]], 3, [4485296422913, 10487]],
 [22, [64658705994591851009055774868504577], [], 3, [64658705994591851009055774868504577]],
 [23, [167772161], [[167772161, 27962027]], 3, [27962027]],
 [25, [204393464266227713], [], 3, [204393464266227713]],
 [26, [76861124116481], [[76861124116481, 12810187352747]], 3, [76861124116481, 12810187352747]],
 [27, [151413703311361], [[151413703311361, 179]], 3, [179]],
 [28, [1766730974551267606529], [[1766730974551267606529, 11]], 3, [1766730974551267606529, 11]],
 [29, [2405286912458753], [], 3, [2405286912458753]],
 [30, [640126220763137, 1095981164658689], [], 3, [640126220763137, 1095981164658689]],
 [31,
  [46931635677864055013377],
  [[46931635677864055013377, 3352259691276003929527], [3352259691276003929527, 159526159847]],
  3,
  [159526159847]],
 [32,
  [25409026523137],
  [[25409026523137, 12704513261569], [12704513261569, 13], [12704513261569, 167]],
  7,
  [13, 167]]]


def main():
    verified = {2}
    used_lucas = set()
    trial_verified = set()

    def prove_prime(n):
        if n in verified:
            return
        if n in LUCAS_CERTIFICATES:
            witness, factors = LUCAS_CERTIFICATES[n]
            assert all(q >= 2 and power >= 1 for q, power in factors.items())
            assert prod(q ** power for q, power in factors.items()) == n - 1
            for q in factors:
                prove_prime(q)
            assert pow(witness, n - 1, n) == 1
            for q in factors:
                assert gcd(pow(witness, (n - 1) // q, n) - 1, n) == 1
            used_lucas.add(n)
        else:
            # A complete check, not a probable-prime test.
            assert 2 <= n <= 1_000_000_000, (n, "missing certificate")
            assert all(n % divisor for divisor in range(2, isqrt(n) + 1)), n
            trial_verified.add(n)
        verified.add(n)

    expected = set(range(2, 33)) - {20, 24}
    assert len(CASES) == len(expected)
    assert {row[0] for row in CASES} == expected
    print("Actual excluded v2(a) classes:", ", ".join(map(str, sorted(expected))))
    print("Classes 20 and 24 are not in this list.")
    print()
    for r, roots, edges, repeated_prime, parents in CASES:
        support = set(roots)
        assert len(support) == len(roots)
        prove_prime(repeated_prime)
        assert repeated_prime not in {2, 5}
        for p in roots:
            prove_prime(p)
            assert p not in {2, 5}
            # Modular exponentiation avoids constructing the huge Fermat number.
            assert pow(2, 2 ** r, p) == p - 1
        for parent, child in edges:
            assert parent in support
            prove_prime(child)
            assert child not in {2, 5}
            assert child < parent
            assert (parent + 1) % child == 0
            support.add(child)
        assert set(parents) <= support
        if len(parents) == 1:
            assert (parents[0] + 1) % (repeated_prime ** 2) == 0
            obstruction = f"{repeated_prime}^2 divides {parents[0]} + 1"
        else:
            assert len(parents) == 2 and parents[0] != parents[1]
            assert all((p + 1) % repeated_prime == 0 for p in parents)
            obstruction = f"{repeated_prime} divides both successors of {parents}"
        print(f"r = {r:2d}: roots = {roots}")
        if edges:
            print("        forced edges =", ", ".join(f"{p} -> {q}" for p, q in edges))
        print("        obstruction:", obstruction)
    assert used_lucas == set(LUCAS_CERTIFICATES)
    assert len(used_lucas) == 43
    assert len(verified) == 138
    print()
    print(f"Verified {len(CASES)} classes, {len(used_lucas)} Lucas certificates,")
    print(f"and {len(verified)} prime nodes ({len(trial_verified)} trial-division nodes plus base 2).")
    print("No probabilistic primality assumptions. No Lean execution.")
    print("EXACT_FERMAT_CERTIFICATES_ACCEPTED")


if __name__ == "__main__":
    main()
