#!/usr/bin/env python3
"""Exact audits for two dyadic tails, odd gaps, and the mod-5 digit restriction.

This script proves finite certificates, not an irrationality theorem for every
pair of infinite prime chains. All primality below uses complete trial division.
The nonprime controls explicitly fail primality and are not solutions of (E).
"""
from fractions import Fraction
from math import isqrt


def is_prime(n):
    return n >= 2 and (n == 2 or (
        n % 2 and all(n % d for d in range(3, isqrt(n) + 1, 2))))


def periodic_delta(word):
    numerator = 0
    total = 0
    for u in word:
        numerator = (numerator << u) + 1
        total += u
    return Fraction(numerator, (1 << total) - 1)


def complete_block_counts(residue, n):
    # Codes: "1","0000" for residue1; "001","0000" for residue3.
    f = [0] * (n + 1)
    f[0] = 1
    for k in range(1, n + 1):
        f[k] = (f[k - residue] if k >= residue else 0)
        f[k] += f[k - 4] if k >= 4 else 0
    return f


def prefix_states(seed, residue, n, require_primes=False):
    """All admissible n-bit prefixes, retaining every possible large next gap.

    Tuple: integer prefix, zero-run residue, last vertex, last-one position,
    complete finite vertex prefix. A digit1 closes one exponent.
    """
    assert residue in (1, 3)
    states = [(0, 0, seed, 0, (seed,))]
    for pos in range(1, n + 1):
        out = []
        for bits, zeros, q, last_one, chain in states:
            out.append((bits << 1, (zeros + 1) % 4, q, last_one, chain))
            if zeros == residue - 1:
                u = pos - last_one
                assert u % 4 == residue
                new = (q << u) - 1
                if not require_primes or is_prime(new):
                    out.append(((bits << 1) + 1, 0, new, pos, chain + (new,)))
        states = out
    assert len({s[0] for s in states}) == len(states)
    return states


def interval_candidates(p, r, target, n, require_primes=False):
    left = prefix_states(p, 1, n, require_primes)
    right = prefix_states(r, 1, n, require_primes)
    scale = 1 << n
    found = []
    for x, _, _, _, cx in left:
        for y, _, _, _, cy in right:
            if require_primes and set(cx).intersection(cy):
                continue
            low = Fraction((p * scale - x - 1) * (r * scale - y - 1),
                           scale * scale)
            high = Fraction((p * scale - x) * (r * scale - y),
                            scale * scale)
            if low <= target <= high:
                found.append((x, y, cx, cy, low, high))
    return found, len(left), len(right)


def main():
    print("ERDOS1052: two-tail binary and finite primality certificates")

    # Eventual mod5 locks are checked independently of the symbolic counts.
    transitions = {}
    for residue in (1, 2, 3):
        for u in (1, 3):
            nxt = (pow(2, u, 5) * residue - 1) % 5
            if nxt in (1, 2, 3):
                transitions[residue, u] = nxt
    expected = {(1, 1): 1, (1, 3): 2, (2, 1): 3, (3, 3): 3}
    assert transitions == expected
    print("Allowed mod5 transitions (state,u mod4)->next:", transitions)

    print("\nFinite prefix counts and exponential cover bounds:")
    rates = {1: Fraction(7, 5), 3: Fraction(5, 4)}
    for residue, rate in rates.items():
        assert rate ** (-residue) + rate ** (-4) < 1
        f = complete_block_counts(residue, 100)
        for n in range(101):
            assert f[n] <= rate**n
            count = sum(f[n - j] for j in range(4) if n >= j)
            assert count <= 4 * rate**n
            if n <= 16:
                assert len(prefix_states(31, residue, n)) == count
        for n in (4, 8, 12, 16):
            count = sum(f[n - j] for j in range(4) if n >= j)
            print("u mod4=", residue, " bits=", n, " prefixes=", count, sep="")
    assert rates[1]**2 / 2 == Fraction(49, 50)
    assert rates[1] * rates[3] / 2 == Fraction(7, 8)
    assert rates[3]**2 / 2 == Fraction(25, 32)
    print("Two-factor cover decay rates: 49/50, 7/8, 25/32.")
    print("The zero-measure conclusion does not exclude a specified rational.")

    print("\nDisjoint integer-chain controls:")
    p, r = 31, 151
    assert is_prime(p) and is_prime(r)
    assert Fraction(r - 1, p) > 4 and Fraction(r, p - 1) < 8
    print("For seeds31,151 the normalized ratio stays strictly between4 and8;")
    print("no two terms can coincide, for arbitrary positive exponent words.")

    z = periodic_delta((5,))
    assert z == Fraction(1, 31)
    product_limit = (p - z) * (r - z)
    assert product_limit == Fraction(4492800, 961)
    assert ((p << 5) - 1) == 991 and is_prime(991)
    assert ((((p << 5) - 1) << 5) - 1) == 31711 == 19 * 1669
    print("Constantu=5 gives rational product", product_limit)
    print("Both integer chains are disjoint and1 mod15, but31711=19*1669.")
    print("This does not satisfy all-primality or assert a prime counterexample.")

    # A nonperiodic gap word respecting even the stronger u=1 mod4 lock.
    qa, qb = p, r
    for n in range(1, 65):
        u = 5 if n & (n - 1) == 0 else 1
        assert u % 4 == 1
        qa, qb = (qa << u) - 1, (qb << u) - 1
        assert qa % 15 == 1 and qb % 15 == 1
    print("Aperiodic control: u_n=5 at powers of2, otherwise1.")
    print("Its gap word cannot be eventually periodic: unbounded1-runs,")
    print("infinitely many5s. This proves the associated delta is irrational.")
    print("It also has composite terms; no rational-product claim is made for it.")

    print("\nA complete finite two-prime-tail target exclusion:")
    target = Fraction(1 << 167, 3 * 5**66)
    # Complete fixed core: components3,31,and151->19; roots are disjoint.
    assert p + 1 == 32 and r + 1 == 8 * 19 and 19 + 1 == 4 * 5
    assert 3 + 1 == 4
    core_product = (Fraction(4, 3) * Fraction(32, 31)
                    * Fraction(152, 151) * Fraction(20, 19))
    assert core_product == Fraction(2**12 * 5, 3 * 31 * 151)
    c2 = Fraction(5**67, 2**155)
    assert 1 < c2 < 2
    assert core_product * 31 * 151 / target == c2
    assert p % 15 == r % 15 == 1
    print("Seeds31,151; fixed finite component3; both tails u=1 mod4.")
    print("R*=2^167/(3*5^66); U_D=12,V_D=1,k=67,m=155.")
    print("The resulting target C2=5^67/2^155 lies strictly between1 and2.")
    for n in (4, 8, 12, 16):
        unfiltered, left, right = interval_candidates(p, r, target, n, False)
        filtered, pleft, pright = interval_candidates(p, r, target, n, True)
        print("bits=", n, " digit-only pairs=", len(unfiltered),
              " prime/disjoint pairs=", len(filtered),
              " prefix counts=", (left, right, pleft, pright), sep="")
    good8, _, _ = interval_candidates(p, r, target, 8, True)
    raw12, _, _ = interval_candidates(p, r, target, 12, False)
    good12, _, _ = interval_candidates(p, r, target, 12, True)
    assert len(good8) == 1 and len(raw12) == 4 and not good12
    assert {(x, y) for x, y, *_ in raw12} == {
        (2114, 252), (2114, 254), (2114, 255), (2115, 248)}
    assert 62431 == 149 * 419
    for x, y, cx, cy, low, high in raw12:
        assert 62431 in cx
        assert 19321 in cy and 19321 == 139**2
        print(format(x, "012b"), format(y, "012b"),
              "force62431=149*419 and19321=139^2.")
    print("All admissible12-bit cylinders were exhausted with exact fractions.")
    print("Therefore those seeds and target admit no such pair of prime tails.")
    print("No actuale or S5 realizing these fixed k,m is asserted.")
    simple = Fraction(1 << 40, 5**12)
    simple_raw, _, _ = interval_candidates(p, r, simple, 4, False)
    simple_good, _, _ = interval_candidates(p, r, simple, 4, True)
    assert len(simple_raw) == 2 and not simple_good
    print("Additional control R*=2^40/5^12:2 digit pairs at4bits,0 prime pairs.")

    print("\nPASS: exact symbolic counts, disjointness, and finite target certificates.")
    print("General rational-product impossibility for two infinite prime tails")
    print("has not been proved here.")


if __name__ == "__main__":
    main()

