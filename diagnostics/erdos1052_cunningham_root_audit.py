#!/usr/bin/env python3
"""Exact finite audits for source roots and unary pure-2 Cunningham chains.

Run: python3 -I -X utf8 erdos1052_cunningham_root_audit.py
Only Python's standard library is required. Every primality statement in this
small audit is proved by trial division. Numerical lower bounds are never
asserted to be prime. Local configurations are not asserted to solve (E).

Conventions:
  a = 2^t s, s odd; a source root g is an odd prime dividing 2^a + 1.
  A Cunningham run of L STEPS has L+1 prime terms q_0,...,q_L,
  q_i = 2^i (q_0 - 1) + 1.

Proved mathematical facts (the program supplies controls, not their proofs):
  ord_g(2)=2^(t+1)d, d|s. For t>=2, 2^(t+2)d divides g-1.
  In an unbranched pure-2 component, v2(g-1)=1+L, where L is
  the terminal run of u=1 steps q'=2^u q-1. Hence L>=t+1 for t>=2.
  A prime Cunningham run satisfies L<ord_{q0}(2)<=q0-1.
  If ord_p(2)=p-1 and p-1<=L, then p divides q0-1.
  If q0=2^r-1 is prime, then L<r and (p-1)|(r-1).

Pure-2 trees may branch. The unary run conclusion cannot be applied to them
without a separate argument excluding or controlling branch vertices.
"""

from fractions import Fraction
from math import isqrt, lcm, prod


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def valuation(n, p):
    assert n > 0 and p >= 2
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def prime_factors(n):
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def order_two(p):
    assert p > 2 and is_prime(p)
    z = 1
    for h in range(1, p):
        z = 2 * z % p
        if z == 1:
            return h
    raise AssertionError("Fermat's theorem failed")


def primitive_root_primes(max_p):
    return [p for p in range(3, max_p + 1, 2)
            if is_prime(p) and order_two(p) == p - 1]


def prime_run(q0):
    assert is_prime(q0) and q0 > 2
    terms = [q0]
    while is_prime(2 * terms[-1] - 1):
        terms.append(2 * terms[-1] - 1)
    return terms, 2 * terms[-1] - 1


def source_order_controls():
    count = 0
    strengthened = 0
    for a in range(1, 25):
        t = valuation(a, 2)
        s = a >> t
        fac = prime_factors((1 << a) + 1)
        assert prod(p ** multiplicity for p, multiplicity in fac.items()) == (1 << a) + 1
        for g in fac:
            assert is_prime(g)
            h = order_two(g)
            assert valuation(h, 2) == t + 1
            d = h >> (t + 1)
            assert s % d == 0 and d % 2 == 1
            assert (g - 1) % h == 0
            if t >= 2:
                assert g % 8 == 1
                assert pow(2, (g - 1) // 2, g) == 1
                assert (g - 1) % (2 * h) == 0
                strengthened += 1
            count += 1
    print(f"Source controls: a=1..24, {count} prime-factor occurrences verified;")
    print(f"  {strengthened} occurrences satisfy the t>=2 strengthened divisibility.")


def chain_controls():
    checked = 0
    max_steps = 0
    for seed in range(3, 1001, 2):
        if not is_prime(seed):
            continue
        terms, first_composite = prime_run(seed)
        steps = len(terms) - 1
        h = order_two(seed)
        return_term = (1 << h) * (seed - 1) + 1
        assert return_term > seed and return_term % seed == 0
        assert steps < h <= seed - 1
        assert seed > steps + 1
        for p in primitive_root_primes(steps + 1):
            assert p < seed and (seed - 1) % p == 0
        for i, q in enumerate(terms):
            assert q == (1 << i) * (seed - 1) + 1
            assert valuation(q - 1, 2) == valuation(seed - 1, 2) + i
        assert not is_prime(first_composite)
        checked += 1
        max_steps = max(max_steps, steps)
    print(f"Cunningham controls: all {checked} odd prime seeds <=1000 checked;")
    print(f"  largest observed run length is {max_steps} STEPS (a finite statistic).")
    print("Length convention control: 3,5 has 2 TERMS but 1 STEP.")
    print("  p=3 has p-1=2, yet 3 does not divide 3-1: a TERMS formulation needs correction.")
    assert is_prime(3) and is_prime(5) and order_two(3) == 2 and 2 % 3 != 0
    # This generic chain includes 5, so is not an admissible ordinary-prime forest.


def reset_controls():
    tested = 0
    for q in range(3, 100, 2):
        if not is_prime(q):
            continue
        for u in range(1, 9):
            qp = (1 << u) * q - 1
            expected = valuation(q - 1, 2) + 1 if u == 1 else 1
            assert valuation(qp - 1, 2) == expected
            tested += 1
    print(f"Reset/increment identity: {tested} odd-prime/input-exponent pairs verified.")
    chain = [7, 13, 103, 823]
    exponents = [1, 3, 3]
    assert all(is_prime(q) for q in chain)
    for q, qp, u in zip(chain, chain[1:], exponents):
        assert qp + 1 == (1 << u) * q
    print("  Prime chain 7 -> 13 -> 103 -> 823 has exponents 1,3,3 and v2(q-1)=1,2,1,1.")


def mersenne_controls():
    print("Mersenne-seed finite controls (not an upper bound on possible lengths):")
    for r in [2, 3, 5, 7, 13, 17, 19]:
        seed = (1 << r) - 1
        assert is_prime(r) and is_prime(seed)
        assert order_two(seed) == r
        terms, first_composite = prime_run(seed)
        steps = len(terms) - 1
        assert steps < r
        for p in primitive_root_primes(steps + 1):
            assert (r - 1) % (p - 1) == 0
        print(f"  r={r}: {terms}; next={first_composite}, composite")


def bounds_table():
    print("Necessary lower bounds for UNBRANCHED pure-2 source components (t>=2):")
    print("  Lmin=t+1; A=product of primitive-root primes p with p-1<=Lmin;")
    print("  D=lcm(p-1); q0>=2*A+1; g>=2^(Lmin+1)*A+1.")
    print("  If the terminal run starts at a Mersenne leaf, D divides r-1.")
    print("  The lower-bound integers below are NOT asserted to be prime.")
    for t in [2, 3, 4, 5, 10, 20, 24, 33, 35, 51]:
        steps = t + 1
        ps = primitive_root_primes(steps + 1)
        product_p = prod(ps)
        modulus = lcm(*(p - 1 for p in ps))
        lower_root = (1 << (steps + 1)) * product_p + 1
        print(f"  t={t:2}; Lmin={steps:2}; primes={ps}; A={product_p}; D={modulus}; g>={lower_root}")
    ps20 = primitive_root_primes(22)
    assert ps20 == [3, 5, 11, 13, 19]
    assert prod(ps20) == 40755
    assert lcm(*(p - 1 for p in ps20)) == 180
    assert (1 << 22) * 40755 + 1 == 170938859521
    print("  Thus t>=20 forces q0>=81511 and g>=170938859521 in the unary case;")
    print("  a Mersenne-start run also forces r=1 mod 180 and r>=181.")


def local_configuration_controls():
    # Source-compatible pure branch; not a full solution of (E).
    g, a = 433, 36
    assert all(is_prime(p) for p in [g, 7, 31])
    assert g + 1 == 2 * 7 * 31
    assert 7 + 1 == 2 ** 3 and 31 + 1 == 2 ** 5
    assert pow(2, a, g) == g - 1
    assert order_two(g) == 72
    assert valuation(a, 2) == 2 and valuation(g - 1, 2) == 4
    assert all(valuation(p + 1, 5) == 0 for p in [g, 7, 31])
    print("Branch boundary control: 433 | 2^36+1 and ord_433(2)=72;")
    print("  433+1=2*7*31, 7+1=2^3, 31+1=2^5. This pure-2 tree branches.")
    print("  v2(433-1)=4 does not arise from a terminal unary Cunningham run.")
    # Odd-divisor transfer in a purely Cunningham Mersenne-to-root chain.
    r, steps, root, source_a, d = 5, 1, 61, 30, 15
    assert root == (1 << (steps + 1)) * ((1 << (r - 1)) - 1) + 1
    assert is_prime(root) and is_prime((1 << r) - 1)
    assert order_two(root) == 60 and pow(2, source_a, root) == root - 1
    assert ((1 << (r - 1)) - 1) % d == 0
    print("Odd-divisor transfer control: 31 -> 61, with 61 | 2^30+1,")
    print("  ord_61(2)=60=4*15 and 15 | 2^(5-1)-1.")
    print("Both local configurations above are NOT asserted to satisfy the full balance (E).")


def cunningham_class_mass_controls():
    """Check arithmetic supporting the uniform bound on the whole chain class.

    U consists only of complete UNBRANCHED pure-2 SOURCE components in S2,
    every nonleaf vertex u=1; every root divides the common source 2^a+1.
    Distinct components have distinct Mersenne leaves and therefore distinct r.
    The long-exponent controls below deliberately include composite exponents;
    they test rational inequalities, not primality or existence of those trees.
    """
    print("Uniform mass bounds for the UNBRANCHED pure-2, all-u=1 class U:")
    checked_formulas = 0
    for r in [3, 5, 13, 19]:
        seed = (1 << r) - 1
        terms, _ = prime_run(seed)
        assert len(terms) >= 2 and all(p != 5 for p in terms)
        for steps in range(len(terms)):
            chain = terms[:steps + 1]
            root = chain[-1]
            actual = prod((Fraction(p + 1, p) for p in chain), start=Fraction(1))
            formula = Fraction(1 << (r + steps), (1 << steps) * ((1 << r) - 2) + 1)
            x = Fraction(1, 1 << (r - 1))
            correction = Fraction(1, 1 << (r + steps))
            assert actual == formula == 1 / (1 - x + correction)
            assert actual < 1 / (1 - x)
            checked_formulas += 1
    print(f"  Exact F(T)=2^(r+L)/(2^L*(2^r-2)+1): {checked_formulas} actual prime chains checked.")

    two180 = 1 << 180
    geometric_tail = Fraction(1, two180 - 1)
    class_bound = Fraction(two180 - 1, two180 - 2)
    assert 1 / (1 - geometric_tail) == class_bound
    assert class_bound - 1 == Fraction(1, two180 - 2)
    assert two180 - 2 > 10**54
    assert class_bound - 1 < Fraction(1, 10**54)
    representative_index_sets = [[], [1], [1, 2, 3], [1, 3, 5]]
    for indices in representative_index_sets:
        xs = [Fraction(1, 1 << (180 * j)) for j in indices]
        finite_sum = sum(xs, Fraction(0))
        finite_product = prod((1 - x for x in xs), start=Fraction(1))
        assert finite_product >= 1 - finite_sum
        assert finite_sum < geometric_tail
        assert finite_product > 1 - geometric_tail > 0
        assert 1 / finite_product < class_bound
    for count in [1, 2, 3, 5]:
        finite_sum = sum((Fraction(1, 1 << (180 * j))
                          for j in range(1, count + 1)), Fraction(0))
        assert finite_sum == geometric_tail * (1 - Fraction(1, 1 << (180 * count)))
    print("  For t>=20: F(U)<(2^180-1)/(2^180-2)=1+1/(2^180-2)<1+10^(-54).")
    print("  Certified exact integer comparison: 2^180-2 > 10^54.")
    print("  Representative r=1+180*j product controls passed; NO primality is asserted for these r or leaves.")

    general_checks = 0
    for t in [2, 3, 20, 33, 100]:
        tail = Fraction(1, 1 << t)
        uniform_bound = Fraction(1 << t, (1 << t) - 1)
        assert uniform_bound == 1 / (1 - tail)
        assert Fraction(1) < uniform_bound  # Includes the empty U case.
        for count in [1, 2, 5, 20]:
            xs = [Fraction(1, 1 << (r - 1))
                  for r in range(t + 2, t + 2 + count)]
            finite_sum = sum(xs, Fraction(0))
            finite_product = prod((1 - x for x in xs), start=Fraction(1))
            assert finite_sum == tail * (1 - Fraction(1, 1 << count))
            assert finite_sum < tail
            assert finite_product >= 1 - finite_sum > 1 - tail
            assert 1 / finite_product < uniform_bound
            general_checks += 1
    print(f"  General-t geometric/product controls: {general_checks} cases passed.")
    print("  For t>=2: L>=t+1 and L<r give r>=t+2, hence F(U)<1/(1-2^(-t)).")
    print("  Therefore F(U)->1 as t->infinity, independently of e or the number of components.")
    print("  These bounds apply only to the specified unbranched class, not to all pure-2 trees.")


def main():
    print("ERDOS1052: source-root / Cunningham exact audit")
    print("All assertions are integer checks. No Artin or Mersenne infinitude assumption is used.")
    source_order_controls()
    chain_controls()
    reset_controls()
    mersenne_controls()
    bounds_table()
    local_configuration_controls()
    cunningham_class_mass_controls()
    print("PASS: all exact finite controls passed.")
    print("No contradiction for all H2 solutions, and no global finiteness theorem, is claimed.")


if __name__ == "__main__":
    main()
