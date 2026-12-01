#!/usr/bin/env python3
"""Exact finite arithmetic audit for the infinite prime-chain lemma.

This audits the finite telescoping identities and the affine-period
obstruction used in ERDOS1052_COMPACTNESS_AND_IRRATIONAL_CHAIN_20261129.md. It does NOT
claim that finitely many tests prove irrationality of an infinite
product, that infinite prime chains exist, or that Erdős 1052 H2 is
proved. The infinite theorem has a separate mathematical proof.

No third-party packages, floating-point arithmetic, probable-prime
oracles, network access, or environment-specific paths are used.
"""

from fractions import Fraction
from itertools import product


def is_prime(n: int) -> bool:
    """Deterministic trial division, only used for small audit controls."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def check_finite_identities(start: int, gaps: tuple[int, ...]) -> int:
    """Verify both exact identities at every finite prefix.

    The identities hold for integer chains even if an intermediate
    number is composite; primality is needed only for the contradiction
    in the infinite theorem.
    """
    assert start >= 3 and start % 2 == 1
    assert all(k >= 1 for k in gaps)
    value = start
    exponent_sum = 0
    binary_sum = Fraction(0)
    abundancy = Fraction(start + 1, start)
    assert Fraction(value, 2**exponent_sum) == start - binary_sum
    assert abundancy == Fraction(start + 1, 1) / (start - binary_sum)
    checks = 1
    for k in gaps:
        previous = value
        value = (2**k) * previous - 1
        assert value > previous and value % 2 == 1
        exponent_sum += k
        binary_sum += Fraction(1, 2**exponent_sum)
        abundancy *= Fraction(value + 1, value)
        assert Fraction(value, 2**exponent_sum) == start - binary_sum
        assert abundancy == Fraction(start + 1, 1) / (start - binary_sum)
        assert binary_sum < 1
        checks += 1
    return checks


def affine_block(gaps: tuple[int, ...]) -> tuple[int, int]:
    """Compose x -> 2^k*x-1 over one period, returning A,C for A*x-C."""
    assert gaps and all(k >= 1 for k in gaps)
    a, c = 1, 0
    for k in gaps:
        a *= 2**k
        c = 2**k * c + 1
    assert a == 2 ** sum(gaps)
    assert 1 <= c <= a - 1
    return a, c


def check_periodic_obstruction(q: int, period: tuple[int, ...]) -> int:
    """Check the cycle returning to zero and its composite integer term.

    Starting at the odd prime q, repetition of this multiplier period
    cannot produce primes forever. The map modulo q is a permutation;
    the first return to zero takes at most q iterations of the block.
    """
    assert is_prime(q) and q % 2 == 1
    a, c = affine_block(period)
    # Verify the block formula independently by composing each step.
    direct = q
    for k in period:
        direct = 2**k * direct - 1
    assert direct == a * q - c
    assert len({(a * residue - c) % q for residue in range(q)}) == q

    residue = 0
    first_return = None
    for t in range(1, q + 1):
        residue = (a * residue - c) % q
        if residue == 0:
            first_return = t
            break
    assert first_return is not None
    # Independently evaluate the exact unbounded integer recurrence.
    value = q
    for _ in range(first_return):
        old = value
        value = a * value - c
        assert value > old
    geometric_sum = (a**first_return - 1) // (a - 1)
    assert (a - 1) * geometric_sum == a**first_return - 1
    assert value == a**first_return * q - c * geometric_sum
    assert value > q and value % q == 0
    # q is a proper divisor, so this term is composite without a
    # primality test of the potentially large resulting integer.
    assert 1 < q < value
    return first_return


def audit_actual_prime_prefixes() -> tuple[int, int]:
    """Audit genuine short prime-chain prefixes as non-vacuous controls."""
    count = identity_checks = 0

    def visit(start: int, value: int, gaps: tuple[int, ...]) -> None:
        nonlocal count, identity_checks
        count += 1
        identity_checks += check_finite_identities(start, gaps)
        if len(gaps) == 5:
            return
        for k in range(1, 7):
            nxt = 2**k * value - 1
            if nxt <= 200_000 and is_prime(nxt):
                visit(start, nxt, gaps + (k,))

    for start in (3, 7, 31, 127):
        assert is_prime(start)
        visit(start, start, ())
    assert count > 10
    return count, identity_checks


def main() -> None:
    primes = tuple(q for q in range(3, 102, 2) if is_prime(q))
    periods = tuple(
        gaps for length in range(1, 4)
        for gaps in product(range(1, 5), repeat=length)
    )
    assert len(primes) == 25 and len(periods) == 84
    periodic_checks = identity_checks = 0
    largest_return = 0
    for q in primes:
        for period in periods:
            largest_return = max(
                largest_return, check_periodic_obstruction(q, period)
            )
            identity_checks += check_finite_identities(q, period * 2)
            periodic_checks += 1
    actual_prefixes, actual_identity_checks = audit_actual_prime_prefixes()

    print("EXACT_AFFINE_PERIOD_OBSTRUCTIONS_ACCEPTED", periodic_checks)
    print("EXACT_FINITE_TELESCOPING_PREFIXES_ACCEPTED", identity_checks)
    print("ACTUAL_PRIME_CHAIN_PREFIX_CONTROLS", actual_prefixes)
    print("ACTUAL_PRIME_CHAIN_TELESCOPING_CHECKS", actual_identity_checks)
    print("LARGEST_FIRST_RETURN_IN_CONTROL_BOX", largest_return)
    print("FINITE_ARITHMETIC_AUDIT_ONLY")
    print("INFINITE_IRRATIONALITY_HAS_SEPARATE_MATHEMATICAL_PROOF")
    print("ORIGINAL_H2_UNIFORM_BOUND_NOT_PROVED")


if __name__ == "__main__":
    main()
