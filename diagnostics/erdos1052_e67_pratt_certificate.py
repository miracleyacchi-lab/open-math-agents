#!/usr/bin/env python3
"""Exact Lucas/Pratt primality certificate for the Erdős1052 e=67 branch.

This script checks a complete recursively factored n-1 primality
certificate using only standard-library integer arithmetic. It
certifies Q=(5**67+1)//6 as prime (47 decimal digits), plus 7717
and 17. This is an arithmetic certificate, not yet a Lean kernel proof
of the new numerical instance, and not a proof of the original H2.
"""
from math import gcd

Q = 11293772630057337854244300009061892827351888021

# Each entry: n -> (Lucas primitive root, complete prime factorization of n-1).
# All distinct prime divisors occur here, with exponents as listed.
CERT = {
    2: (1, {}),
    3: (2, {2:1}),
    5: (2, {2:2}),
    7: (3, {2:1,3:1}),
    11: (2, {2:1,5:1}),
    13: (2, {2:2,3:1}),
    17: (3, {2:4}),
    23: (5, {2:1,11:1}),
    29: (2, {2:2,7:1}),
    31: (3, {2:1,3:1,5:1}),
    37: (2, {2:2,3:2}),
    53: (2, {2:2,13:1}),
    67: (2, {2:1,3:1,11:1}),
    71: (7, {2:1,5:1,7:1}),
    103: (5, {2:1,3:1,17:1}),
    107: (2, {2:1,53:1}),
    127: (3, {2:1,3:2,7:1}),
    199: (3, {2:1,3:2,11:1}),
    521: (3, {2:3,5:1,13:1}),
    643: (11, {2:1,3:1,107:1}),
    2437: (2, {2:2,3:1,7:1,29:1}),
    3701: (2, {2:2,5:2,37:1}),
    5281: (7, {2:5,3:1,5:1,11:1}),
    7717: (2, {2:2,3:1,643:1}),
    38993: (3, {2:4,2437:1}),
    595123: (2, {2:1,3:1,11:1,71:1,127:1}),
    12207031: (6, {2:1,3:1,5:1,11:1,71:1,521:1}),
    190771747: (2, {2:1,3:1,11:2,71:1,3701:1}),
    5855734783: (3, {2:1,3:6,103:1,38993:1}),
    386478495679: (3, {2:1,3:1,11:1,5855734783:1}),
    Q: (2, {
        2:2, 3:1, 5:1, 7:1, 23:1, 31:1, 67:1, 199:1,
        5281:1, 595123:1, 12207031:1, 190771747:1, 386478495679:1
    }),
}

def certify_prime(n: int, verified: set[int]) -> None:
    if n in verified:
        return
    assert n in CERT, ("missing certificate", n)
    root, factors = CERT[n]
    if n == 2:
        assert root == 1 and not factors
        verified.add(2)
        return
    assert n > 2 and 1 < root < n
    prod = 1
    for p, exponent in factors.items():
        assert p < n and exponent > 0
        certify_prime(p, verified)
        prod *= p ** exponent
    assert prod == n - 1, ("incomplete full factorization", n)
    assert pow(root, n - 1, n) == 1, ("invalid Lucas Fermat check", n)
    for p in factors:
        assert gcd(pow(root, (n-1)//p, n) - 1, n) == 1, (
            "Lucas order witness failed", n, p
        )
    # Lucas' theorem: root has order n-1 modulo n, implying n prime.
    verified.add(n)

def main() -> None:
    verified = set()
    for n in (Q, 7717, 17):
        certify_prime(n, verified)
    assert 6 * Q == 5 ** 67 + 1
    assert (Q + 1) % 7717 == 0
    assert (7717 + 1) % 17 == 0
    assert 17 % 3 == 2
    assert len(verified) == len(CERT) == 31
    print("LUCAS_PRATT_COMPLETE_CERTIFICATE_ACCEPTED")
    print("RECURSIVELY_CERTIFIED_PRIMES", len(verified))
    print("Q", Q)
    print("SUCCESSOR_CHAIN", "5^67+1 -> Q -> 7717 -> 17")
    print("MATHEMATICAL_CONSEQUENCE", "odd v5(n) cannot be divisible by 67")
    print("NOTICE", "does not prove H2 uniform v2 bound or unitary-perfect finiteness")

if __name__ == "__main__":
    main()
