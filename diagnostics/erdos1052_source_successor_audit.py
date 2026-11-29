#!/usr/bin/env python3
"""Exact source-successor collision certificates for Erdős 1052 H2.

Each checked triple (base, d, p, q) means:
- p and q are distinct odd primes outside {2,5};
- both p and q divide base**d + 1;
- q divides p + 1.

Thus for every odd t, a=d*t (base=2) or e=d*t (base=5)
is incompatible with the unchanged unitary-perfect balance.

The exact checks prove finite modular facts only. They do NOT solve H2
or replace the pinned Lean kernel check of the universal implication.
"""
from math import isqrt

# The e=254 instance is valid but also excluded by the older
# all-parity prime_support result, because 18797 % 3 = 2.
# e=2162 has p,q both 1 mod 3, so is not excluded by that
# particular older support-congruence argument.
WITNESSES = (
    (2, 38, 457, 229),
    (2, 42, 1429, 13),
    (2, 78, 313, 157),
    (5, 254, 18797, 13),
    (5, 2162, 12973, 13),
)
EXCLUDED_ODD_E_DIVISORS = (
    5, 6, 7, 8, 10, 12, 13, 14, 16, 19,
    20, 22, 26, 28, 29, 31, 32, 34, 37, 38,
)

def isprime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % k != 0 for k in range(3, isqrt(n)+1, 2))

def verify(base: int, d: int, p: int, q: int) -> None:
    assert base in (2, 5) and d > 0
    assert p != q and p not in (2, 5) and q not in (2, 5)
    assert isprime(p) and isprime(q)
    assert pow(base, d, p) == p - 1
    assert pow(base, d, q) == q - 1
    assert (p + 1) % q == 0
    print(f"SOURCE_SUCCESSOR_WITNESS_ACCEPTED base={base} d={d} p={p} q={q}")

def sieve_spf(n: int) -> list[int]:
    spf = list(range(n+1))
    for p in range(2, isqrt(n)+1):
        if spf[p] == p:
            for k in range(p*p, n+1, p):
                if spf[k] == k:
                    spf[k] = p
    return spf

def factors(n: int, spf: list[int]) -> list[int]:
    out = []
    while n > 1:
        p = spf[n]
        out.append(p)
        while n % p == 0:
            n //= p
    return out

def order(base: int, p: int, spf: list[int]) -> int:
    k = p - 1
    for q in factors(k, spf):
        while k % q == 0 and pow(base, k//q, p) == 1:
            k //= q
    assert pow(base, k, p) == 1
    return k

def scan(max_prime: int = 250000, max_d: int = 2500):
    spf = sieve_spf(max_prime + 2)
    found = set()
    for p in range(7, max_prime + 1):
        if spf[p] != p or p == 5:
            continue
        for base in (2, 5):
            ordp = order(base, p, spf)
            if ordp % 2:
                continue
            d = ordp // 2
            if d > max_d:
                continue
            for q in factors(p+1, spf):
                if q > 5 and pow(base, d, q) == q-1:
                    found.add((base, d, p, q))
    return found

def main():
    for row in WITNESSES:
        verify(*row)
    # The original H2 displayed finite e-exponent filter does not
    # exclude the even seed 2162 as an odd multiple of any listed d.
    e = 2162
    assert e >= 41 and e % 8 != 0
    assert all(e % (2*d) != d for d in EXCLUDED_ODD_E_DIVISORS)
    assert (12973 % 3, 13 % 3) == (1, 1)
    found = scan()
    assert all(row in found for row in WITNESSES)
    n_two = sum(1 for r in found if r[0] == 2)
    n_five = len(found) - n_two
    print(f"BOUNDED_SOURCE_SUCCESSOR_ROWS={len(found)} BASE2={n_two} BASE5={n_five}")
    print("SOURCE_SUCCESSOR_EXACT_INTEGER_AUDIT_ACCEPTED")

if __name__ == "__main__":
    main()
