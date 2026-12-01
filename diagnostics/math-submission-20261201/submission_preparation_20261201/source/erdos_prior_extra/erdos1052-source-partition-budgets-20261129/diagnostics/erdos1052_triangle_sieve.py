#!/usr/bin/env python3
"""Bounded exact search for forbidden prime-successor triangles in H2.

The structural implication follows from the original unitary-perfect
balance and squarefree support. This finite scan does not establish H2.
No third-party packages.
"""
from math import isqrt
LIMIT = 100_000

def least_prime_factors(n):
    least = list(range(n+1))
    least[0] = 0
    least[1] = 1
    for p in range(2, isqrt(n)+1):
        if least[p] == p:
            for m in range(p*p, n+1, p):
                if least[m] == m:
                    least[m] = p
    return least

def prime_factors(n, least):
    output = []
    while n > 1:
        p = least[n]
        output.append(p)
        while n % p == 0:
            n //= p
    return output

def multiplicative_order(base, p, least):
    order = p - 1
    for q in prime_factors(order, least):
        while order % q == 0 and pow(base, order//q, p) == 1:
            order //= q
    return order

def main():
    least = least_prime_factors(LIMIT+2)
    rows = []
    for p in range(7, LIMIT+1):
        if least[p] != p or p == 5:
            continue
        fac = [q for q in prime_factors(p+1, least) if q not in (2,5)]
        pairs = [(q,r) for r in fac for q in fac
                 if q != r and (r+1)%q == 0]
        if not pairs:
            continue
        q,r = pairs[0]
        order = multiplicative_order(5,p,least)
        if order % 2:
            continue
        d = order//2
        if not (41 <= d <= 400) or d%8 == 0:
            continue
        assert pow(5,d,p) == p-1
        assert (p+1)%r == 0 and (p+1)%q == 0 and (r+1)%q == 0
        assert all(least[v] == v for v in (p,q,r))
        rows.append((d,p,r,q))
    for d,p,r,q in sorted(rows):
        print(f"d={d:<4} p={p:<6} r={r:<6} q={q:<4} "
              f"parity={'even' if d%2==0 else 'odd'}")
    print(f"BOUNDED_EXACT_TRIANGLE_WITNESSES={len(rows)} LIMIT={LIMIT}")

if __name__ == '__main__':
    main()
