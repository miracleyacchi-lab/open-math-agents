# Exact bounded terminal-prime check: 1 <= k <= 13

For each integer `k` in the complete range `1 <= k <= 13`, set

$$
p_k=2\cdot5^{2k}-1.
$$

**Result:** no prime in this range admits an exponent `e` satisfying all
the exponent-side filters of the original H2 and `p_k | 5^e+1`.
This is a finite check, not an exclusion of terminal primes for arbitrary `k`.
It does not construct or disprove a full H2 candidate with `a`, `P`, and the
unitary-perfect balance equation.

## Complete classification

| k | p_k | Certificate / obstruction |
|---:|---:|---|
| 1 | 49 | Composite: divisor 7 |
| 2 | 1249 | Prime; least exponent 312; 8 divides 312 |
| 3 | 31249 | Prime; least exponent 868; 868 modulo 56 equals 28 |
| 4 | 781249 | Composite: divisor 7 |
| 5 | 19531249 | Composite: divisor 17 |
| 6 | 488281249 | Composite: divisor 113 |
| 7 | 12207031249 | Composite: divisor 7 |
| 8 | 305175781249 | Prime; least exponent 12715657552; 8 divides this exponent |
| 9 | 7629394531249 | Composite: divisor 127 |
| 10 | 190734863281249 | Composite: divisor 7 |
| 11 | 4768371582031249 | Composite: divisor 457 |
| 12 | 119209289550781249 | Prime; least exponent 9934107462565104; 8 divides this exponent |
| 13 | 2980232238769531249 | Composite: divisor 7 |

The largest `p_k` is below `2^64`. The verifier does not rely on that bound
for primality, nor does it use a probabilistic primality test.

## Exact prime and order certificates

| k | Factorization of p_k-1 | Lucas base | Exact order of 5 | Least positive exponent e with 5^e = -1 modulo p_k |
|---:|---|---:|---:|---:|
| 2 | 2^5 * 3 * 13 | 7 | 624 | 312 |
| 3 | 2^4 * 3^2 * 7 * 31 | 23 | 1736 | 868 |
| 8 | 2^7 * 3 * 13 * 17 * 313 * 11489 | 21 | 25431315104 | 12715657552 |
| 12 | 2^6 * 3^2 * 7 * 13 * 31 * 313 * 601 * 390001 | 11 | 19868214925130208 | 9934107462565104 |

The accompanying `terminal_probe.py` uses Python integer arithmetic and the
standard library only. It verifies all of the following:

1. Every displayed composite divisor is proper and divides the corresponding number.
2. Each displayed `p-1` factorization is exact. Every prime factor in it is
   proved prime by exhaustive trial division through its integer square root.
3. For the displayed Lucas base `g`, `g^(p-1) = 1 modulo p`, and
   `gcd(g^((p-1)/q)-1,p)=1` for every prime divisor `q` of `p-1`.
   These complete Lucas certificates establish primality.
4. For each proposed order `o`, `5^o=1 modulo p`, while
   `5^(o/q) != 1 modulo p` for every prime divisor `q` of `o`.
   These checks establish the exact order.
5. `5^(o/2)=-1 modulo p` and every requested H2 exponent-side filter is
   evaluated exactly.

The program prints the exact modular residues, factorizations, gcds, and all
failed filters. Run it as `python research/terminal_probe.py`.

## Filters checked

The exact conditions are `e >= 41`, `8` not dividing `e`, odd `e` implying
`e modulo 6 = 1`, and

$$
e\bmod(2d)\ne d
\quad\text{for}\quad
d\in\{5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38\},
$$

together with nondivisibility by `11497`, `18013`, and `11071`.

For `k=2`, the failed filters are `8 | e` and `e modulo 16 = 8`.
For `k=3`, the only failed filter is `e modulo 56 = 28`.
For `k=8,12`, the failed filters are `8 | e` and `e modulo 32 = 16`.

## Why all exponents are excluded, not just the least one

For an odd prime `p` with even order `o=ord_p(5)`, the solutions of
`5^e=-1 modulo p` are exactly

$$
e\equiv o/2\pmod{o},
$$

so they are the odd multiples of the least positive exponent `e_0=o/2`.
An odd multiple preserves `8 | e_0`. It also preserves
`e_0 modulo 56 = 28`. Thus each obstruction displayed in the classification
persists for every possible exponent at that prime.

This deterministic certificate is not a Lean kernel check. The certificate was subsequently integrated into the research branch by the lead agent; no upstream proof acceptance is claimed.
