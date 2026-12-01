# Erdős 1052 H2: exact even dyadic-exponent exclusion through a=240

**Research note, 2026-11-29 JST. Original H2 remains UNSOLVED.**
This is a proof by finite exact integer certificates, conditional on
the unchanged published one-repeated-five unitary-perfect balance.
It is **not** a Lean kernel-accepted proof of the 360-case statement
and supplies a LOWER, not the required UPPER, bound on v₂(n).

## Conditional finite theorem

Suppose

```text
n = 2^a * 5^e * ∏_{p in P} p, with a>0, e≥5,
P a finite set of DISTINCT odd primes other than 5,
(2^a+1)(5^e+1)∏(p+1) = 2^(a+1)5^e∏p.      (E)
```

Assume a is even and **8∤e** (a condition of the official
residual H2 branch). Then

```text
a ≥ 242.
```

**Exactly 120 even values of a in [2,240]** are eliminated,
in each of the three exhaustive classes
e odd, e=2·odd, and e=4·odd: **360/360** finite cases.

The earlier independently checked branch
`research/erdos1052-finite-dyadic-2-78-20261129`
covers the first 39 values (117 cases), including an
exact rational-product bound for a=22.
This branch adds the next 81 values (243 cases):
`a=80,82,...,240`.

## Common mathematical deductions from the original balance

Any odd prime q≠5 dividing `2^a+1`, `5^e+1`, or
a successor `p+1` of a supported prime p∈P is itself
in the squarefree support P. Hence:
- No such q can occur twice anywhere on the LHS.
- No q² can divide a source or a successor factor.
- If e is odd, the previously Lean-accepted
  `no_bad_simple_odd` says each p∈P avoids p≡2 mod3.
- Taking 2-adic valuations of (E) gives
  `a = Σ_{p∈P} v₂(p+1)`.
- If a partial forced support already saturates the budget,
  5-adic valuations fix e, sometimes contradicting e≥5.

For e odd the prime 3 divides 5^e+1.
For e=2·odd, the prime 13 divides 5^e+1.
For e=4·odd, the prime 313 divides 5^e+1.

The verifier checks only **selected** prime divisors of
`2^a+1`; no complete factorization of that huge integer
is required. Every detected violation remains valid if
additional unexamined primes existed.

## Exact extended checker and independent numerical result

```bash
python3 -I -X utf8 diagnostics/erdos1052_exact_finite_a_2_to_78.py
python3 -I -X utf8 diagnostics/erdos1052_a22_product_bound.py
python3 -I -X utf8 diagnostics/erdos1052_even_a_80_to_240_exact.py
```

The third script is **standalone, Python standard library only**:
it constructs a prime sieve to 2,000,000 and independently
trial-divides every selected factor and every successor.
Additional exact source primes for a=106,142,166 are
15,358,129; 148,587,949; 13,063,537 respectively.
Every one passes exact trial-division and a modular divisibility
test. No probable-prime oracle or floating-point calculation.

The third script gave the following fully checked output:

```text
A128_PRATT_FULLY_FACTORED_LUCAS_CERTIFICATE_ACCEPTED 14
A128_SOURCE_SUCCESSOR_COLLISION_ACCEPTED 59649589127497217 733 367 23 3
CHECKED_EVEN_A_80_TO_240=81; PARITY_CLASSES=3; EXCLUDED=243_OF_243
REASONS {'ODD_E_FORBIDDEN_MOD3': 70, 'SUCCESSOR_SQUARE': 95,
         'DUPLICATE_PRIME': 66, 'A128_PRATT_COLLISION': 3,
         'SOURCE_SQUARE': 9}
ALL_EVEN_A_80_TO_240_EXACT_CERTIFICATES_ACCEPTED
IF_8_NOT_DIVIDES_E_AND_E_AT_LEAST_5: COMBINED_WITH_A_2_TO_78_GIVES_A_AT_LEAST_242
```

The previous separate exact rational and finite certificates
verify 117/117 for [2,78]. Together that is 360/360.

## The large a=128 case and genuine primality

Unlike small residues, a=128 needs a 17-digit prime
`p=59649589127497217` dividing `2^128+1`.

The verifier contains a complete **Lucas/Pratt primality
certificate** with 14 recursively verified primes: each
node records the full prime-power factorization of `p-1`,
a witness `g`, and checks `g^(p-1)=1 mod p` and
`gcd(g^((p-1)/r)-1,p)=1` for EVERY distinct prime r|p-1.
The base case is prime 2. This is an exact mathematical
primality criterion, not a probabilistic test.

Once p is proven prime, the following exact integer
divisibilities make a=128 impossible for **every e**:

```text
p | 2^128+1
3 | p+1       and 733 | p+1
367 | 733+1
23 | 367+1
3 | 23+1
```

The primes 733,367,23,3 are independently trial-proven.
The source-support closure forces all of p,733,367,23 into P.
Since the two distinct primes p and 23 have successor
factors divisible by 3, the LHS contains 3² while the
RHS contains 3 at most once. Contradiction.

## Literature / limitations

These are conditional finite restrictions, **not** an upper
bound on a and **not** proof of finiteness of unitary-perfect
numbers. The known five examples, including the one with
a=18,e=4, do not contradict the statement e≥5.

The [1988 Wall theorem](https://www.fq.math.ca/Scanned/26-4/wall.pdf)
already requires at least nine odd prime-power components
for any *new* unitary-perfect number. The independent
[OEIS A002827](https://oeis.org/A002827) also records
strong published bounds in the 3∤n branch. These
are separate from this exponent-specific result.

In particular, **repeatedly increasing a finite lower
cutoff cannot by itself solve H2**. The exact missing
task is to establish `a ≤ A` for all possible actual
numbers in the original residual H2 class, or to prove
that class empty. No official solved-claim PR is warranted.

The large a=128 primality assertion has been checked by
the independent exact integer verifier, **not yet by the
Lean kernel**.
