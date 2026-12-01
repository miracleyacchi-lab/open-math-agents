# Erdős 1052: support-prime residue obstruction (experimental Lean formalization)

**Date:** 2026-11-29. **Status:** an elementary proof (below) and two
independent finite integer certificates. The newly added Lean declarations
are **candidates pending the pinned Lean checker**, not official H2 proofs.

## New structural consequence

Assume the exact published H2 parent balance

```text
(2^a+1)(5^e+1) * product_{p in P}(p+1)
 = 2^(a+1) * 5^e * product_{p in P} p
```

where the odd primes in P are distinct, with 5 the sole repeated odd
prime, and **e is odd**. The parent theorem forbids primes 2 (as a member
of P) and any `q in P` satisfying `q ≡ 2 (mod 3)`. The previously
Lean-accepted support-closure lemma forces any odd prime q ≠ 5 dividing
`p+1`, for `p ∈ P`, into P.

**New necessary condition:** for `p ∈ P`, if
`p ≡ 1 (mod 3)` and `p ≡ 3 (mod 8)`, then `p ≡ 4 (mod 5)`.

Proof. Suppose on the contrary that p is not 4 mod 5. Put
`u=(p+1)/4`. Since p is 3 mod 8, u is odd.
Since p is 1 mod 3, u is 2 mod 3 (4 is 1 mod 3).
An odd positive integer congruent to 2 mod 3 has some prime factor
q congruent to 2 mod 3. Here q ≠ 2 because u is odd, and
q ≠ 5 because 5 cannot divide u (p not 4 mod 5).
Since q divides p+1, successor closure forces q into P, a
contradiction. This argument requires no factorization of u.

**Scope:** this is an infinite congruence restriction on *prime support*,
not a uniform upper bound for a, and does not rule out all odd e.

## Two new exact odd-e exclusions

```text
e divisible by 271:
  1627 prime, 5^271 ≡ -1 (mod 1627)
  11 prime, 11 | (1627+1), 11 % 3 = 2
  1627 % 3 = 1, 1627 % 8 = 3, 1627 % 5 = 2

e divisible by 283:
  28867 prime, 5^283 ≡ -1 (mod 28867)
  1031 prime, 1031 | (28867+1), 1031 % 3 = 2
  28867 % 3 = 1, 28867 % 8 = 3, 28867 % 5 = 2
```

For e odd with d | e (d odd), write e=d*t with odd t.
Then `5^d+1 | 5^e+1`, so the first prime q is forced into P,
violating the new residue condition directly. Alternatively, the
**previously kernel-accepted** general two-generation seed theorem
forces the second prime r into P and gives the same contradiction.
Thus `271 ∤ e` and `283 ∤ e` are mathematical consequences
of the original H2 parent, conditional only on its hypotheses.

The Lean file `Erdos1052OddFiveTwoAdic.lean` on this branch
contains the new residue theorem and two specializations using
the established generic seed theorem. The checker must certify
all four newly named theorem declarations and their axiom reports;
do not mistake successful integer certificates for Lean success.

## Reproduce

```bash
python3 -I -X utf8 diagnostics/erdos1052_residue_and_two_seeds.py
bash diagnostics/check_erdos1052_odd_five_local.sh
```

To be mathematically decisive for the original assigned H2 one still
needs a bound `a <= A` independent of n/e/P. This work does not
establish such a bound, and does not solve the original Erdos 1052.
