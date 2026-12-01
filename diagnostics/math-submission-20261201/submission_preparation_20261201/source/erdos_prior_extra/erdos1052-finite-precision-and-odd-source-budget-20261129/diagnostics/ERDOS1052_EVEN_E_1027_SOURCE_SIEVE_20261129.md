# Erdős 1052 H2: universal forbidden 2-source prime residue, even e

**2026-11-29 JST. Original H2 uniform upper bound OPEN.**
This is a supplementary UNBOUNDED-IN-a necessary restriction on
individual ordinary source primes q, and an exact finite arithmetic sieve
for finding new excluded odd-multiple exponent families. The new
4 Lean declarations are CANDIDATES pending owner-machine compilation.

## Exact assumptions and elementary new theorem

Under the IMMUTABLE parent unitary-perfect balance

```text
(2^a+1)(5^e+1) prod_(p in P)(p+1)
 = 2^(a+1)5^e prod_(p in P)p,                 (E)
```

with P a finite set of distinct odd primes ≠5, let **e be even
and 8∤e**, as in the residual H2 even-five branch.

**Theorem:** for every odd prime q≠5 dividing `2^a+1`,

```text
1027 = 13·79  DOES NOT divide  q+1.
Equivalently q NOT congruent 1026 modulo 1027.
```

Proof: if `1027|q+1`, then `13|q+1` and `79|q+1`.
Because e even and 8∤e, exactly one of the following holds:

1. `e=2u` with u odd. Since `5²+1=26=2·13`,
   13 divides `5^e+1`. But q also lies in `2^a+1`
   and the successor q+1 contains 13, giving a duplicate
   ordinary prime on the LHS of (E).
2. `e=4u` with u odd. Since `5⁴+1=626=2·313`,
   313 divides `5^e+1`, so 313∈P. Its successor
   `313+1=2·157` forces 157∈P and
   `157+1=2·79` contains 79.
   The source q is in P and q+1 also contains 79.
   Moreover q cannot equal 157, since `1027∤158`.
   Hence TWO distinct supported successors supply 79.

Both contradict the original pinned
`FiveSupport.simple_prime` squarefree odd-support theorem.
No assumption about an upper bound on a, or on the size of q,
was used. This is a UNIFORM-IN-a residue restriction.

**Stronger than the previous all-e witness:** the earlier
`3·13·79=3081` divisor rule required the factor 3 to
cover the odd-e subcase. Since we now assume even e, the
factor 3 is unnecessary, giving the stronger modulus 1027.

## Universal odd-multiple exponent obstruction

If q is any ordinary prime with

```text
q | 2^d+1,  1027 | q+1,
```

then for every odd t,

```text
e even, 8∤e  ==> a != d*t.
```

Proof: `2^d+1 | 2^(dt)+1` for odd t, and apply the
source-prime residue theorem above.

A NEW simple seed, not among the preceding two
all-e-class d=7702,21566 witnesses:

```text
d = 1026, q = 2053 (prime),
2^1026 ≡ -1 (mod 2053),
2053+1 = 2054 = 2·13·79.
```

Thus **a≠1026·t for odd t** in the entire original H2
even-e, 8∤e branch. For example, both
`(a,e)=(1026,44)` and `(1026,46)`
pass the original DISPLAYED exponent-only conditions
but violate the exact balance by different 79/13
collision mechanisms. This does not assert other global
necessary constraints would have been satisfied.

## Complete exact finite sieve p≤1,000,000

The standard-library-only exact scan enumerates all integers
`q=1027k−1≤1,000,000`, proves primality by full trial division,
and computes exact `ord_q(2)` from a full prime
factorization of q−1. If the order is 2d, then
`q|2^d+1` and the odd-power divisibility formula
excludes every `a=d*(odd)` for even e, 8∤e.

**Independent reproducible results:**

```text
prime q=1027k−1 below one million:           88
primes q with even ord_q(2) (excluded seeds): 63
seeds d passing DISPLAYED H2 a filters:       30
```

For the 30 displayed-admissible d, the e sample
values 44 and 46 each pass displayed e conditions.
These 30 are finitely DISCOVERED infinite forbidden
families, not necessarily 30 logically independent
new exclusions; some could be covered by prior
parent/conjecture reductions. The arithmetic scan
is not exhaustive over all q or d.

The script `diagnostics/erdos1052_even_e_1027_source_sieve.py`
contains assertions checking the exact counts, order residues,
selected odd multiples, and all original displayed
exponent-only constraints for 44 and 46. It uses NO
probable-prime oracle, optimizer, external package, or floating
point arithmetic.

## Lean candidate status and owner reproduction

The parent 12 auxiliary declarations on PR #31
were ALREADY owner-kernel accepted (9 PR #30
+ 3 new universal all-three-e-class lemmas),
with `EXIT_CODE=0` and
`ERDOS1052_ALL_THREE_FIVE_CLASSES_TWELVE_LEMMAS_LEAN_KERNEL_ACCEPTED`.

This derivative branch adds FOUR new declarations
to `diagnostics/Erdos1052EvenFiveSourceBranches.lean`:

1. `no_1027_divisor_in_two_source_successor_when_five_even`
2. `two_source_prime_avoids_neg_one_mod_1027_when_five_even`
3. `exclude_odd_two_seed_with_1027_successor_when_five_even`
4. `exclude_a1026_odd_multiple_when_five_even`

They are candidates until the exact pinned checker
`diagnostics/check_erdos1052_even_e_1027_source_pinned.sh`
returns `ERDOS1052_EVEN_E_1027_SOURCE_SIEVE_SIXTEEN_LEMMAS_LEAN_KERNEL_ACCEPTED`
with EXIT_CODE=0. A combined owner Git Bash script
`diagnostics/check_erdos1052_even_e_1027_bundle.sh`
replays all earlier arithmetic checks plus the new
88/63/30 count before invoking Lean.

These results do **not** bound a=v₂(n) uniformly.
They provide a rigorous global residue restriction
on individual source prime factors and a reproducible
list of forbidden dyadic families for the special H2
even-e subbranch. Erdős 1052 and H2 remain OPEN.

Main research draft:
https://github.com/miracleyacchi-lab/open-math-agents/pull/31
Original problem:
https://www.erdosproblems.com/1052

## Verified owner-machine pinned kernel acceptance — 2026-11-29

The owner supplied the actual Git Bash result from the exact branch-pinned
arithmetic-and-Lean bundle:

```text
EXIT_CODE=0
EVEN_E_H2_SOURCE_CLASS_AND_NEW_COLLISION_FAMILIES_ACCEPTED
TWO_EVEN_E_SOURCE_AWARE_LOCAL_LP_COUNTERMODELS_ACCEPTED
EXACT_SOURCE_PRIME_1027_RESIDUE_ARITHMETIC_ACCEPTED
ERDOS1052_EVEN_E_1027_SOURCE_SIEVE_SIXTEEN_LEMMAS_LEAN_KERNEL_ACCEPTED
ERDOS1052_EVEN_E_1027_SOURCE_CERTIFICATES_AND_SIXTEEN_LEMMAS_ACCEPTED
```

The checker compiles the exact pinned upstream parent and audits all 16
named auxiliary declarations against standard Lean axioms, with no
`sorryAx`. The first 12 were previously owner-accepted; the 4 added
in this branch are **now owner-machine kernel accepted**, increasing
the documented five-only-repeated-prime H2 supplementary groups to
**57** (14+5+9+3+3+7+9+3+4, excluding separately tracked e67/e94).

This is a formal proof of further *necessary congruence/prime-source
restrictions*, NOT the original unbounded H2 theorem. The 63 finite
witnesses do not show that the complement of excluded exponents is
finite. A global bound on `a=v₂(n)` remains OPEN. Future priority
should be structural abundance/source-exhaustion/budget theorems
that hold for every sufficiently large a, not counting excluded
congruence classes.
