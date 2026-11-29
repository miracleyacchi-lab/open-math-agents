# Erdős 1052 H2: exact finite range certificate for even dyadic exponents 2…78

**2026-11-29 JST. Updated status:** rigorous mathematical reduction plus an
independently executed finite integer certificate, **not** a Lean kernel
acceptance of this new range statement, **not** the official H2 theorem,
and **not** a claim that a=22 is realized by a unitary-perfect number.

## Exact conditional theorem

Assume the already-published one-repeated-five unitary-perfect
balance for n=2^a*5^e*∏_{p∈P}p, with a>0, e≥5, P a set of
distinct odd primes other than 5:

```text
(2^a + 1)(5^e + 1) ∏(p+1) = 2^(a+1) 5^e ∏p.     (E)
```

Also assume **8∤e**, as in the residual H2 branch. The combined
prime-chain and exact product certificates establish:

```text
2 ≤ a ≤ 78 and a even   ⇒   CONTRADICTION.
Thus a even and e≥5 and 8∤e   ⇒   a≥80.
```

This is a finite-range exclusion giving a necessary LOWER bound on
even a, not the global UPPER bound requested by H2.
Odd a and a>78 are not treated. The first numerical sub-check
narrows to a=22; the exact product inequality in the appended
proof excludes a=22 as well.

## Why the exact checker proves a mathematical conditional

The generic deductions use the actual identity (E), never
merely a congruence-only surrogate:

1. **Unique odd-prime budget.** Every q prime other than 2,5
   occurring in any LHS source or successor factor must occur
   exactly once across the entire LHS. The RHS has each such q
   to exponent 0 or 1. Parent `FiveSupport.simple_prime`
   formalizes the crucial squarefree implication.
2. **Support closure.** If p∈P, then every odd prime q≠5
   dividing p+1 must also lie in P.
3. **Odd-five restriction.** If e is odd, no p∈P has p≡2 (mod3).
   This is the already pinned Lean-accepted
   `FiveSupport.no_bad_simple_odd`.
4. **Exact 2-adic balance.** Since a>0 makes 2^a+1 odd and
   `v₂(5^e+1)=1`, taking valuations in (E) gives

   `a = Σ_{p∈P} v₂(p+1)`.

5. **Saturation consequence.** If a subset S⊆P forced by exact
   prime chains already satisfies `Σ_{p∈S}v₂(p+1)=a`,
   then P=S, because every other odd p would add ≥1.
   Taking 5-adic valuations of (E) yields

   `e = v₅(2^a+1) + Σ_{p∈S} v₅(p+1)`.

   If the RHS is <41, this contradicts the assigned e≥41.
6. **Every possible e parity is covered.** When 8∤e,
   exactly one of e odd; e=2*(odd); or e=4*(odd) occurs.
   From `5+1`, `5²+1`, `5⁴+1` we respectively
   force the prime 3, 13, or 313 into P.

The certificate table supplies a small set of selected primes
p dividing `2^a+1` for each a/class. The checker verifies
those primes by full integer trial division, verifies modular
divisibility, recursively factors each forced p+1 EXACTLY,
and detects at least one rigorous contradiction among:
- a repeated prime across sources/successors,
- a square of a non-5 odd prime in a source or successor,
- the odd-e mod-3 restriction,
- the 2-adic budget being exceeded,
- or 2-adic saturation forcing e<41.

Crucially, it **never needs to fully factor** `2^a+1`.
Unidentified primes can only enlarge P and the budget, so an
obstruction from a subset is already decisive.

## Independent exact computational verdict

Run with Python 3 standard library:

```bash
python3 -I -X utf8 diagnostics/erdos1052_exact_finite_a_2_to_78.py
```

The result was independently reproduced with a second verifier
using JavaScript BigInt for modular arithmetic and separate
integer factorization logic on the stored certificate table.

```text
CLASS=odd EXCLUDED=38/39
CLASS=e2 EXCLUDED=39/39
CLASS=e4 EXCLUDED=38/39
ONLY_REMAINING_A_IN_TESTED_EVEN_RANGE=22
COVERED_COMBINATIONS=115 OF 117
EXACT_FINITE_A_CERTIFICATES_ACCEPTED
```

There are 39 even a values in [2,78] and 3 e-classes.
The two unexcluded **pairs of conditions** are
(a=22,e odd) and (a=22,e≡4 mod8).
For a=22 with e≡2 mod4, the 2113→7 and 13→7
collision excludes the case.
Remaining conditions do NOT assert existence.

Examples of the saturation argument:
- a=2,e odd: forced P⊇{3}, and v₂(3+1)=2=a.
  Hence P={3}, v₅(2²+1)=1 forces e=1, contrary to e≥41.
- a=6,e odd: source 13 and successor 7 together with 3
  force P⊇{3,7,13}, with valuation budget 2+3+1=6=a.
  The 5-adic balance forces e=1.
- a=18,e≡4 mod8: source primes 13,37,109, and
  five-seed 313 together force a support set with total
  v₂ budget exactly 18; the 5-adic balance forces e=4.

## What remains

There is still no uniform bound A on a=v₂(n) for all actual
unitary-perfect numbers in H2. A finite certificate for a≤78
does not prohibit a arbitrarily large, nor even a=22 in the two
unresolved parity classes. New larger a cases might also survive.

Do not submit this range certificate to the official Left to Solve
checker as a solution. It has **not** been translated into a
kernel-accepted Lean theorem. It is a validated arithmetic result
and an implementation starting point for a formal finite case
split or global prime-graph structural lemma.

## Extra structural pressure on the only unresolved even exponent a=22

For a=22 we have the exact source factorization:

```text
2^22 + 1 = 5 * 397 * 2113.
```

The source primes 397,2113 and their iterated prime successors
force the set {7,19,151,199,397,2113} into P.

If **e is odd**, 3 is additionally forced, giving

```text
S_odd = {3,7,19,151,199,397,2113}.
sum_(p in S_odd) v2(p+1) = 15.
v5(2^22+1) + sum_(p in S_odd) v5(p+1) = 4.
```

Thus any additional support primes number **at most 7**.
The exact balance requires their successor factors to contribute
a total five-adic valuation e−4 ≥37. Some additional prime p
therefore has **v5(p+1) ≥ ceil((e−4)/7) ≥6**,
so p≥2·5^6−1=31249.

If **e≡4 (mod 8)**, the source 5^4+1=626=2·313
forces 313→157→79 in addition. Consequently

```text
S_e4 = {7,19,79,151,157,199,313,397,2113}.
sum_(p in S_e4) v2(p+1) = 19.
v5(2^22+1) + sum_(p in S_e4) v5(p+1) = 5.
```

At most **3 additional** support primes can exist.
Because e≥41 and e≡4 (mod 8), e≥44. Their combined
five-adic valuation is ≥39. Hence some additional prime
p satisfies

```text
v5(p+1) ≥ ceil((e−5)/3) ≥ 13,
p ≥ 2·5^13−1 = 2441406249.
```

This is a necessary **large-prime** requirement, not a
contradiction, and no example of a unitary-perfect number
with a=22 has been constructed.

The independent exact checker
`diagnostics/erdos1052_a22_fiveadic_pressure.py`
reconstructs the forced sets and valuations from elementary
trial division and validates the numerical bounds. The universal
implication uses only the original identity (E) and the already
established prime-support closure and budget lemmas.
It is **not yet a Lean kernel theorem**.

## Final elimination of the two initially open rows at a=22

**New conditional mathematical result:** In the exact balance (E),
if a is positive even, 2≤a≤78, e≥5 and 8∤e, then **no such
unitary-perfect number exists**. Thus if e≥41 and 8∤e
(as in the original residual H2 branch), every even dyadic
exponent must satisfy a≥80. This is a **lower** bound, not H2's
missing uniform upper bound, and odd a is not addressed here.

The first-stage 115/117 table above is historical: its two
unexcluded rows with a=22 are now ruled out by a new exact
rational product inequality. The e≡2 (mod 4) a=22 case
was already excluded by a repeated 7 successor.

### Exact multiplicative identity

Dividing (E) by positive 2^(a+1)*5^e*∏p gives

```text
∏_{p in P} (1+1/p)
  = [2^(a+1)/(2^a+1)] * [5^e/(5^e+1)].
```

For a=22 and e≥5, the right side is **at least**

```text
L = (2^23/(2^22+1))*(5^5/(5^5+1))
  = 2621440000 / 1311139743
  ≈ 1.9993597280499795.
```

The ratio 5^e/(5^e+1) increases monotonically with e.
Every p in P has p≥3, so each contributes
v₂(p+1)≥1; the exact budget identity is Σv₂(p+1)=22.

### Case 1: e odd

Forced support:
S={3,7,19,151,199,397,2113}, with
Σ_{p∈S}v₂(p+1)=15. Thus at most SEVEN extra distinct
support primes exist. Since e is odd, the pinned
`no_bad_simple_odd` theorem prohibits p≡2 (mod 3)
for every p∈P. The seven smallest permitted extra
primes not already in S or equal to 5 are precisely

```text
13, 31, 37, 43, 61, 67, 73.
```

Since p↦1+1/p strictly decreases with p, the maximal
possible full support product is bounded by

```text
U_odd = ∏(1+1/p) over S and these seven extra primes
      = 834532278272000 / 419711205539847
      ≈ 1.9883488152254498 < L.
```

Contradiction. Note that the bound is deliberately
generous: it ignores additional successor closure, and
some of the seven optimistic primes would themselves
cause further collisions.

### Case 2: e ≡ 4 (mod 8)

The forced support is
S={7,19,79,151,157,199,313,397,2113}, with
Σv₂(p+1)=19. Thus at most THREE extra primes can exist.
There is no odd-e mod-three restriction, so we maximize
generously over the three smallest odd primes outside
S and distinct from 5: precisely 3, 11, 13.

```text
U_e4 = ∏(1+1/p) over S and these three extra primes
     = 73400320000 / 37546579499
     ≈ 1.9549136294014455 < L.
```

Contradiction even under this overly permissive upper
bound.

### Case 3: e ≡ 2 (mod 4)

Already excluded for a=22 by the common successor prime:
2113|2^22+1, 13|5^e+1, 7|2114 and 7|14.
The two distinct forced primes 2113 and 13 would produce
7² in the LHS successor product.

Since 8∤e, the three cases are exhaustive.

### Reproducible independent exact validation

```bash
python3 -I -X utf8 diagnostics/erdos1052_exact_finite_a_2_to_78.py
python3 -I -X utf8 diagnostics/erdos1052_a22_product_bound.py
```

The new second script uses only standard-library `fractions.Fraction`
and full trial-division primality checks for the small forced
support and optimistic extra prime sets. It verifies **exact
rational inequalities**, not a rounded floating-point comparison.

Combined result: **117/117 finite cases excluded** for a even
in [2,78], under e≥5 and 8∤e. A separate Lean kernel
formalization of the complete finite theorem is NOT yet available;
the numerical certificates and the mathematical implications
should not be confused with a checked Lean proof.

H2's unbounded upper-limit problem remains open.

## Global cardinality consequence for the still-unbounded even-a branch

The new even-a exclusion gives **a≥80** if e≥41 and 8∤e.
Using the same support-product identity for *any* such even a,
we obtain a new NECESSARY lower bound on the number of
distinct simple odd prime factors in P:

```text
e odd   => |P| >= 12.
e even  => |P| >= 7.
```

Proof: for a≥80 and e≥41, the required product over P is at least

```text
L80 = [2^81/(2^80+1)] * [5^41/(5^41+1)].
```

This expression is increasing in both a and e.

For odd e, the pinned `no_bad_simple_odd` theorem forces
every p∈P except 3 to be 1 mod 3, and 3 itself is forced.
If |P|≤11, its product is at most the product over the 11
smallest eligible primes {3,7,13,19,31,37,43,61,67,73,79}:

```text
U11_odd = 78433484800/39526435533 ≈ 1.984329822.
```

For even e, no mod-3 condition is needed. If |P|≤6,
the product is at most that over the 6 smallest primes
excluding 2 and 5: {3,7,11,13,17,19}:

```text
U6_even = 92160/46189 ≈ 1.995280262.
```

Both U11_odd and U6_even are **strictly below L80**
by exact rational comparisons. Hence |P|≥12 for odd e,
and |P|≥7 for even e. These bounds remain necessary for
all **even** a≥80 and e≥41, not just within the finite
interval previously checked. A verifier with trial-division
primality and exact Fraction comparisons is provided as
`diagnostics/erdos1052_support_cardinality.py`.

These are LOWER bounds on |P|, not a uniform upper bound on a.
They also do not assert that any number satisfying all
conditions actually exists.
