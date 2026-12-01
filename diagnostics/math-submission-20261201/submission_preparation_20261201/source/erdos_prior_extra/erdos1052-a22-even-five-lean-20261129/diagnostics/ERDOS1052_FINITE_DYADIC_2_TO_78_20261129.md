# Erdős 1052 H2: exact finite range certificate for even dyadic exponents 2…78

**2026-11-29 JST. Status:** rigorous mathematical reduction plus an
independently executed finite integer certificate, **not** a Lean kernel
acceptance of this new range statement, **not** the official H2 theorem,
and **not** a claim that a=22 is realized by a unitary-perfect number.

## Exact conditional theorem

Assume the already-published one-repeated-five unitary-perfect
balance for n=2^a*5^e*∏_{p∈P}p, with a>0, e≥41, P a set of
distinct odd primes other than 5:

```text
(2^a + 1)(5^e + 1) ∏(p+1) = 2^(a+1) 5^e ∏p.     (E)
```

Also assume **8∤e**, as in the residual H2 branch. The new finite
certificate establishes:

```text
2 ≤ a ≤ 78 and a even   ⇒   a = 22.
```

This is a NECESSARY condition in the finite interval, not
sufficiency, not a global lower/upper bound for a, and not a
solution of H2. Odd a and a>78 are not treated.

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
