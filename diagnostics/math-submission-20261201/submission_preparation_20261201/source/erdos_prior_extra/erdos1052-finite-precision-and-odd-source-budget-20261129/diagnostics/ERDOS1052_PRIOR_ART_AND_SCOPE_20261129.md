# Erdős 1052 — scope and published prior art (2026-11-29)

This note prevents computational progress and useful re-formulations
from being confused with a new proof of the original conjecture.

## Original open problem

[Erdős Problem #1052](https://www.erdosproblems.com/1052)
asks whether there are only finitely many unitary-perfect
positive integers. A unitary-perfect integer satisfies
`σ*(n)=2n`, where `σ*(n)` is the product over its prime-power
components `(1+p^e)`.

[OEIS A002827](https://oeis.org/A002827) lists the same five
known examples:
6, 60, 90, 87360, 146361946186458562560000.
The latter three examples reproduced by the exact support-closure
program are **already known**, not newly discovered solutions.

## Prior lower bounds on components

C. R. Wall, *New Unitary Perfect Numbers Have at Least Nine
Odd Components*, Fibonacci Quarterly 26(4) (1988), proves that
a unitary-perfect number beyond the five known examples has
at least **nine odd prime-power components**:
https://www.fq.math.ca/Scanned/26-4/wall.pdf

In our special shape `n=2^a5^e∏_{p∈P}p`, with e≥2,
the odd components comprise `5^e` and exactly the
`|P|` simple odd prime factors. Thus **any genuinely new
example** must have `|P|≥8`.

Consequently the previously derived `|P|≥7` for the
restricted even-e and even-a≥80 branch is **weaker than
Wall's general published bound**. It is still an exact
consequence of our ratio inequality, but must not be
advertised as an improvement on prior knowledge.

The `|P|≥12` bound for odd e in the further restricted
H2 branch is stronger than Wall's bound but should not be
advertised as novel until a more complete literature
comparison is performed.

The OEIS A002827 entry additionally records a theorem
attributed to M. Frei: any unitary-perfect number not divisible
by 3 must have v₂(n)≥144 and at least 144 distinct odd prime
factors. If applicable, this **also supersedes** the new
restricted even-a lower bound a≥80 in the 3∤n subcase.
The derivation and exact assumptions of Frei's theorem
have not been re-formalized in this research branch.

## Current project contribution and remaining gap

- Owner-kernel accepted: 14 initial auxiliary lemmas, a later
  5-lemma cross-factor file, and a later 9-lemma
  source-successor file; plus separately checked 67/94 families.
- Independently audited exact integer certificates: the 117
  finite cases for even dyadic exponent 2≤a≤78, under
  e≥5 and 8∤e. These are not yet Lean-kernel accepted
  as one theorem.
- Further mathematical structural result: for fixed (a,e),
  the odd-prime support is the closure of the prime roots
  dividing 2^a+1 or 5^e+1 under the rule p→odd prime q|p+1.
  The graph is descending, and all roots and descendants
  are forced. This is an **elementary reformulation** with a
  new local Lean candidate, not a verified claim of
  priority or originality.
- A reproducible bounded exact audit recovers three of the
  five known solutions, thereby testing the algorithm
  against positive controls.

**Critical open target remains** an absolute bound
`v₂(n)≤A` over all actual n in the assigned H2 branch.
Neither the finite exclusions, published component bounds,
nor the fixed-pair decidability result supplies this upper bound.
No official solved-claim PR is appropriate.
