# Integrated audit: phase 8 branching-intercept continuation

Date: 2026-11-30 JST. Parent commit:
`1cce877913a7feb6de4df15d19a2cc4767dd21ae`.

## Kernel verification

`verify.py` freshly compiled all 59 local Lean sources into a new output
directory, including every dependency of every new module. It reused
only pinned Mathlib libraries. All 59 exits were zero. The 50 inherited
Lean sources matched the parent verification hashes byte for byte, and
all 59 source hashes remained unchanged during the build.

The build produced 248 axiom reports for 246 distinct declarations,
including the parent's 200 declarations and 46 new ones. Allowed axioms
were only `propext`, `Classical.choice`, `Quot.sound`, or a subset. New
files produced no warnings. Comment-stripped sources were checked for
`sorry`, `admit`, and new `axiom` declarations. No such proof holes or
new axioms were present.

The original explicit exponent theorem and original-n wrapper were
required audit entries and remain fully accepted. The new conditional
branching S-unit theorem is a paper theorem, not a new Lean assumption.

## New source inventory

| Source | Checked content | Audited declarations |
|---|---|---:|
| PositiveMonomialRigidity.lean | Full-real-line sign propagation, monomial rigidity, block preservation | 9 |
| InterceptPrimeCap.lean | Natural-number intercept and divisor heights | 4 |
| InterceptSourceArithmetic.lean | Complete quotient arithmetic, exact valuations, actual control support | 8 |
| SmoothLeafTail.lean | Actual finite forest tail split by small/large leaves | 5 |
| SmoothGridTail.lean | Finite geometric-grid estimates | 3 |
| ActualSmoothTail.lean | Actual smooth leaves and full uniform dyadic tails | 6 |
| GrahamPenaltyTail.lean | Actual multiplier defect equality and high-child loss upper bound | 4 |
| SmoothTailModulus.lean | Explicit finite tail modulus | 4 |
| UniformTailExclusion.lean | Both source gap certificates and actual prefix mass | 3 |

The table totals 46 new audited declarations. It does not count distinct
mathematical discoveries, nor does it add earlier cumulative counts.

## Independent mathematical review

- `BOUNDED_SUPPORT_INDEPENDENT_AUDIT.md` and
  `bounded_support_audit.json`: independent Task 3 review of the full
  fixed-support branching proof, the uniform-K/uniform-J equivalence,
  divergence quantifiers, and the nine analytic/four height helpers.
- `POSITIVE_INTERPOLATION_AUDIT.md`: root's independent check of the
  proof, including minimal zero-sum blocks, all-real interpolation,
  top-down positivity, bottom-up rigidity, and finite actual supports.
- `UNIFORM_TAIL_SEMANTIC_AUDIT.md` and
  `uniform_tail_semantic_audit.json`: independent Task 1 review of all
  six tail/certificate/penalty modules, including edge cases at zero.
- The complete quotient arithmetic was additionally checked by root
  directly against the natural-number identities and exact hypotheses.

## Scope boundaries checked

- `K` means internal vertices with smooth multiplier unequal to 2.
  Leaves are not counted, and a branch of multiplier 2 is excluded.
- A fixed leaf bound does not by itself supply a fixed intercept support.
  The main new theorem keeps that additional arithmetic hypothesis.
- Prime labels are polynomial expressions, not S-unit coordinates.
  The fixed group depends on the fixed finite support `S`.
- All-real interpolation points need not be integral or prime. Their
  positivity is proved from the source identities and continuity.
- ESS gives finitely many ratio patterns; it does not directly give a
  numerical height bound. No such bound is claimed.
- The uniform reciprocal/product tails have only `ExactData` as their
  structural premise. Their finite grid proof has no omitted tail.
- The generic algebraic Graham-defect upper bound permits leaves, whose
  defect expression is negative. Nonnegative penalty interpretations
  explicitly use internal vertices or branches.
- A finite-prefix certificate uses the entire actual prefix, not an
  arbitrary selected subset. Prefix denominators may grow with cutoff.
- The `(18,4)` control example is an actual exact-balance support, but it
  is outside H2's `e>=41` range and is not the five-source quotient case.

Original H2, unconditional bounded-leaf/bounded-exception implication,
and exclusion of leaf divergence remain unresolved. No official proof
submission or lease-related action was performed.
