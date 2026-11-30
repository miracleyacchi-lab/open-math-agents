# Integrated phase9 verification and audit record

Date: 2026-11-30 JST. Parent:
`26c29e860ecabbe4c17f503d67c9d5a238317887`.

## Fresh build

The complete local dependency graph was rebuilt from source under Lean
4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

All 66 local Lean files compiled. The 59 parent sources have unchanged
SHA-256 hashes; the 7 new sources contain 47 new audited declarations.
Cumulative totals are 295 raw axiom reports and 293 distinct audited
declarations. All reported axiom sets are subsets of `propext`,
`Classical.choice`, and `Quot.sound`. No new source produced a compiler
warning. There are no admitted proofs or newly declared axioms.

The verifier created a fresh `.verification-build` directory and used
only it and the pinned Mathlib libraries as its local import search
path. No parent or development proof `.olean` file was reused. The sum
of the recorded per-file compile times is 121.949 seconds.

## New modules and exact scopes

| Source | New printed declarations | What the checked statements establish |
|---|---:|---|
| `SourceSupportUniqueness.lean` | 4 | Full support is uniquely determined by both source exponents; each source component depends only on its own exponent |
| `TriangularPositiveCore.lean` | 3 | Global positivity from a finite nonnegative-boundary condition; finite positive-monomial-sum rigidity |
| `ExactPrefixRootProduct.lean` | 6 | Complete child cancellation; actual root-product quotient; coprime smooth numerator and root denominator |
| `ExactPrefixCompletion.lean` | 6 | Actual source roots, boundary partition, and exact complete-source completion equation |
| `PrefixRootCertificates.lean` | 8 | Uniform source gaps and quadratic/linear root-product necessary conditions |
| `PrefixResolution.lean` | 9 | Prefix-containment bound and forced least-new-vertex attachment, without a cutoff-ordering premise |
| `DyadicChainDigits.lean` | 11 | Exact affine path, binary defect bit indices, and exception count as nonconsecutive bit-index gaps |

The two original source forests, definitions of `L` and `K`, original
target `target_H2.txt`, and the already checked explicit exponent cap
are unchanged. The actual-forest theorems do not assume missing root
identities, tail bounds, or source-completion facts as extra inputs.

## Paper theorems and independent reviews

`TRIANGULAR_INTERCEPT_CRITERION.md` proves the finite-class theorem with
its bounded additional positive-polynomial description. Its corollaries
give finiteness from bounded positive S-unit sum length and from bounded
maximum binary intercept weight in the bounded-leaf class. The theorem
is not presented as fully Lean checked: the external ESS theorem and
the assembled skeleton argument remain paper proofs.

The primary independent review is
`TRIANGULAR_CRITERION_INDEPENDENT_AUDIT.md`, with the exact final note
hash in `triangular_criterion_audit.json`:

`a297367cc876f54005bf4b907690612b8b6f77cf06973aefc522347e98ca63c7`.

`QUANTITATIVE_FIXED_SUPPORT_COUNT.md` gives an explicit solution-count
bound under the phase8 common-support assumption. Both
`FIXED_SUPPORT_COUNT_INDEPENDENT_AUDIT.md` and
`PHASE9_INDEPENDENT_SEMANTIC_AUDIT.md` check the term/partition/rank
counts and the distinction between cardinality and exponent height.

The root's `PHASE9_SEMANTIC_AUDIT.md` reviews the full triangular proof,
the strengthened boundary theorem, exact binary identities, the external
digit-change deduction, the mixed-terminal correction, and the scopes
of the numerical examples. Independent prefix review is also recorded
in `PHASE9_INDEPENDENT_SEMANTIC_AUDIT.md` and
`phase9_semantic_audit.json`; those reviews inspect supplied compiler
logs and are not falsely described as additional complete fresh builds.

## Diagnostic checks and external inputs

`verify_dyadic_digits.py` checks off-by-one and carry/borrow conventions
using exact integer arithmetic: 2,047 odd paths, 20,481 single-power
carry/borrow cases, 45 full quotients, and 224 mixed-terminal cases.
These checks are recorded in `dyadic_digit_verification.json`. They
support implementation and convention checking; the general arithmetic
arguments are proved separately, and the finite checks do not replace
the external digit-change theorem or imply that the paths are prime.

The root independently checked the local splitting example by complete
trial division and the exact affine identities. The integer-block
correction is documented by `block_model_correction.json`. Both types
of diagnostic are kept distinct from full-source actual solutions.

ESS Theorem 1.1 and Bugeaud--Cipu--Mignotte Theorem 3.1 were read from
primary sources. Their role and URLs are in `PROVENANCE.json`. Neither
was introduced as an extra Lean axiom. The effective digit-change
constant is not numerically evaluated here.

## Final limits

No proof is claimed of `bounded L => bounded K` without the stated
additional certificate, of a binary-intercept weight bound from leaves
alone, of the exclusion of leaf divergence, or of original absolute H2.
The fixed-(L,K) elementary exponent cap remains fully checked and still
requires those two actual complexity bounds.

The old block-model phrase about one exceptional multiplier has been
corrected to `K_block=1`. Its original text is preserved as
`PRIOR_PHASE8_UNIFORM_SMOOTH_TAIL.md`. No old Lean source was altered.

No official submission, lease, beat, note, or conditional 69-branch
search replay was performed. Repository publication and the shared
ledger are tracked separately from official problem acceptance.
