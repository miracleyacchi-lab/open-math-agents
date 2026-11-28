# 7×9 → 7×11 width-two border certificate (GF(2))

**Status:** explicit exact finite-arithmetic certificate; no Lean-kernel acceptance for this new border obligation yet. Not a proof of Friedland's conjecture in all dimensions.

The branch contains `diagnostics/certify_seven_nine_border_gf2.py`, which independently reconstructs the 280×303 border tangent matrix from literal binary factors and checks each of the 78,400 entries of its product with a literal 303×280 right inverse.

* The 25 base factor triples are exactly the 144-bit 7×9×9 witness submitted in upstream [PR #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794) (fork [PR #8](https://github.com/miracleyacchi-lab/open-math-agents/pull/8)).
* The seven extra triples are `X=[125,70,95,111,88,89,126]`, `Y=[1291,138,169,630,1998,1597,1387]`, `Z=[1474,1246,73,259,427,1677,1361]`, all binary coordinate arrays indexed by the first two *new* coordinates followed by the nine *old* coordinates.
* There are 280 target rows `(i,j,k)` with `i<7, j<11, k<11, j<2 or k<2`.
* There are 203 new-factor tangent columns (7 × (7+11+11)) and 100 base-factor cross columns (25 × 2 × 2).
* The script verifies the exact identity `A B = I_280` over GF(2), with 35,441 ones in B. Hence A has full row rank mod 2 and also full row rank over ℂ (via a nonzero integer minor).

## Why it matters

The existing Lean reduction defines `SixSliceTensor.Border 7 9 2 25 7` in `reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean`. Its border polynomial has **exactly** the derivatives and base cross terms encoded by this 280×303 matrix. A new Lean proof still must connect this finite certificate to that private predicate, while preserving all definitions.

The same reduction has `SixSliceTensor.grow`:
`Spans 7 9 9 25 → Border 7 9 2 25 7 → Cross 7 2 7 → Spans 7 (9+2*t) (9+2*t) (25+7*t)`.

The 7×9 base's five dependent leaf certificates and two reduction steps were independently kernel-accepted in the fork. The auxiliary `Cross(7,2,7)` is separately Lean-checked. Consequently, once this border certificate is kernel-checked and integrated, the growth argument yields the **sharp dimension-count ceiling** for 7×11×11 (32) and 7×13×13 (39). At 7×15×15 the ceiling is 45, while this construction gives 46; no claim of sharpness is made there.

The entire Friedland conjecture still needs the remaining square and rectangular families. Passing the Python audit does not replace formal Lean acceptance.
