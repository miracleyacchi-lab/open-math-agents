/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact internal defect identities

This file proves integer algebra and elementary order statements for a
single frontier expansion. It does not formalize a prime forest, prove a
compression estimate, or establish Erdős 1052 H2.

The target-minus-frontier deficit below and the binary-source residual `D`
are different quantities. The strict decrease theorem applies only to the
first one with the explicit nonnegative-successor-deficit hypothesis. No
monotonicity of the binary-source residual `D` is asserted.
-/

namespace Erdos1052InternalDefect

/-- Expanding one frontier factor preserves the exact target deficit.
`R` is the product of all other frontier factors and is retained. -/
theorem frontier_deficit_identity
    {Q R q M C target targetNext delta deltaNext : ℤ}
    (hQ : Q = R * q)
    (hnode : q + 1 = M * C)
    (htarget : target = M * targetNext)
    (hdelta : delta = target - Q)
    (hnext : deltaNext = targetNext - R * C) :
    delta = M * deltaNext + R := by
  have hscaled : R * (q + 1) = R * (M * C) :=
    congrArg (fun z : ℤ => R * z) hnode
  rw [hdelta, hQ, hnext, htarget]
  nlinarith only [hscaled]

/-- Nonnegative successor deficit, positive cofactor, and `M ≥ 2` force
strict decrease of this deficit. -/
theorem frontier_deficit_strict_decrease
    {M R delta deltaNext : ℤ}
    (hidentity : delta = M * deltaNext + R)
    (hM : 2 ≤ M) (hR : 1 ≤ R) (hnext : 0 ≤ deltaNext) :
    deltaNext < delta := by
  have hmul : 0 ≤ (M - 1) * deltaNext :=
    mul_nonneg (by linarith) hnext
  nlinarith

/-- The same nonnegative deficit forces the current deficit to cover every
other frontier factor through their product `R`. -/
theorem frontier_deficit_ge_cofactor
    {M R delta deltaNext : ℤ}
    (hidentity : delta = M * deltaNext + R)
    (hM : 2 ≤ M) (hnext : 0 ≤ deltaNext) :
    R ≤ delta := by
  have hmul : 0 ≤ M * deltaNext := mul_nonneg (by linarith) hnext
  linarith

/-- Exact exhaustion is characterized by equality with the retained
cofactor. Positivity of the multiplier is all that is needed here. -/
theorem frontier_deficit_zero_iff
    {M R delta deltaNext : ℤ}
    (hidentity : delta = M * deltaNext + R)
    (hM : 2 ≤ M) :
    deltaNext = 0 ↔ delta = R := by
  constructor
  · intro hz
    rw [hz, mul_zero, zero_add] at hidentity
    exact hidentity
  · intro heq
    have hzero : M * deltaNext = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hm | hn
    · omega
    · exact hn

/-- The binary-source frontier identity survives a complete expansion.
The exponents are natural and all factor/residual registers are integers.
`C` must include every ordinary child of the expanded frontier factor.
This theorem asserts an identity only, with no monotonicity claim for `D`. -/
theorem binary_frontier_identity
    {A A' h t : ℕ} {R q C D D' : ℤ}
    (hsource : R * q = (2 : ℤ) ^ A + D)
    (hnode : q + 1 = (2 : ℤ) ^ h * (5 : ℤ) ^ t * C)
    (hexponent : A = A' + h)
    (hdefect : D + R = (2 : ℤ) ^ h * D') :
    R * (5 : ℤ) ^ t * C = (2 : ℤ) ^ A' + D' := by
  have htwo : (2 : ℤ) ^ h ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ htwo
  have hscaled : R * (q + 1) =
      R * ((2 : ℤ) ^ h * (5 : ℤ) ^ t * C) :=
    congrArg (fun z : ℤ => R * z) hnode
  rw [hexponent, pow_add] at hsource
  nlinarith only [hsource, hscaled, hdefect]

#print axioms frontier_deficit_identity
#print axioms frontier_deficit_strict_decrease
#print axioms frontier_deficit_ge_cofactor
#print axioms frontier_deficit_zero_iff
#print axioms binary_frontier_identity

end Erdos1052InternalDefect
