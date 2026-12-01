/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity along a full multiplicative interpolation line

These elementary analytic statements are the rigidity part of the
fixed-intercept-support forest argument. The external S-unit theorem and
the passage from its zero-sum templates to such a line are not assumed as
axioms here and are not claimed to be formalized by this file.
-/

namespace Erdos1052Phase8.PositiveMonomialRigidity

open scoped BigOperators

/-- Positivity at one point and the absence of a zero preserve the sign
of a continuous real-valued function on the full interpolation line. -/
theorem continuous_positive_of_nonzero {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : 0 < f 0) (hne : ∀ t, f t ≠ 0) :
    ∀ t, 0 < f t := by
  intro t
  by_contra ht
  have ht' : f t ≤ 0 := le_of_not_gt ht
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hf ⟨ht', hf0.le⟩
  exact hne s hs

/-- A nonzero product along the line prevents every individual factor
from vanishing. Initial positivity then fixes every factor's sign. -/
theorem factors_positive_of_nonzero_product {ι : Type*} (S : Finset ι)
    {f : ι → ℝ → ℝ}
    (hc : ∀ i ∈ S, Continuous (f i))
    (h0 : ∀ i ∈ S, 0 < f i 0)
    (hp : ∀ t : ℝ, (∏ i ∈ S, f i t) ≠ 0) :
    ∀ i ∈ S, ∀ t : ℝ, 0 < f i t := by
  intro i hi
  apply continuous_positive_of_nonzero (hc i hi) (h0 i hi)
  intro t hzero
  apply hp t
  exact Finset.prod_eq_zero hi hzero

/-- Two positive real monomials with different slopes meet somewhere on
the full real line. Hence their difference cannot be positive everywhere. -/
theorem positive_difference_slopes_equal {A B u v : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hpos : ∀ t : ℝ, 0 < A * Real.exp (u*t) - B * Real.exp (v*t)) :
    u = v := by
  by_contra hne
  have hd : u-v ≠ 0 := sub_ne_zero.mpr hne
  let t : ℝ := (Real.log B - Real.log A)/(u-v)
  have ht : Real.log A + u*t = Real.log B + v*t := by
    dsimp [t]
    field_simp
    nlinarith
  have heq : A * Real.exp (u*t) = B * Real.exp (v*t) := by
    calc
      _ = Real.exp (Real.log A + u*t) := by
        rw [Real.exp_add, Real.exp_log hA]
      _ = Real.exp (Real.log B + v*t) := congrArg Real.exp ht
      _ = _ := by rw [Real.exp_add, Real.exp_log hB]
  have h := hpos t
  rw [heq, sub_self] at h
  exact lt_irrefl 0 h

/-- A positive monomial minus a positive constant stays positive on the
whole line only when its slope is zero. -/
theorem positive_difference_constant_slope_zero {A B u : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hpos : ∀ t : ℝ, 0 < A * Real.exp (u*t) - B) : u = 0 := by
  apply positive_difference_slopes_equal hA hB
  simpa using hpos

/-- Leaf and branch expressions of the form a monomial minus one are
therefore constant on a positive interpolation line. -/
theorem positive_monomial_sub_one_constant {A u : ℝ}
    (hA : 0 < A)
    (hpos : ∀ t : ℝ, 0 < A * Real.exp (u*t) - 1) :
    u = 0 ∧ ∀ t : ℝ, A * Real.exp (u*t) - 1 = A-1 := by
  have hu := positive_difference_constant_slope_zero hA (by norm_num) hpos
  exact ⟨hu, by simp [hu]⟩

/-- A nonempty compressed unary segment preserves monomial form. -/
theorem positive_unary_difference_is_monomial {A B u v : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hpos : ∀ t : ℝ, 0 < A * Real.exp (u*t) - B * Real.exp (v*t)) :
    u = v ∧ 0 < A-B ∧
      ∀ t : ℝ, A * Real.exp (u*t) - B * Real.exp (v*t) =
        (A-B) * Real.exp (u*t) := by
  have huv := positive_difference_slopes_equal hA hB hpos
  refine ⟨huv, ?_, ?_⟩
  · simpa using hpos 0
  · intro t
    rw [← huv]
    ring

/-- A source equation cannot vary along a positive monomial line: both
its product slope and its source-exponent slope vanish. -/
theorem source_monomial_slopes_zero {A B C u v : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (heq : ∀ t : ℝ, A * Real.exp (u*t) = B * Real.exp (v*t) + C) :
    u = 0 ∧ v = 0 := by
  have huv : u = v := positive_difference_slopes_equal hA hB (by
    intro t
    rw [heq t]
    linarith)
  have hu : u = 0 := positive_difference_constant_slope_zero hA hC (by
    intro t
    rw [heq t]
    have h := mul_pos hB (Real.exp_pos (v*t))
    linarith)
  exact ⟨hu, huv.symm.trans hu⟩

/-- Equality of two normalized monomial ratios at the endpoints of an
exponential interpolation forces equality of their interpolation slopes. -/
theorem equal_endpoint_ratios_slopes_equal {A B u v : ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0)
    (h : (A * Real.exp u)*B = A*(B * Real.exp v)) : u = v := by
  apply Real.exp_injective
  apply mul_left_cancel₀ (mul_ne_zero hA hB)
  calc
    (A*B)*Real.exp u = (A * Real.exp u)*B := by ring
    _ = A*(B * Real.exp v) := h
    _ = (A*B)*Real.exp v := by ring

/-- A vanishing block with one common interpolation slope vanishes
everywhere on the line, including outside the endpoint interval. -/
theorem zero_sum_block_preserved {ι : Type*} (S : Finset ι)
    (c u : ι → ℝ) (z : ℝ)
    (hslope : ∀ i ∈ S, u i = z)
    (hzero : ∑ i ∈ S, c i = 0) :
    ∀ t : ℝ, ∑ i ∈ S, c i * Real.exp (u i*t) = 0 := by
  intro t
  calc
    _ = ∑ i ∈ S, c i * Real.exp (z*t) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hslope i hi]
    _ = (∑ i ∈ S, c i) * Real.exp (z*t) := by rw [Finset.sum_mul]
    _ = 0 := by rw [hzero, zero_mul]

#print axioms positive_difference_slopes_equal
#print axioms continuous_positive_of_nonzero
#print axioms factors_positive_of_nonzero_product
#print axioms positive_difference_constant_slope_zero
#print axioms positive_monomial_sub_one_constant
#print axioms positive_unary_difference_is_monomial
#print axioms source_monomial_slopes_zero
#print axioms equal_endpoint_ratios_slopes_equal
#print axioms zero_sum_block_preserved

end Erdos1052Phase8.PositiveMonomialRigidity
