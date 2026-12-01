/- SPDX-License-Identifier: Apache-2.0 -/
import PositiveMonomialRigidity
import Mathlib.Topology.Connected.Clopen

/-!
# Positivity and rigidity for triangular intercept descriptions

This file checks the two analytic steps needed when an affine intercept
is a nonnegative polynomial in already marked, smaller vertex labels.
No S-unit theorem or forest-level finiteness result is added as an axiom.
-/

open scoped BigOperators

namespace Erdos1052Phase9.TriangularPositiveCore

open Erdos1052Phase8.PositiveMonomialRigidity

/-- A finite family cannot leave the positive region if every
nonnegative boundary configuration is already strictly positive. -/
theorem positive_everywhere_of_nonnegative_boundary
    {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ}
    (hc : ∀ i, Continuous (f i))
    (h0 : ∀ i, 0 < f i 0)
    (hboundary : ∀ t : ℝ, (∀ i, 0 ≤ f i t) → ∀ i, 0 < f i t) :
    ∀ t : ℝ, ∀ i, 0 < f i t := by
  let U : Set ℝ := {t | ∀ i, 0 < f i t}
  let V : Set ℝ := {t | ∀ i, 0 ≤ f i t}
  have hUV : U = V := by
    ext t
    exact ⟨fun h i => (h i).le, hboundary t⟩
  have hUopen : IsOpen U := by
    have heq : U = ⋂ i, {t | 0 < f i t} := by
      ext t
      simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (hc i))
  have hVclosed : IsClosed V := by
    have heq : V = ⋂ i, {t | 0 ≤ f i t} := by
      ext t
      simp [V]
    rw [heq]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (hc i))
  have hUclosed : IsClosed U := hUV ▸ hVclosed
  have hUall : U = Set.univ := (show IsClopen U from ⟨hUclosed, hUopen⟩).eq_univ
    (show U.Nonempty from ⟨0, h0⟩)
  intro t
  have ht : t ∈ U := by rw [hUall]; trivial
  exact ht

/-- In a positive monomial minus a finite sum of positive monomials,
every subtracted monomial must have the same slope as the leading one. -/
theorem positive_monomial_minus_sum_slopes
    {ι : Type*} (S : Finset ι) {A u : ℝ} (B v : ι → ℝ)
    (hA : 0 < A) (hB : ∀ i ∈ S, 0 < B i)
    (hpos : ∀ t : ℝ,
      0 < A * Real.exp (u*t) - ∑ i ∈ S, B i * Real.exp (v i*t)) :
    ∀ i ∈ S, v i = u := by
  intro i hi
  apply Eq.symm
  apply positive_difference_slopes_equal hA (hB i hi)
  intro t
  have hle : B i * Real.exp (v i*t) ≤
      ∑ j ∈ S, B j * Real.exp (v j*t) := by
    apply Finset.single_le_sum (fun j hj => ?_) hi
    exact (mul_pos (hB j hj) (Real.exp_pos _)).le
  have hp := hpos t
  linarith

/-- Consequently the difference is itself one positive monomial.
The empty-sum case is included. -/
theorem positive_monomial_minus_sum_is_monomial
    {ι : Type*} (S : Finset ι) {A u : ℝ} (B v : ι → ℝ)
    (hA : 0 < A) (hB : ∀ i ∈ S, 0 < B i)
    (hpos : ∀ t : ℝ,
      0 < A * Real.exp (u*t) - ∑ i ∈ S, B i * Real.exp (v i*t)) :
    (∀ i ∈ S, v i = u) ∧ 0 < A-∑ i ∈ S, B i ∧
      ∀ t : ℝ,
        A * Real.exp (u*t) - ∑ i ∈ S, B i * Real.exp (v i*t) =
        (A-∑ i ∈ S, B i) * Real.exp (u*t) := by
  have hslope := positive_monomial_minus_sum_slopes S B v hA hB hpos
  refine ⟨hslope, ?_, ?_⟩
  · simpa using hpos 0
  · intro t
    have hsum : (∑ i ∈ S, B i * Real.exp (v i*t)) =
        (∑ i ∈ S, B i) * Real.exp (u*t) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i hi => by rw [hslope i hi])
    rw [hsum]
    ring

end Erdos1052Phase9.TriangularPositiveCore

#print axioms Erdos1052Phase9.TriangularPositiveCore.positive_everywhere_of_nonnegative_boundary
#print axioms Erdos1052Phase9.TriangularPositiveCore.positive_monomial_minus_sum_slopes
#print axioms Erdos1052Phase9.TriangularPositiveCore.positive_monomial_minus_sum_is_monomial
