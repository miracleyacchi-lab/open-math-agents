/- SPDX-License-Identifier: Apache-2.0 -/
import GrahamPenalties
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact Graham split for every child except one

C is the product of all children except the selected child q, and R is
the product of their predecessor values. The identities do not assume a
two-child node: they retain the contribution of every unselected child.
-/

namespace Erdos1052Phase6.MultiChildGraham

open Erdos1052Phase4.GrahamPenalties

theorem rho_split_selected {M C R q : ℚ} (hC : C ≠ 0)
    (hd : M*(q*C)-2 ≠ 0) :
    rho M (q*C) ((q-1)*R) = (R/C)*unaryRho (M*C) q := by
  have hd' : M*C*q-2 ≠ 0 := by
    convert hd using 1
    ring
  unfold unaryRho rho
  field_simp

theorem unaryRho_le_one {A q : ℚ} (hA : 2 ≤ A) (hq : 1 < q) :
    unaryRho A q ≤ 1 := by
  have hd : 0 < A*q-2 := by nlinarith
  unfold unaryRho rho
  apply (div_le_one hd).mpr
  nlinarith

theorem unaryRho_lt_one {A q : ℚ} (hA : 2 < A) (hq : 1 < q) :
    unaryRho A q < 1 := by
  have hd : 0 < A*q-2 := by nlinarith
  unfold unaryRho rho
  apply (div_lt_one hd).mpr
  nlinarith

/-- Sharp M-free algebraic envelope for a fixed full child set. -/
theorem rho_le_at_multiplier_two {M Q R : ℚ}
    (hM : 2 ≤ M) (hQ : 1 < Q) (hR : 0 ≤ R) :
    rho M Q R ≤ R/(Q-1) := by
  have hd : 0 < M*Q-2 := by nlinarith
  unfold rho
  apply (div_le_div_iff₀ hd (by linarith : 0 < Q-1)).mpr
  nlinarith [mul_nonneg hR (show 0 ≤ M-2 by linarith)]

theorem rho_le_unselected_product {M C R q : ℚ}
    (hM : 2 ≤ M) (hC : 1 ≤ C) (hR : 0 ≤ R) (hq : 1 < q) :
    rho M (q*C) ((q-1)*R) ≤ R/C := by
  have hA : 2 ≤ M*C := by nlinarith
  have hd : 0 < M*(q*C)-2 := by nlinarith
  rw [rho_split_selected (by linarith) hd.ne']
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (unaryRho_le_one hA hq)
      (div_nonneg hR (by linarith : 0 ≤ C))

theorem rho_lt_unselected_product {M C R q : ℚ}
    (hM : 2 ≤ M) (hC : 1 < C) (hR : 0 < R) (hq : 1 < q) :
    rho M (q*C) ((q-1)*R) < R/C := by
  have hA : 2 < M*C := by nlinarith
  have hd : 0 < M*(q*C)-2 := by nlinarith
  rw [rho_split_selected (by linarith) hd.ne']
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left (unaryRho_lt_one hA hq)
      (div_pos hR (by linarith : 0 < C))

/-- After charging every unselected child, a branch still has this loss
in its remaining selected-child factor. Ordinary children are at least 3,
so A=M*C>=6 for every branch. -/
theorem branch_residual_penalty {A q : ℚ} (hA : 6 ≤ A) (hq : 1 < q) :
    2/(3*q-1) ≤ 1-unaryRho A q := by
  have h := unary_defect_mono (m:=6) (by norm_num) hA hq
  have hd : 6*q-2 ≠ 0 := by linarith
  have hd' : 3*q-1 ≠ 0 := by linarith
  have heq : (6-2)/(6*q-2) = (2:ℚ)/(3*q-1) := by
    apply (div_eq_div_iff hd hd').mpr
    ring
  rw [heq] at h
  exact h

/-- A direct finite-product form. The selected child can be the largest
one, but that ordering assumption is unnecessary for the identity. -/
theorem rho_split_finset {s : Finset ℕ} {q : ℕ} {M : ℚ}
    (hq : q ∈ s)
    (hC : (∏ r ∈ s.erase q, (r : ℚ)) ≠ 0)
    (hd : M*(∏ r ∈ s, (r : ℚ))-2 ≠ 0) :
    rho M (∏ r ∈ s, (r : ℚ)) (∏ r ∈ s, ((r : ℚ)-1)) =
      (∏ r ∈ s.erase q, (((r : ℚ)-1)/(r : ℚ))) *
      unaryRho (M*(∏ r ∈ s.erase q, (r : ℚ))) (q : ℚ) := by
  have hQ := Finset.mul_prod_erase s (fun r : ℕ => (r : ℚ)) hq
  have hR := Finset.mul_prod_erase s (fun r : ℕ => (r : ℚ)-1) hq
  rw [← hQ] at hd ⊢
  rw [← hR]
  rw [rho_split_selected hC hd, Finset.prod_div_distrib]

#print axioms rho_split_selected
#print axioms unaryRho_le_one
#print axioms unaryRho_lt_one
#print axioms rho_le_at_multiplier_two
#print axioms rho_le_unselected_product
#print axioms rho_lt_unselected_product
#print axioms branch_residual_penalty
#print axioms rho_split_finset

end Erdos1052Phase6.MultiChildGraham
