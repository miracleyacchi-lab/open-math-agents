/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact local Graham penalties

All parameters are rational, so the formulas can be used directly in exact
certificates. For an internal node, Q is the product of all ordinary children,
R the product of child-minus-one, and M = 2^h * 5^t. The node is p=M*Q-1.
The graph-specific product identities are not hypotheses of a global bound
here: these are transparent algebraic lemmas for the displayed local data.
Leaves are explicitly distinguished because their extended rho exceeds one.
-/

namespace Erdos1052Phase4.GrahamPenalties

def rho (M Q R : ℚ) : ℚ := M*R/(M*Q-2)
def unaryRho (M q : ℚ) : ℚ := rho M q (q-1)

theorem defect_eq {M Q R : ℚ} (hd : M*Q-2 ≠ 0) :
    1-rho M Q R = (M*(Q-R)-2)/(M*Q-2) := by
  unfold rho
  field_simp
  ring

theorem defect_ge_multiplier {M Q R : ℚ}
    (hM : 0 ≤ M) (hd : 0 < M*Q-2) (hgap : R+1 ≤ Q) :
    (M-2)/(M*Q-2) ≤ 1-rho M Q R := by
  rw [defect_eq hd.ne']
  apply (div_le_div_iff_of_pos_right hd).mpr
  nlinarith [mul_nonneg hM (show 0 ≤ Q-R-1 by linarith)]

theorem unary_defect_eq {M q : ℚ} (hd : M*q-2 ≠ 0) :
    1-unaryRho M q = (M-2)/(M*q-2) := by
  unfold unaryRho
  rw [defect_eq hd]
  congr 1
  ring

theorem unary_defect_mono {M m q : ℚ}
    (hm : 2 ≤ m) (hM : m ≤ M) (hq : 1 < q) :
    (m-2)/(m*q-2) ≤ 1-unaryRho M q := by
  have hmpos : 0 < m*q-2 := by nlinarith
  have hMpos : 0 < M*q-2 := by nlinarith
  rw [unary_defect_eq hMpos.ne']
  apply (div_le_div_iff₀ hmpos hMpos).mpr
  nlinarith [mul_nonneg (show 0 ≤ M-m by linarith) (show 0 ≤ q-1 by linarith)]

/-- An internal unary reset h>=2 has M>=4. -/
theorem unary_reset_penalty {M q : ℚ} (hM : 4 ≤ M) (hq : 1 < q) :
    1/(2*q-1) ≤ 1-unaryRho M q := by
  have h := unary_defect_mono (m:=4) (by norm_num) hM hq
  have hq0 : 2*q-1 ≠ 0 := by linarith
  have hq1 : 4*q-2 ≠ 0 := by linarith
  have heq : (4-2)/(4*q-2) = (1:ℚ)/(2*q-1) := by
    apply (div_eq_div_iff hq1 hq0).mpr
    ring
  rw [heq] at h
  exact h

/-- An internal unary vertex with t>=1 has M>=10. -/
theorem unary_five_penalty {M q : ℚ} (hM : 10 ≤ M) (hq : 1 < q) :
    4/(5*q-1) ≤ 1-unaryRho M q := by
  have h := unary_defect_mono (m:=10) (by norm_num) hM hq
  have hq0 : 5*q-1 ≠ 0 := by linarith
  have hq1 : 10*q-2 ≠ 0 := by linarith
  have heq : (10-2)/(10*q-2) = (4:ℚ)/(5*q-1) := by
    apply (div_eq_div_iff hq1 hq0).mpr
    ring
  rw [heq] at h
  exact h

/-- Keep two children q,r; absorb M and all other child factors into K.
The remaining product of child-minus-one can only decrease rho. -/
theorem branch_penalty_lower {K q r : ℚ}
    (hK : 2 ≤ K) (hq : 1 < q) (hr : 1 < r) :
    (q+r-2)/(q*r-1) ≤ 1-rho K (q*r) ((q-1)*(r-1)) := by
  have hqr : 1 < q*r := by nlinarith
  have hd : 0 < K*(q*r)-2 := by nlinarith
  rw [defect_eq hd.ne']
  apply (div_le_div_iff₀ (by linarith : 0 < q*r-1) hd).mpr
  have hnonneg : 0 ≤ (K-2)*(q-1)*(r-1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith

theorem pair_lower_gt_reciprocal {q r : ℚ}
    (hq : 1 < q) (hr : 1 < r) :
    1/q < (q+r-2)/(q*r-1) := by
  have hqr : 0 < q*r-1 := by nlinarith
  apply (div_lt_div_iff₀ (by linarith : 0 < q) hqr).mpr
  nlinarith [sq_pos_of_pos (show 0 < q-1 by linarith)]

theorem branch_penalty_gt_reciprocal {K q r : ℚ}
    (hK : 2 ≤ K) (hq : 1 < q) (hr : 1 < r) :
    1/q < 1-rho K (q*r) ((q-1)*(r-1)) :=
  (pair_lower_gt_reciprocal hq hr).trans_le (branch_penalty_lower hK hq hr)

theorem defect_antitone_child_minus_product {M Q R R' : ℚ}
    (hM : 0 ≤ M) (hd : 0 < M*Q-2) (hR : R ≤ R') :
    1-rho M Q R' ≤ 1-rho M Q R := by
  unfold rho
  have h := (div_le_div_iff_of_pos_right hd).mpr
    (mul_le_mul_of_nonneg_left hR hM)
  linarith

/-- A retained child gives a multiplier penalty even if other children
are present. C is their product; their minus-one product is at most C. -/
theorem internal_multiplier_penalty {M C Q R q m : ℚ}
    (hm : 2 ≤ m) (hM : m ≤ M) (hC : 1 ≤ C) (hq : 1 < q)
    (hQ : Q=q*C) (hR : R ≤ (q-1)*C) :
    (m-2)/(m*q-2) ≤ 1-rho M Q R := by
  have hK : m ≤ M*C := by nlinarith
  have hd : 0 < M*Q-2 := by rw [hQ]; nlinarith
  have heq : rho M Q ((q-1)*C) = unaryRho (M*C) q := by
    rw [hQ]
    unfold unaryRho rho
    congr 1 <;> ring
  calc
    (m-2)/(m*q-2) ≤ 1-unaryRho (M*C) q :=
      unary_defect_mono hm hK hq
    _ = 1-rho M Q ((q-1)*C) := by rw [heq]
    _ ≤ 1-rho M Q R :=
      defect_antitone_child_minus_product (by linarith) hd hR

theorem internal_reset_penalty {M C Q R q : ℚ}
    (hM : 4 ≤ M) (hC : 1 ≤ C) (hq : 1 < q)
    (hQ : Q=q*C) (hR : R ≤ (q-1)*C) :
    1/(2*q-1) ≤ 1-rho M Q R := by
  have h := internal_multiplier_penalty (by norm_num : (2:ℚ) ≤ 4)
    hM hC hq hQ hR
  have heq : ((4:ℚ)-2)/(4*q-2) = 1/(2*q-1) := by
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  rwa [heq] at h

theorem internal_five_penalty {M C Q R q : ℚ}
    (hM : 10 ≤ M) (hC : 1 ≤ C) (hq : 1 < q)
    (hQ : Q=q*C) (hR : R ≤ (q-1)*C) :
    4/(5*q-1) ≤ 1-rho M Q R := by
  have h := internal_multiplier_penalty (by norm_num : (2:ℚ) ≤ 10)
    hM hC hq hQ hR
  have heq : ((10:ℚ)-2)/(10*q-2) = 4/(5*q-1) := by
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  rwa [heq] at h

/-- General branching reduction, including any additional child factors.
Q=q*r*C, R<= (q-1)*(r-1)*C and C>=1 express the full local factorization. -/
theorem general_branch_penalty {M C Q R q r : ℚ}
    (hM : 2 ≤ M) (hC : 1 ≤ C) (hq : 1 < q) (hr : 1 < r)
    (hQ : Q=q*r*C) (hR : R ≤ (q-1)*(r-1)*C) :
    (q+r-2)/(q*r-1) ≤ 1-rho M Q R := by
  have hK : 2 ≤ M*C := by nlinarith
  have hqr : 1 < q*r := by nlinarith
  have hd : 0 < M*Q-2 := by rw [hQ]; nlinarith
  have heq : rho M Q ((q-1)*(r-1)*C) =
      rho (M*C) (q*r) ((q-1)*(r-1)) := by
    rw [hQ]
    unfold rho
    congr 1 <;> ring
  calc
    (q+r-2)/(q*r-1) ≤ 1-rho (M*C) (q*r) ((q-1)*(r-1)) :=
      branch_penalty_lower hK hq hr
    _ = 1-rho M Q ((q-1)*(r-1)*C) := by rw [heq]
    _ ≤ 1-rho M Q R :=
      defect_antitone_child_minus_product (by linarith) hd hR

/-- Extending rho to a leaf yields a gain, not a positive penalty. -/
theorem leaf_defect_negative {M : ℚ} (hM : 2 < M) :
    1-rho M 1 1 = -2/(M-2) ∧ 1-rho M 1 1 < 0 := by
  have hd : M-2 ≠ 0 := by linarith
  have heq : 1-rho M 1 1 = -2/(M-2) := by
    unfold rho
    simp only [mul_one]
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

#print axioms defect_ge_multiplier
#print axioms unary_reset_penalty
#print axioms unary_five_penalty
#print axioms internal_reset_penalty
#print axioms internal_five_penalty
#print axioms general_branch_penalty
#print axioms branch_penalty_gt_reciprocal
#print axioms leaf_defect_negative

end Erdos1052Phase4.GrahamPenalties
