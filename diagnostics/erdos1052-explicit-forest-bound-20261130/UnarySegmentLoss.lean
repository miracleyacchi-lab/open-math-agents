/- SPDX-License-Identifier: Apache-2.0 -/
import GrahamPenalties
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact rational loss identities for finite unary segments

The local linear defect is strictly below a reciprocal potential drop.
Finite sums telescope. Products have an exact affine-defect formula,
and their total defect is below 1/q at the bottom of the segment.
No assertion about logarithmic sums, full forests, or ExactBalance is
assumed in these elementary rational lemmas.
-/

open scoped BigOperators

namespace Erdos1052Phase6.UnarySegmentLoss

open Erdos1052Phase4.GrahamPenalties

theorem reciprocal_drop_slack {M q : ℚ} (hM : 2 ≤ M) (hq : 3 ≤ q) :
    (1/(q-1)-1/(M*q-2))-(M-2)/(M*q-2) =
      (M+q-3)/((q-1)*(M*q-2)) := by
  have hq0 : q-1 ≠ 0 := by linarith
  have hd : M*q-2 ≠ 0 := by nlinarith
  calc
    (1/(q-1)-1/(M*q-2))-(M-2)/(M*q-2) =
        1/(q-1)-(M-1)/(M*q-2) := by ring
    _ = ((M*q-2)-(q-1)*(M-1))/((q-1)*(M*q-2)) := by
      simpa only [one_mul] using (div_sub_div (1:ℚ) (M-1) hq0 hd)
    _ = (M+q-3)/((q-1)*(M*q-2)) := by congr 1; ring

theorem unary_defect_lt_reciprocal_drop {M q : ℚ}
    (hM : 2 ≤ M) (hq : 3 ≤ q) :
    1-unaryRho M q < 1/(q-1)-1/(M*q-2) := by
  have hd : 0 < M*q-2 := by nlinarith
  rw [unary_defect_eq hd.ne']
  have hslack := reciprocal_drop_slack hM hq
  have hpos : 0 < (M+q-3)/((q-1)*(M*q-2)) :=
    div_pos (by linarith) (mul_pos (by linarith) hd)
  linarith

/-- Upward indexing: the next vertex is the parent of the current one. -/
theorem unary_segment_sum_le {M q : ℕ → ℚ} :
    ∀ n, (∀ i ≤ n, 3 ≤ q i) → (∀ i < n, 2 ≤ M i) →
      (∀ i < n, q (i+1)+1 = M i*q i) →
      (∑ i ∈ Finset.range n, (1-unaryRho (M i) (q i))) ≤
        1/(q 0-1)-1/(q n-1) := by
  intro n
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro hq hM hstep
    have hprev := ih (fun i hi => hq i (by omega))
      (fun i hi => hM i (by omega)) (fun i hi => hstep i (by omega))
    have hlocal := unary_defect_lt_reciprocal_drop
      (hM n (by omega)) (hq n (by omega))
    have heq : M n*q n-2 = q (n+1)-1 := by linarith [hstep n (by omega)]
    rw [heq] at hlocal
    rw [Finset.sum_range_succ]
    linarith

def affineOffset (M : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => M n*affineOffset M n+M n-2

theorem unary_segment_affine {M q : ℕ → ℚ} :
    ∀ n, (∀ i < n, q (i+1)+1 = M i*q i) →
      q n-1 = (∏ i ∈ Finset.range n, M i)*(q 0-1)+affineOffset M n := by
  intro n
  induction n with
  | zero => intros; simp [affineOffset]
  | succ n ih =>
    intro hstep
    have hprev := ih (fun i hi => hstep i (by omega))
    have hs := hstep n (by omega)
    rw [Finset.prod_range_succ, affineOffset]
    nlinarith [congrArg (fun x => M n*x) hprev]

theorem unary_segment_product {M q : ℕ → ℚ} :
    ∀ n, (∀ i ≤ n, 1 < q i) →
      (∀ i < n, q (i+1)+1 = M i*q i) →
      (∏ i ∈ Finset.range n, unaryRho (M i) (q i)) =
        (∏ i ∈ Finset.range n, M i)*(q 0-1)/(q n-1) := by
  intro n
  induction n with
  | zero =>
    intro hq _
    have hd : q 0-1 ≠ 0 := by linarith [hq 0 (by omega)]
    simp [hd]
  | succ n ih =>
    intro hq hstep
    have hprev := ih (fun i hi => hq i (by omega))
      (fun i hi => hstep i (by omega))
    have hd : q n-1 ≠ 0 := by linarith [hq n (by omega)]
    have hd' : q (n+1)-1 ≠ 0 := by linarith [hq (n+1) le_rfl]
    have heq : M n*q n-2 = q (n+1)-1 := by linarith [hstep n (by omega)]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hprev]
    unfold unaryRho rho
    rw [heq]
    field_simp <;> ring

theorem unary_segment_product_defect {M q : ℕ → ℚ} {n : ℕ}
    (hq : ∀ i ≤ n, 1 < q i)
    (hstep : ∀ i < n, q (i+1)+1 = M i*q i) :
    1-(∏ i ∈ Finset.range n, unaryRho (M i) (q i)) =
      affineOffset M n/(q n-1) := by
  have hd : q n-1 ≠ 0 := by linarith [hq n le_rfl]
  have hform := unary_segment_affine n hstep
  rw [unary_segment_product n hq hstep]
  apply (sub_eq_iff_eq_add).mpr
  field_simp
  nlinarith

theorem affineOffset_le_product_sub_one {M : ℕ → ℚ} :
    ∀ n, (∀ i < n, 2 ≤ M i) →
      affineOffset M n ≤ (∏ i ∈ Finset.range n, M i)-1 := by
  intro n
  induction n with
  | zero => intros; simp [affineOffset]
  | succ n ih =>
    intro hM
    have hprev := ih (fun i hi => hM i (by omega))
    have hm := hM n (by omega)
    have hmul := mul_le_mul_of_nonneg_left hprev (by linarith : 0 ≤ M n)
    rw [affineOffset, Finset.prod_range_succ]
    nlinarith

/-- Total product loss has a bound depending only on the bottom vertex,
with no dependence on the number or size of exceptional multipliers. -/
theorem unary_segment_product_defect_lt {M q : ℕ → ℚ} {n : ℕ}
    (hq : ∀ i ≤ n, 3 ≤ q i) (hM : ∀ i < n, 2 ≤ M i)
    (hstep : ∀ i < n, q (i+1)+1 = M i*q i) :
    1-(∏ i ∈ Finset.range n, unaryRho (M i) (q i)) < 1/q 0 := by
  have hq' : ∀ i ≤ n, 1 < q i := fun i hi => by linarith [hq i hi]
  rw [unary_segment_product_defect hq' hstep]
  have hd : 0 < q n-1 := by linarith [hq n le_rfl]
  have hq0 : 0 < q 0 := by linarith [hq 0 (Nat.zero_le n)]
  apply (div_lt_div_iff₀ hd hq0).mpr
  have hform := unary_segment_affine n hstep
  have hoff := affineOffset_le_product_sub_one n hM
  have hpositive : 0 < (q 0-1)*
      ((∏ i ∈ Finset.range n, M i)-affineOffset M n) :=
    mul_pos (by linarith [hq 0 (Nat.zero_le n)]) (by linarith)
  nlinarith

#print axioms unary_defect_lt_reciprocal_drop
#print axioms unary_segment_sum_le
#print axioms unary_segment_product
#print axioms unary_segment_product_defect
#print axioms unary_segment_product_defect_lt

end Erdos1052Phase6.UnarySegmentLoss
