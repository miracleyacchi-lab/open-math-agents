/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.NormNum

/-!
# Doubling positive weights have no vanishing signed subsum

This is the elementary nondegeneracy ingredient for the fixed-number-of-
exceptions S-unit argument. No S-unit theorem is assumed or formalized.
The weights are natural numbers, and signed sums are formed in the integers.
-/

open scoped BigOperators

namespace Erdos1052Phase5.DoublingSignedSums

/-- Each positive doubling weight strictly dominates the full preceding
prefix, including the equality case w_(i+1) = 2*w_i. -/
theorem sum_range_lt_of_doubling {w : ℕ → ℕ} {n : ℕ}
    (hzero : 0 < w 0) (hstep : ∀ i < n, 2*w i ≤ w (i+1)) :
    (∑ i ∈ Finset.range n, w i) < w n := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    have hprev := ih (fun i hi => hstep i (by omega))
    have hnext := hstep n (by omega)
    rw [Finset.sum_range_succ]
    omega

/-- Any nonempty finite signed subcollection of a doubling sequence has
a nonzero sum. The only adjacent-step hypotheses used are those below
the largest selected index. -/
theorem signed_subsum_ne_zero {w : ℕ → ℕ} {S : Finset ℕ} {ε : ℕ → ℤ}
    (hS : S.Nonempty) (hzero : 0 < w 0)
    (hstep : ∀ i < S.max' hS, 2*w i ≤ w (i+1))
    (hsign : ∀ i ∈ S, ε i = 1 ∨ ε i = -1) :
    (∑ i ∈ S, ε i * (w i : ℤ)) ≠ 0 := by
  classical
  let m := S.max' hS
  have hm : m ∈ S := S.max'_mem hS
  have hsubset : S.erase m ⊆ Finset.range m := by
    intro i hi
    exact Finset.mem_range.mpr (S.lt_max'_of_mem_erase_max' hS hi)
  have hrestlt : (∑ i ∈ S.erase m, w i) < w m :=
    (Finset.sum_le_sum_of_subset hsubset).trans_lt
      (sum_range_lt_of_doubling hzero hstep)
  have habs : |∑ i ∈ S.erase m, ε i * (w i : ℤ)| ≤
      ((∑ i ∈ S.erase m, w i : ℕ) : ℤ) := by
    calc
      |∑ i ∈ S.erase m, ε i * (w i : ℤ)| ≤
          ∑ i ∈ S.erase m, |ε i * (w i : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S.erase m, (w i : ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rcases hsign i (Finset.mem_of_mem_erase hi) with h | h <;> simp [h]
      _ = ((∑ i ∈ S.erase m, w i : ℕ) : ℤ) := by simp
  intro hvanish
  have hsplit : (∑ i ∈ S.erase m, ε i * (w i : ℤ)) + ε m * (w m : ℤ) = 0 := by
    rw [Finset.sum_erase_add _ _ hm]
    exact hvanish
  have hrest : (∑ i ∈ S.erase m, ε i * (w i : ℤ)) = -(ε m * (w m : ℤ)) :=
    eq_neg_of_add_eq_zero_left hsplit
  have habseq : |∑ i ∈ S.erase m, ε i * (w i : ℤ)| = (w m : ℤ) := by
    rw [hrest, abs_neg]
    rcases hsign m hm with h | h <;> simp [h]
  rw [habseq] at habs
  have hrestltZ : ((∑ i ∈ S.erase m, w i : ℕ) : ℤ) < (w m : ℤ) := by
    exact_mod_cast hrestlt
  exact (not_le_of_gt hrestltZ) habs

/-- A convenient finite-sequence version. The bounds concern exactly the
n weights with indices 0,...,n-1; no step outside that range is assumed. -/
theorem signed_subsum_ne_zero_of_subset_range {w : ℕ → ℕ} {n : ℕ}
    {S : Finset ℕ} {ε : ℕ → ℤ} (hS : S.Nonempty)
    (hSn : S ⊆ Finset.range n) (hzero : 0 < w 0)
    (hstep : ∀ i, i+1 < n → 2*w i ≤ w (i+1))
    (hsign : ∀ i ∈ S, ε i = 1 ∨ ε i = -1) :
    (∑ i ∈ S, ε i * (w i : ℤ)) ≠ 0 := by
  apply signed_subsum_ne_zero hS hzero _ hsign
  intro i hi
  have hmax : S.max' hS < n := Finset.mem_range.mp (hSn (S.max'_mem hS))
  exact hstep i (by omega)

#print axioms sum_range_lt_of_doubling
#print axioms signed_subsum_ne_zero
#print axioms signed_subsum_ne_zero_of_subset_range

end Erdos1052Phase5.DoublingSignedSums
