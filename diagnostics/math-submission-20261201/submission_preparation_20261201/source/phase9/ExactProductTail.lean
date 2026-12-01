/- SPDX-License-Identifier: Apache-2.0 -/
import ExactAbundanceGap
import BranchDefectAggregation

/-!
# Finite product tail for actual abundance ratios

The finite reciprocal sum is the sole tail input. No logarithm,
infinite series, convergence, or bound on a moving source is used.
-/

open scoped BigOperators
open Erdos1052Phase7.ExactAbundance

namespace Erdos1052Phase3.ExactData

variable {a e : ℕ} {P : Finset ℕ}

theorem subset_ratio_eq_full_mul_inverse_tail (E : ExactData a e P)
    {S : Finset ℕ} (hS : S ⊆ P) :
    ratio S = ratio P * ∏ p ∈ P \ S, (p:ℚ)/((p:ℚ)+1) := by
  have hsplit : ratio P = ratio S *
      ∏ p ∈ P \ S, ((p:ℚ)+1)/(p:ℚ) := by
    rw [ratio_eq_prod, ratio_eq_prod]
    simpa [mul_comm] using (Finset.prod_sdiff
      (f := fun p : ℕ => ((p:ℚ)+1)/(p:ℚ)) hS).symm
  have hcancel : (∏ p ∈ P \ S, ((p:ℚ)+1)/(p:ℚ)) *
      (∏ p ∈ P \ S, (p:ℚ)/((p:ℚ)+1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hpos : 0 < (p:ℚ) := by
      exact_mod_cast (E.ordinary p (Finset.mem_sdiff.mp hp).1).1.pos
    field_simp
  rw [hsplit, mul_assoc, hcancel, mul_one]

theorem ratio_difference_le_twice_reciprocal_tail (E : ExactData a e P)
    {S : Finset ℕ} (hS : S ⊆ P) :
    ratio P-ratio S ≤ 2*∑ p ∈ P \ S, (1:ℚ)/(p:ℚ) := by
  let f : ℕ → ℚ := fun p => (p:ℚ)/((p:ℚ)+1)
  have hf0 : ∀ p ∈ P \ S, 0 ≤ f p := by
    intro p _
    dsimp [f]
    positivity
  have hf1 : ∀ p ∈ P \ S, f p ≤ 1 := by
    intro p _
    dsimp [f]
    apply (div_le_one (by positivity : 0 < (p:ℚ)+1)).mpr
    linarith
  have hunion := Erdos1052Phase7.BranchDefectAggregation.one_sub_prod_le_sum_one_sub
    (P \ S) f hf0 hf1
  have hsum : (∑ p ∈ P \ S, (1-f p)) ≤ ∑ p ∈ P \ S, (1:ℚ)/(p:ℚ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hpos : 0 < (p:ℚ) := by
      exact_mod_cast (E.ordinary p (Finset.mem_sdiff.mp hp).1).1.pos
    have hid : 1-f p = 1/((p:ℚ)+1) := by
      dsimp [f]
      field_simp
      ring
    rw [hid]
    exact (div_le_div_iff₀ (by positivity : 0 < (p:ℚ)+1) hpos).mpr (by linarith)
  have hnon : 0 ≤ ∑ p ∈ P \ S, (1:ℚ)/(p:ℚ) := by positivity
  have hr := (E.ratio_pos (S := P) (fun _ h => h)).le
  have hmul := mul_le_mul_of_nonneg_left (hunion.trans hsum) hr
  have hfinal := mul_le_mul_of_nonneg_right E.ratio_lt_two.le hnon
  have hid : ratio P-ratio S = ratio P*(1-∏ p ∈ P \ S, f p) := by
    rw [E.subset_ratio_eq_full_mul_inverse_tail hS]
    dsimp [f]
    ring
  rw [hid]
  exact hmul.trans hfinal

/-- Reusable cutoff form. The reciprocal-tail estimate remains explicit
and is discharged by the actual forest theorem in the final assembly. -/
theorem ratio_difference_le_cutoff (E : ExactData a e P)
    {S : Finset ℕ} {L T : ℕ} (hS : S ⊆ P)
    (htail : (∑ p ∈ P \ S, (1:ℚ)/(p:ℚ)) ≤ 2*(L:ℚ)/(T:ℚ)) :
    ratio P-ratio S ≤ 4*(L:ℚ)/(T:ℚ) := by
  have h := E.ratio_difference_le_twice_reciprocal_tail hS
  have hm := mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℚ) ≤ 2)
  calc
    ratio P-ratio S ≤ 2*(2*(L:ℚ)/(T:ℚ)) := h.trans hm
    _ = 4*(L:ℚ)/(T:ℚ) := by ring

theorem five_target_gap_le_tail_plus_source (E : ExactData a e P)
    {S : Finset ℕ} {t : ℚ} (ht : ratio P-ratio S ≤ t) :
    sourceTarget 5 e-ratio S ≤ t+2/(2:ℚ)^a := by
  have hp : 0 < (2:ℚ)^a := by positivity
  have hr := (div_le_div_iff_of_pos_right hp).mpr E.ratio_lt_two.le
  have hid : sourceTarget 5 e-ratio S =
      (ratio P-ratio S)+ratio P/(2:ℚ)^a := by
    rw [← E.binary_normalized_source_identity]
    ring
  rw [hid]
  exact add_le_add ht hr

theorem two_target_gap_le_tail_plus_source (E : ExactData a e P)
    {S : Finset ℕ} {t : ℚ} (ht : ratio P-ratio S ≤ t) :
    sourceTarget 2 a-ratio S ≤ t+2/(2:ℚ)^e := by
  have hp : 0 < (5:ℚ)^e := by positivity
  have hq : 0 < (2:ℚ)^e := by positivity
  have hr := (div_le_div_iff_of_pos_right hp).mpr E.ratio_lt_two.le
  have hpow : (2:ℚ)^e ≤ (5:ℚ)^e := by
    exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 5) e
  have hdiv : (2:ℚ)/(5:ℚ)^e ≤ 2/(2:ℚ)^e :=
    (div_le_div_iff₀ hp hq).mpr (by linarith)
  have hid : sourceTarget 2 a-ratio S =
      (ratio P-ratio S)+ratio P/(5:ℚ)^e := by
    rw [← E.five_normalized_source_identity]
    ring
  rw [hid]
  exact add_le_add ht (hr.trans hdiv)

#print axioms subset_ratio_eq_full_mul_inverse_tail
#print axioms ratio_difference_le_twice_reciprocal_tail
#print axioms ratio_difference_le_cutoff
#print axioms five_target_gap_le_tail_plus_source
#print axioms two_target_gap_le_tail_plus_source

end Erdos1052Phase3.ExactData
