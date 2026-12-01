/- SPDX-License-Identifier: Apache-2.0 -/
import ActualSmoothTail
import Mathlib.Tactic.FieldSimp

/-!
# Rational finite-prefix certificates without a leaf-count premise

The uniform dyadic tail is combined with the actual source identities
and the previously proved rational gap. These are necessary conditions
for ExactData, not a proof that every forest violates a certificate.
-/

open scoped BigOperators
open Erdos1052Phase7.ExactAbundance

namespace Erdos1052Phase8.UniformTailExclusion

def dyadicError (m : ℕ) : ℚ := (4*((m+1:ℕ):ℚ)^2+8)/(2:ℚ)^m

end Erdos1052Phase8.UniformTailExclusion

namespace Erdos1052Phase3.ExactData

open Erdos1052Phase8.UniformTailExclusion

variable {a e : ℕ} {P : Finset ℕ}

theorem uniform_prefix_gap_binary (E : ExactData a e P) (m : ℕ) :
    1/(4*(denominator (P.filter (fun p => p ≤ 2^m)):ℚ)^2) ≤
      dyadicError m + 2/(2:ℚ)^a := by
  have hs := Finset.filter_subset (fun p => p ≤ 2^m) P
  have hgap := E.subset_uniform_five_gap hs
  have htail := E.abundance_tail_le_uniform_dyadic m
  have hupper := E.five_target_gap_le_tail_plus_source htail
  exact hgap.trans hupper

theorem uniform_prefix_gap_five (E : ExactData a e P) (m : ℕ) :
    1/(4*(denominator (P.filter (fun p => p ≤ 2^m)):ℚ)^2) ≤
      dyadicError m + 2/(2:ℚ)^e := by
  have hs := Finset.filter_subset (fun p => p ≤ 2^m) P
  have hgap := E.subset_uniform_two_gap hs
  have htail := E.abundance_tail_le_uniform_dyadic m
  have hupper := E.two_target_gap_le_tail_plus_source htail
  exact hgap.trans hupper

/-- A large source exponent forces an explicit amount of multiplicative
mass into its actual finite prime prefix, regardless of L and K. -/
theorem uniform_prefix_mass (E : ExactData a e P) {m : ℕ}
    (hm : m ≤ max a e) :
    (2:ℚ)^m ≤ (16*((m+1:ℕ):ℚ)^2+40) *
      (denominator (P.filter (fun p => p ≤ 2^m)):ℚ)^2 := by
  let d : ℚ := denominator (P.filter (fun p => p ≤ 2^m))
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast E.denominator_pos (Finset.filter_subset (fun p => p ≤ 2^m) P)
  have hd2 : 0 < 4*d^2 := by positivity
  have ht : 0 < (2:ℚ)^m := by positivity
  have hgap : 1/(4*d^2) ≤ dyadicError m + 2/(2:ℚ)^m := by
    by_cases hma : m ≤ a
    · have hp : (2:ℚ)^m ≤ (2:ℚ)^a := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hma
      have hrec : (2:ℚ)/(2:ℚ)^a ≤ 2/(2:ℚ)^m :=
        div_le_div_of_nonneg_left (by norm_num) ht hp
      exact (E.uniform_prefix_gap_binary m).trans (add_le_add le_rfl hrec)
    · have hme : m ≤ e := by omega
      have hp : (2:ℚ)^m ≤ (2:ℚ)^e := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hme
      have hrec : (2:ℚ)/(2:ℚ)^e ≤ 2/(2:ℚ)^m :=
        div_le_div_of_nonneg_left (by norm_num) ht hp
      exact (E.uniform_prefix_gap_five m).trans (add_le_add le_rfl hrec)
  have heq : dyadicError m + 2/(2:ℚ)^m =
      (4*((m+1:ℕ):ℚ)^2+10)/(2:ℚ)^m := by
    unfold dyadicError
    ring
  rw [heq] at hgap
  have hh := (div_le_div_iff₀ hd2 ht).mp hgap
  dsimp [d] at hh
  nlinarith

#print axioms uniform_prefix_gap_binary
#print axioms uniform_prefix_gap_five
#print axioms uniform_prefix_mass

end Erdos1052Phase3.ExactData
