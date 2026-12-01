/- SPDX-License-Identifier: Apache-2.0 -/
import ExactForestCutoff
import UniformAbundanceGap
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Interval.Finset.Nat

/-!
# Exact source identities and uniform gaps for actual finite prefixes

Connect the abstract integer rational-gap lemma to every subset of the
actual ordinary-prime set. Both source exponents are allowed to vary.
-/

open scoped BigOperators

namespace Erdos1052Phase7.ExactAbundance

def numerator (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p+1)
def denominator (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def ratio (S : Finset ℕ) : ℚ := (numerator S : ℚ)/(denominator S : ℚ)
def sourceTarget (b j : ℕ) : ℚ := 2*(b:ℚ)^j/((b:ℚ)^j+1)

theorem ratio_eq_prod (S : Finset ℕ) :
    ratio S = ∏ p ∈ S, ((p:ℚ)+1)/(p:ℚ) := by
  simp only [ratio, numerator, denominator, Nat.cast_prod, Nat.cast_add, Nat.cast_one,
    Finset.prod_div_distrib]

theorem sourceTarget_lt_two (b j : ℕ) : sourceTarget b j < 2 := by
  have hb : 0 ≤ (b:ℚ)^j := pow_nonneg (Nat.cast_nonneg b) j
  unfold sourceTarget
  apply (div_lt_iff₀ (by positivity : 0 < (b:ℚ)^j+1)).mpr
  linarith

end Erdos1052Phase7.ExactAbundance

namespace Erdos1052Phase3.ExactData

open Erdos1052Phase7.ExactAbundance

variable {a e : ℕ} {P : Finset ℕ}

theorem denominator_pos (E : ExactData a e P) {S : Finset ℕ} (hS : S ⊆ P) :
    0 < denominator S := by
  apply Finset.prod_pos
  intro p hp
  exact (E.ordinary p (hS hp)).1.pos

theorem ratio_pos (E : ExactData a e P) {S : Finset ℕ} (hS : S ⊆ P) :
    0 < ratio S := by
  unfold ratio
  apply div_pos
  · exact_mod_cast (Finset.prod_pos (fun p (_hp : p ∈ S) => Nat.succ_pos p))
  · exact_mod_cast E.denominator_pos hS

theorem ratio_subset_le (E : ExactData a e P) {S : Finset ℕ} (hS : S ⊆ P) :
    ratio S ≤ ratio P := by
  rw [ratio_eq_prod, ratio_eq_prod]
  apply Finset.prod_le_prod_of_subset_of_one_le hS
  · intro p hp
    have hpos : 0 < (p:ℚ) := by exact_mod_cast (E.ordinary p (hS hp)).1.pos
    exact (div_pos (by linarith) hpos).le
  · intro p hp _
    have hpos : 0 < (p:ℚ) := by exact_mod_cast (E.ordinary p hp).1.pos
    apply (le_div_iff₀ hpos).mpr
    linarith

/-- Exact balance with the binary source normalized to 1+2^(-a). -/
theorem binary_normalized_source_identity (E : ExactData a e P) :
    (1+1/(2:ℚ)^a)*ratio P = sourceTarget 5 e := by
  have hx : (2:ℚ)^a ≠ 0 := ne_of_gt (pow_pos (by norm_num) a)
  have hy : (5:ℚ)^e+1 ≠ 0 := by positivity
  have hd : (denominator P:ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (E.denominator_pos (fun _ h => h))
  have hc : ((2:ℚ)^a+1)*((5:ℚ)^e+1)*(numerator P:ℚ) =
      (2:ℚ)^(a+1)*(5:ℚ)^e*(denominator P:ℚ) := by
    exact_mod_cast E.balance
  rw [pow_succ] at hc
  unfold ratio sourceTarget
  norm_num only [Nat.cast_ofNat]
  field_simp
  nlinarith [hc]

/-- The symmetric source identity, without assuming a bound on a. -/
theorem five_normalized_source_identity (E : ExactData a e P) :
    (1+1/(5:ℚ)^e)*ratio P = sourceTarget 2 a := by
  have hy : (5:ℚ)^e ≠ 0 := ne_of_gt (pow_pos (by norm_num) e)
  have hx : (2:ℚ)^a+1 ≠ 0 := by positivity
  have hd : (denominator P:ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (E.denominator_pos (fun _ h => h))
  have hc : ((2:ℚ)^a+1)*((5:ℚ)^e+1)*(numerator P:ℚ) =
      (2:ℚ)^(a+1)*(5:ℚ)^e*(denominator P:ℚ) := by
    exact_mod_cast E.balance
  rw [pow_succ] at hc
  unfold ratio sourceTarget
  norm_num only [Nat.cast_ofNat]
  field_simp
  nlinarith [hc]

theorem ratio_lt_five_target (E : ExactData a e P) : ratio P < sourceTarget 5 e := by
  rw [← E.binary_normalized_source_identity]
  have hr := E.ratio_pos (S := P) (fun _ h => h)
  have hx : 0 < 1/(2:ℚ)^a := by positivity
  nlinarith [mul_pos hr hx]

theorem ratio_lt_two_target (E : ExactData a e P) : ratio P < sourceTarget 2 a := by
  rw [← E.five_normalized_source_identity]
  have hr := E.ratio_pos (S := P) (fun _ h => h)
  have hx : 0 < 1/(5:ℚ)^e := by positivity
  nlinarith [mul_pos hr hx]

theorem ratio_lt_two (E : ExactData a e P) : ratio P < 2 :=
  E.ratio_lt_five_target.trans (sourceTarget_lt_two 5 e)

/-- Uniform positive gap for every actual prefix and every e. -/
theorem subset_uniform_five_gap (E : ExactData a e P)
    {S : Finset ℕ} (hS : S ⊆ P) :
    (1:ℚ)/(4*(denominator S:ℚ)^2) ≤ sourceTarget 5 e-ratio S := by
  have h := (E.ratio_subset_le hS).trans_lt E.ratio_lt_five_target
  have hgap : (numerator S:ℚ)/(denominator S:ℚ) <
      2*(5^e:ℕ)/((5^e:ℕ)+1) := by
    simpa only [ratio, sourceTarget, Nat.cast_pow, Nat.cast_ofNat] using h
  have result := Erdos1052Phase6.UniformAbundanceGap.uniform_positive_gap_of_div_lt
    (N := numerator S) (m := 5^e) (E.denominator_pos hS) hgap
  simpa only [ratio, sourceTarget, Nat.cast_pow, Nat.cast_ofNat] using result

/-- Symmetric uniform gap, which avoids a separate bounded-e case. -/
theorem subset_uniform_two_gap (E : ExactData a e P)
    {S : Finset ℕ} (hS : S ⊆ P) :
    (1:ℚ)/(4*(denominator S:ℚ)^2) ≤ sourceTarget 2 a-ratio S := by
  have h := (E.ratio_subset_le hS).trans_lt E.ratio_lt_two_target
  have hgap : (numerator S:ℚ)/(denominator S:ℚ) <
      2*(2^a:ℕ)/((2^a:ℕ)+1) := by
    simpa only [ratio, sourceTarget, Nat.cast_pow, Nat.cast_ofNat] using h
  have result := Erdos1052Phase6.UniformAbundanceGap.uniform_positive_gap_of_div_lt
    (N := numerator S) (m := 2^a) (E.denominator_pos hS) hgap
  simpa only [ratio, sourceTarget, Nat.cast_pow, Nat.cast_ofNat] using result

/-- The unreduced prefix denominator is bounded by C^C. -/
theorem subset_denominator_le (E : ExactData a e P)
    {S : Finset ℕ} {C : ℕ} (hS : S ⊆ P) (hC : 1 ≤ C)
    (hcut : ∀ p ∈ S, p ≤ C) : denominator S ≤ C^C := by
  have hsub : S ⊆ Finset.Icc 1 C := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(E.ordinary p (hS hp)).1.one_lt.le, hcut p hp⟩
  have hcard : S.card ≤ C := by
    have := Finset.card_le_card hsub
    simpa using this
  calc
    denominator S ≤ C^S.card := Finset.prod_le_pow_card S (fun p => p) C hcut
    _ ≤ C^C := Nat.pow_le_pow_right (by omega) hcard

theorem bounded_subset_uniform_five_gap (E : ExactData a e P)
    {S : Finset ℕ} {C : ℕ} (hS : S ⊆ P) (hC : 1 ≤ C)
    (hcut : ∀ p ∈ S, p ≤ C) :
    (1:ℚ)/(4*((C^C:ℕ):ℚ)^2) ≤ sourceTarget 5 e-ratio S := by
  have hd : 0 < (denominator S:ℚ) := by exact_mod_cast E.denominator_pos hS
  have hD : 0 < ((C^C:ℕ):ℚ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < C)
  have hle : (denominator S:ℚ) ≤ ((C^C:ℕ):ℚ) := by
    exact_mod_cast E.subset_denominator_le hS hC hcut
  have hgap := E.subset_uniform_five_gap hS
  apply le_trans _ hgap
  apply (div_le_div_iff₀ (by positivity : 0 < 4*((C^C:ℕ):ℚ)^2)
    (by positivity : 0 < 4*(denominator S:ℚ)^2)).mpr
  nlinarith [sq_nonneg (((C^C:ℕ):ℚ)-(denominator S:ℚ))]

theorem bounded_subset_uniform_two_gap (E : ExactData a e P)
    {S : Finset ℕ} {C : ℕ} (hS : S ⊆ P) (hC : 1 ≤ C)
    (hcut : ∀ p ∈ S, p ≤ C) :
    (1:ℚ)/(4*((C^C:ℕ):ℚ)^2) ≤ sourceTarget 2 a-ratio S := by
  have hd : 0 < (denominator S:ℚ) := by exact_mod_cast E.denominator_pos hS
  have hD : 0 < ((C^C:ℕ):ℚ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < C)
  have hle : (denominator S:ℚ) ≤ ((C^C:ℕ):ℚ) := by
    exact_mod_cast E.subset_denominator_le hS hC hcut
  have hgap := E.subset_uniform_two_gap hS
  apply le_trans _ hgap
  apply (div_le_div_iff₀ (by positivity : 0 < 4*((C^C:ℕ):ℚ)^2)
    (by positivity : 0 < 4*(denominator S:ℚ)^2)).mpr
  nlinarith [sq_nonneg (((C^C:ℕ):ℚ)-(denominator S:ℚ))]

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Phase3.ExactData.binary_normalized_source_identity
#print axioms Erdos1052Phase3.ExactData.five_normalized_source_identity
#print axioms Erdos1052Phase3.ExactData.subset_uniform_five_gap
#print axioms Erdos1052Phase3.ExactData.subset_uniform_two_gap
#print axioms Erdos1052Phase3.ExactData.subset_denominator_le
#print axioms Erdos1052Phase3.ExactData.bounded_subset_uniform_five_gap
#print axioms Erdos1052Phase3.ExactData.bounded_subset_uniform_two_gap
