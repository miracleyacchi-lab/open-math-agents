/- SPDX-License-Identifier: Apache-2.0 -/
import ExactPrefixRootProduct

/-!
# Necessary root-load certificates for every actual finite prefix

The exact reduced root denominator replaces the product of all prefix
primes. These are necessary conditions, not a universal contradiction.
-/

open scoped BigOperators
open Erdos1052Phase7.ExactAbundance
open Erdos1052Phase8.UniformTailExclusion
open Erdos1052Phase9.PrefixRootProduct

namespace Erdos1052Phase3.ExactData

variable {a e : ℕ} {P : Finset ℕ}

theorem prefix_uniform_five_root_gap (E : ExactData a e P) (T : ℕ) :
    (1:ℚ)/(4*(E.prefixRootProduct T:ℚ)^2) ≤
      sourceTarget 5 e-ratio (P.filter (fun p => p ≤ T)) := by
  have hs := Finset.filter_subset (fun p => p ≤ T) P
  have h := (E.ratio_subset_le hs).trans_lt E.ratio_lt_five_target
  rw [E.prefix_ratio_eq_root_quotient T] at h ⊢
  have hg : (smoothNumerator (P.filter (fun p => p ≤ T)):ℚ) /
      (E.prefixRootProduct T:ℚ) < 2*(5^e:ℕ)/((5^e:ℕ)+1) := by
    simpa only [sourceTarget, Nat.cast_pow, Nat.cast_ofNat] using h
  have result := Erdos1052Phase6.UniformAbundanceGap.uniform_positive_gap_of_div_lt
    (N := smoothNumerator (P.filter (fun p => p ≤ T)))
    (m := 5^e) (E.prefixRootProduct_pos T) hg
  simpa only [sourceTarget, Nat.cast_pow, Nat.cast_ofNat] using result

theorem prefix_uniform_two_root_gap (E : ExactData a e P) (T : ℕ) :
    (1:ℚ)/(4*(E.prefixRootProduct T:ℚ)^2) ≤
      sourceTarget 2 a-ratio (P.filter (fun p => p ≤ T)) := by
  have hs := Finset.filter_subset (fun p => p ≤ T) P
  have h := (E.ratio_subset_le hs).trans_lt E.ratio_lt_two_target
  rw [E.prefix_ratio_eq_root_quotient T] at h ⊢
  have hg : (smoothNumerator (P.filter (fun p => p ≤ T)):ℚ) /
      (E.prefixRootProduct T:ℚ) < 2*(2^a:ℕ)/((2^a:ℕ)+1) := by
    simpa only [sourceTarget, Nat.cast_pow, Nat.cast_ofNat] using h
  have result := Erdos1052Phase6.UniformAbundanceGap.uniform_positive_gap_of_div_lt
    (N := smoothNumerator (P.filter (fun p => p ≤ T)))
    (m := 2^a) (E.prefixRootProduct_pos T) hg
  simpa only [sourceTarget, Nat.cast_pow, Nat.cast_ofNat] using result

theorem uniform_prefix_root_gap_binary (E : ExactData a e P) (m : ℕ) :
    1/(4*(E.prefixRootProduct (2^m):ℚ)^2) ≤
      dyadicError m + 2/(2:ℚ)^a :=
  (E.prefix_uniform_five_root_gap (2^m)).trans
    (E.five_target_gap_le_tail_plus_source (E.abundance_tail_le_uniform_dyadic m))

theorem uniform_prefix_root_gap_five (E : ExactData a e P) (m : ℕ) :
    1/(4*(E.prefixRootProduct (2^m):ℚ)^2) ≤
      dyadicError m + 2/(2:ℚ)^e :=
  (E.prefix_uniform_two_root_gap (2^m)).trans
    (E.two_target_gap_le_tail_plus_source (E.abundance_tail_le_uniform_dyadic m))

/-- With either source exponent large, root product must be large.
The bound is independent of the numbers of leaves and exceptions. -/
theorem uniform_prefix_root_mass (E : ExactData a e P) {m : ℕ}
    (hm : m ≤ max a e) :
    (2:ℚ)^m ≤ (16*((m+1:ℕ):ℚ)^2+40) * (E.prefixRootProduct (2^m):ℚ)^2 := by
  let d : ℚ := E.prefixRootProduct (2^m)
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast E.prefixRootProduct_pos (2^m)
  have hd2 : 0 < 4*d^2 := by positivity
  have ht : 0 < (2:ℚ)^m := by positivity
  have hgap : 1/(4*d^2) ≤ dyadicError m + 2/(2:ℚ)^m := by
    by_cases hma : m ≤ a
    · have hp : (2:ℚ)^m ≤ (2:ℚ)^a := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hma
      have hrec : (2:ℚ)/(2:ℚ)^a ≤ 2/(2:ℚ)^m :=
        div_le_div_of_nonneg_left (by norm_num) ht hp
      exact (E.uniform_prefix_root_gap_binary m).trans (add_le_add le_rfl hrec)
    · have hme : m ≤ e := by omega
      have hp : (2:ℚ)^m ≤ (2:ℚ)^e := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hme
      have hrec : (2:ℚ)/(2:ℚ)^e ≤ 2/(2:ℚ)^m :=
        div_le_div_of_nonneg_left (by norm_num) ht hp
      exact (E.uniform_prefix_root_gap_five m).trans (add_le_add le_rfl hrec)
  have heq : dyadicError m + 2/(2:ℚ)^m =
      (4*((m+1:ℕ):ℚ)^2+10)/(2:ℚ)^m := by
    unfold dyadicError
    ring
  rw [heq] at hgap
  have hh := (div_le_div_iff₀ hd2 ht).mp hgap
  dsimp [d] at hh
  nlinarith

/-- The positive gap below the integer target 2 has denominator D. -/
theorem prefix_integer_root_gap (E : ExactData a e P) (T : ℕ) :
    (1:ℚ)/(E.prefixRootProduct T:ℚ) ≤
      2-ratio (P.filter (fun p => p ≤ T)) := by
  let N := smoothNumerator (P.filter (fun p => p ≤ T))
  let D := E.prefixRootProduct T
  have hd : (0:ℚ) < D := by exact_mod_cast E.prefixRootProduct_pos T
  have hlt := (E.ratio_subset_le (Finset.filter_subset (fun p => p ≤ T) P)).trans_lt
    E.ratio_lt_two
  rw [E.prefix_ratio_eq_root_quotient T] at hlt ⊢
  have hnq : (N:ℚ) < 2*(D:ℚ) := (div_lt_iff₀ hd).mp hlt
  have hn : N < 2*D := by exact_mod_cast hnq
  have hdiff : (1:ℚ) ≤ 2*(D:ℚ)-(N:ℚ) := by
    have hh : N+1 ≤ 2*D := by omega
    have hhq : (N:ℚ)+1 ≤ 2*(D:ℚ) := by exact_mod_cast hh
    linarith
  have hh := (div_le_div_iff_of_pos_right hd).mpr hdiff
  change 1/(D:ℚ) ≤ 2-(N:ℚ)/(D:ℚ)
  calc
    _ ≤ (2*(D:ℚ)-(N:ℚ))/(D:ℚ) := hh
    _ = _ := by field_simp

theorem source_integer_gap_le_binary_and_five (E : ExactData a e P) :
    2-ratio P ≤ 2/(2:ℚ)^a + 2/(2:ℚ)^e := by
  have he : 0 < (5:ℚ)^e := by positivity
  have hb : 0 < (2:ℚ)^e := by positivity
  have hp : (2:ℚ)^e ≤ (5:ℚ)^e+1 := by
    have hh : (2:ℚ)^e ≤ (5:ℚ)^e := by
      exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 5) e
    linarith
  have hsource : 2-sourceTarget 5 e = 2/((5:ℚ)^e+1) := by
    unfold sourceTarget
    norm_num only [Nat.cast_ofNat]
    field_simp
    ring
  have hsource_le : 2-sourceTarget 5 e ≤ 2/(2:ℚ)^e := by
    rw [hsource]
    exact div_le_div_of_nonneg_left (by norm_num) hb hp
  have hbinary := E.five_target_gap_le_tail_plus_source
    (S := P) (t := 0) (by simp)
  linarith

/-- If both source exponents exceed the cutoff exponent, the required
root product is linear in 2^m up to an explicit polynomial. -/
theorem uniform_prefix_root_mass_both (E : ExactData a e P) {m : ℕ}
    (hma : m ≤ a) (hme : m ≤ e) :
    (2:ℚ)^m ≤ (4*((m+1:ℕ):ℚ)^2+12) * (E.prefixRootProduct (2^m):ℚ) := by
  have ht : 0 < (2:ℚ)^m := by positivity
  have hd : (0:ℚ) < E.prefixRootProduct (2^m) := by
    exact_mod_cast E.prefixRootProduct_pos (2^m)
  have haP : (2:ℚ)^m ≤ (2:ℚ)^a := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hma
  have heP : (2:ℚ)^m ≤ (2:ℚ)^e := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hme
  have hrecA : (2:ℚ)/(2:ℚ)^a ≤ 2/(2:ℚ)^m :=
    div_le_div_of_nonneg_left (by norm_num) ht haP
  have hrecE : (2:ℚ)/(2:ℚ)^e ≤ 2/(2:ℚ)^m :=
    div_le_div_of_nonneg_left (by norm_num) ht heP
  have hgap := E.prefix_integer_root_gap (2^m)
  have htail := E.abundance_tail_le_uniform_dyadic m
  have hsource := E.source_integer_gap_le_binary_and_five
  have hupper : (1:ℚ)/(E.prefixRootProduct (2^m):ℚ) ≤
      (4*((m+1:ℕ):ℚ)^2+12)/(2:ℚ)^m := by
    have heq : (4*((m+1:ℕ):ℚ)^2+12)/(2:ℚ)^m =
        (4*((m+1:ℕ):ℚ)^2+8)/(2:ℚ)^m+2/(2:ℚ)^m+2/(2:ℚ)^m := by ring
    rw [heq]
    linarith
  simpa only [one_mul] using (div_le_div_iff₀ hd ht).mp hupper

#print axioms prefix_uniform_five_root_gap
#print axioms prefix_uniform_two_root_gap
#print axioms uniform_prefix_root_gap_binary
#print axioms uniform_prefix_root_gap_five
#print axioms uniform_prefix_root_mass
#print axioms prefix_integer_root_gap
#print axioms source_integer_gap_le_binary_and_five
#print axioms uniform_prefix_root_mass_both

end Erdos1052Phase3.ExactData
