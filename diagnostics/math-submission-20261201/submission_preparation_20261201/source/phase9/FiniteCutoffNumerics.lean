/- SPDX-License-Identifier: Apache-2.0 -/
import FiniteThresholdRecurrence
import UniformAbundanceGap

/-!
# Exact arithmetic for forcing a critical interval

The lemmas are finite natural/rational inequalities. The last lemma
accepts a rational prefix gap and the finite tail estimate explicitly;
it does not presume that those estimates follow from a bare leaf count.
-/

namespace Erdos1052Phase7.FiniteThreshold

theorem denominatorCap_pos {C : ℕ} (hC : 0 < C) : 0 < denominatorCap C := by
  exact Nat.pow_pos hC

theorem denominatorCap_le_power_two (C : ℕ) :
    denominatorCap C ≤ 2^(C^2) := by
  have hc : C ≤ 2^C := (show C < 2^C from Nat.lt_two_pow_self).le
  calc
    denominatorCap C ≤ (2^C)^C := Nat.pow_le_pow_left hc C
    _ = 2^(C^2) := by rw [← pow_mul]; simp [pow_two]

theorem source_denominator_large {C x : ℕ} (hx : 2*C^2+5 ≤ x) :
    32*(denominatorCap C)^2 ≤ 2^x := by
  have hd := Nat.pow_le_pow_left (denominatorCap_le_power_two C) 2
  have heq : 32*(2^(C^2))^2 = 2^(2*C^2+5) := by
    rw [← pow_mul, show C^2*2 = 2*C^2 by omega, pow_add]
    norm_num
    exact Nat.mul_comm _ _
  calc
    32*(denominatorCap C)^2 ≤ 32*(2^(C^2))^2 := Nat.mul_le_mul_left 32 hd
    _ = 2^(2*C^2+5) := heq
    _ ≤ 2^x := Nat.pow_le_pow_right (by decide) hx

theorem source_error_le_gap_fraction {C x : ℕ} (hC : 0 < C)
    (hx : 2*C^2+5 ≤ x) :
    (2:ℚ)/(2:ℚ)^x ≤ 1/(16*(denominatorCap C:ℚ)^2) := by
  have hd : 0 < (denominatorCap C:ℚ) := by
    exact_mod_cast denominatorCap_pos hC
  have hden : 0 < 16*(denominatorCap C:ℚ)^2 := by positivity
  have hp : 0 < (2:ℚ)^x := by positivity
  apply (div_le_div_iff₀ hp hden).mpr
  have hn := source_denominator_large hx
  have hq : (32:ℚ)*(denominatorCap C:ℚ)^2 ≤ (2:ℚ)^x := by exact_mod_cast hn
  nlinarith

theorem tail_error_lt_gap_fraction (L : ℕ) {H : ℕ} (hH : 2 ≤ H) :
    (4:ℚ)*L/(nextCutoff L H:ℚ) <
      1/(16*(denominatorCap (chainCap H):ℚ)^2) := by
  have hC : 0 < chainCap H := by have := self_le_chainCap H; omega
  have hd : 0 < (denominatorCap (chainCap H):ℚ) := by
    exact_mod_cast denominatorCap_pos hC
  have hL : 0 ≤ (L:ℚ) := by exact_mod_cast Nat.zero_le L
  have heq : (nextCutoff L H:ℚ) =
      64*((L:ℚ)+1)*(denominatorCap (chainCap H):ℚ)^2 := by
    simp only [nextCutoff, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, Nat.cast_pow]
  have hu : 0 < (nextCutoff L H:ℚ) := by rw [heq]; positivity
  have hden : 0 < 16*(denominatorCap (chainCap H):ℚ)^2 := by positivity
  apply (div_lt_div_iff₀ hu hden).mpr
  rw [heq]
  nlinarith [sq_pos_of_pos hd]

/-- The actual prefix gap cannot be filled by a sufficiently far finite
tail and a sufficiently large source exponent. -/
theorem no_large_gap_with_small_tail {L H x : ℕ} {g : ℚ}
    (hH : 2 ≤ H) (hx : 2*(chainCap H)^2+5 ≤ x)
    (hgap : 1/(4*(denominatorCap (chainCap H):ℚ)^2) ≤ g)
    (hupper : g ≤ (4:ℚ)*L/(nextCutoff L H:ℚ)+(2:ℚ)/(2:ℚ)^x) :
    False := by
  have hC : 0 < chainCap H := by have := self_le_chainCap H; omega
  have hd : 0 < (denominatorCap (chainCap H):ℚ) := by
    exact_mod_cast denominatorCap_pos hC
  have he := source_error_le_gap_fraction hC hx
  have ht := tail_error_lt_gap_fraction L hH
  have hpos : 0 < 1/(16*(denominatorCap (chainCap H):ℚ)^2) := by positivity
  have hratio : (1:ℚ)/(4*(denominatorCap (chainCap H):ℚ)^2) =
      4*(1/(16*(denominatorCap (chainCap H):ℚ)^2)) := by ring
  rw [hratio] at hgap
  linarith

#print axioms denominatorCap_le_power_two
#print axioms source_denominator_large
#print axioms source_error_le_gap_fraction
#print axioms tail_error_lt_gap_fraction
#print axioms no_large_gap_with_small_tail

end Erdos1052Phase7.FiniteThreshold
