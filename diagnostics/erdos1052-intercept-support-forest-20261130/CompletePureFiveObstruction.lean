/- SPDX-License-Identifier: Apache-2.0 -/
import PureFiveChainObstruction

/-!
# Closing the exact-level interface for the pure five-chain equation

All five-adic divisibility hypotheses are derived from the equation.
The remaining inputs are b = 1, 2, or 4, an even positive N, and the
displayed equality. No source forest or quotient primality is assumed.
-/

namespace Erdos1052Phase5.PureFiveChain

open Erdos1052Phase4.PureFiveChain

theorem order_two_mod_five : orderOf (2 : ZMod 5) = 4 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_two_mod_twenty_five : orderOf (2 : ZMod 25) = 20 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_two_mod_125 : orderOf (2 : ZMod 125) = 100 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_two_mod_625 : orderOf (2 : ZMod 625) = 500 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_two_mod_3125 : orderOf (2 : ZMod 3125) = 2500 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem five_not_dvd_power_sub_one {N : ℕ} (hN : 0 < N) :
    ¬ 5 ∣ 5^N-1 := by
  intro hd
  have hpow := (power_eq_one_iff_dvd_sub (q := 5) (by decide : 0 < (5 : ℕ))).mpr hd
  norm_num at hpow
  have hzero : (5 : ZMod 5) = 0 := by decide
  rw [hzero, zero_pow hN.ne'] at hpow
  exact (by decide : (0 : ZMod 5) ≠ 1) hpow

/-- The exact source exponent supplies exactly b factors of 5 in 2^R-1.
This derivation holds for every b, without any b = 1, 2, 4 restriction. -/
theorem exact_five_divisibility_of_equation {b h R N : ℕ}
    (hN : 0 < N) (heq : PureEquation b h R N) :
    5^b ∣ 2^R-1 ∧ ¬ 5^(b+1) ∣ 2^R-1 := by
  have hcop2 : Nat.Coprime (5^b) (2^h) :=
    ((show Nat.Coprime 5 2 by decide).pow_left b).pow_right h
  have hcopD : Nat.Coprime (5^b) (5^b+1) := by
    simp [Nat.Coprime]
  constructor
  · have hd : 5^b ∣ 2^h*(5^b+1)*(2^R-1) := by
      rw [heq]
      exact dvd_mul_right _ _
    exact (hcop2.mul_right hcopD).dvd_of_dvd_mul_left hd
  · intro hd
    have hright : 5^(b+1) ∣ 5^b*(5^N-1) := by
      rw [← heq]
      exact dvd_mul_of_dvd_right hd _
    rw [pow_succ] at hright
    have hc : 5 ∣ 5^N-1 :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 5^b)).mp hright
    exact five_not_dvd_power_sub_one hN hc

/-- Fixed checked orders turn the internally derived five-adic level into
the exponent divisibilities required by the phase4 propagation cycle. -/
theorem exact_exponent_divisibility_of_equation {b h R N : ℕ}
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hN : 0 < N)
    (heq : PureEquation b h R N) :
    4*5^(b-1) ∣ R ∧ ¬ 4*5^b ∣ R := by
  obtain ⟨hlo, hhi⟩ := exact_five_divisibility_of_equation hN heq
  rcases hb with rfl | rfl | rfl
  · constructor
    · simpa using exponent_dvd_of_modulus_dvd (by decide) order_two_mod_five
        (by simpa using hlo)
    · intro hR
      apply hhi
      have hd : 20 ∣ R := by simpa using hR
      have hpow : (2 : ZMod 25)^20 = 1 := by reduce_mod_char
      simpa using modulus_dvd_of_exponent_dvd (by decide) hpow hd
  · constructor
    · simpa using exponent_dvd_of_modulus_dvd (by decide) order_two_mod_twenty_five
        (by simpa using hlo)
    · intro hR
      apply hhi
      have hd : 100 ∣ R := by simpa using hR
      have hpow : (2 : ZMod 125)^100 = 1 := by reduce_mod_char
      simpa using modulus_dvd_of_exponent_dvd (by decide) hpow hd
  · constructor
    · simpa using exponent_dvd_of_modulus_dvd (by decide) order_two_mod_625
        (by simpa using hlo)
    · intro hR
      apply hhi
      have hd : 2500 ∣ R := by simpa using hR
      have hpow : (2 : ZMod 3125)^2500 = 1 := by reduce_mod_char
      simpa using modulus_dvd_of_exponent_dvd (by decide) hpow hd

/-- The complete arithmetic obstruction: no externally supplied valuation
or exponent-divisibility hypothesis remains. -/
theorem no_pure_equation {b h R N : ℕ}
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hNeven : Even N) (hN : 0 < N) :
    ¬ PureEquation b h R N := by
  intro heq
  obtain ⟨hlo, hhi⟩ := exact_exponent_divisibility_of_equation hb hN heq
  exact no_pure_equation_of_exact_divisibility hb hNeven heq hlo hhi

#print axioms exact_five_divisibility_of_equation
#print axioms exact_exponent_divisibility_of_equation
#print axioms no_pure_equation

end Erdos1052Phase5.PureFiveChain
