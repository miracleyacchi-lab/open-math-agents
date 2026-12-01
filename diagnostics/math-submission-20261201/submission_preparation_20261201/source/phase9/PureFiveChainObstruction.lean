/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A conditional arithmetic obstruction for a pure five-source chain

This file concerns the explicitly displayed integer equation and its
exponent hypotheses. It does not assume or prove that every two-leaf
source forest has this form, and does not assert a general L5 >= 3 bound.
-/

namespace Erdos1052Phase4.PureFiveChain

def PureEquation (b h R N : ℕ) : Prop :=
  2^h * (5^b+1) * (2^R-1) = 5^b * (5^N-1)

theorem power_eq_one_iff_dvd_sub {A q n : ℕ} (hA : 0 < A) :
    (A : ZMod q)^n = 1 ↔ q ∣ A^n-1 := by
  have hle : 1 ≤ A^n := Nat.one_le_pow n A hA
  rw [← ZMod.natCast_eq_zero_iff (A^n-1) q]
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, sub_eq_zero]

theorem modulus_dvd_of_exponent_dvd {A q k n : ℕ} (hA : 0 < A)
    (hpow : (A : ZMod q)^k = 1) (hkn : k ∣ n) : q ∣ A^n-1 := by
  apply (power_eq_one_iff_dvd_sub hA).mp
  obtain ⟨t, rfl⟩ := hkn
  rw [pow_mul, hpow, one_pow]

theorem exponent_dvd_of_modulus_dvd {A q k n : ℕ} (hA : 0 < A)
    (horder : orderOf (A : ZMod q) = k) (hd : q ∣ A^n-1) : k ∣ n := by
  rw [← horder, orderOf_dvd_iff_pow_eq_one]
  exact (power_eq_one_iff_dvd_sub hA).mpr hd

theorem exact_order_of_certificate {A q k : ℕ} (hk : 0 < k)
    (hpow : (A : ZMod q)^k = 1)
    (hsmall : ∀ p ∈ k.primeFactors, (A : ZMod q)^(k/p) ≠ 1) :
    orderOf (A : ZMod q) = k := by
  apply orderOf_eq_of_pow_and_pow_div_prime hk hpow
  intro p hp hpd
  exact hsmall p (hp.mem_primeFactors hpd hk.ne')

theorem exact_order_of_330_power_certificate {A q k : ℕ} (hk : 0 < k)
    (hbound : k ∣ 330^4) (hpow : (A : ZMod q)^k = 1)
    (hc2 : 2 ∣ k → (A : ZMod q)^(k/2) ≠ 1)
    (hc3 : 3 ∣ k → (A : ZMod q)^(k/3) ≠ 1)
    (hc5 : 5 ∣ k → (A : ZMod q)^(k/5) ≠ 1)
    (hc11 : 11 ∣ k → (A : ZMod q)^(k/11) ≠ 1) :
    orderOf (A : ZMod q) = k := by
  apply orderOf_eq_of_pow_and_pow_div_prime hk hpow
  intro p hp hpd
  have h330 : p ∣ 330 := hp.dvd_of_dvd_pow (hpd.trans hbound)
  change p ∣ 2*(3*(5*11)) at h330
  rcases hp.dvd_mul.mp h330 with h2 | hrest
  · have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2
    subst p
    exact hc2 hpd
  · rcases hp.dvd_mul.mp hrest with h3 | hrest
    · have heq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
      subst p
      exact hc3 hpd
    · rcases hp.dvd_mul.mp hrest with h5 | h11
      · have heq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
        subst p
        exact hc5 hpd
      · have heq : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h11
        subst p
        exact hc11 hpd

theorem order_five_mod_nine : orderOf (5 : ZMod 9) = 6 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_two_mod_thirty_one : orderOf (2 : ZMod 31) = 5 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_five_mod_thirty_one : orderOf (5 : ZMod 31) = 3 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_two_mod_seven : orderOf (2 : ZMod 7) = 3 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_five_mod_151 : orderOf (5 : ZMod 151) = 75 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_two_mod_101 : orderOf (2 : ZMod 101) = 100 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_five_mod_331 : orderOf (5 : ZMod 331) = 165 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_two_mod_23 : orderOf (2 : ZMod 23) = 11 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_five_mod_13751 : orderOf (5 : ZMod 13751) = 6875 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_five_mod_1801 : orderOf (5 : ZMod 1801) = 900 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem order_two_mod_22501 : orderOf (2 : ZMod 22501) = 22500 := by
  apply exact_order_of_330_power_certificate (by decide) (by norm_num) (by reduce_mod_char)
  all_goals norm_num <;> reduce_mod_char <;> decide

theorem two_to_five {b h R N q : ℕ} (heq : PureEquation b h R N)
    (hq5 : q.Coprime 5) (hd : q ∣ 2^R-1) : q ∣ 5^N-1 := by
  have hleft : q ∣ 2^h*(5^b+1)*(2^R-1) := dvd_mul_of_dvd_right hd _
  rw [heq] at hleft
  exact (hq5.pow_right b).dvd_of_dvd_mul_left hleft

theorem five_to_two {b h R N q : ℕ} (heq : PureEquation b h R N)
    (hq2 : q.Coprime 2) (hqD : q.Coprime (5^b+1))
    (hd : q ∣ 5^N-1) : q ∣ 2^R-1 := by
  have hright : q ∣ 5^b*(5^N-1) := dvd_mul_of_dvd_right hd _
  rw [← heq] at hright
  exact ((hq2.pow_right h).mul_right hqD).dvd_of_dvd_mul_left hright

theorem five_dvd_R_forces_three_dvd_N {b h R N : ℕ}
    (heq : PureEquation b h R N) (hR : 5 ∣ R) : 3 ∣ N := by
  have hd31 : 31 ∣ 2^R-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (2 : ZMod 31)^5 = 1) hR
  have hN31 := two_to_five heq (by decide) hd31
  exact exponent_dvd_of_modulus_dvd (by decide) order_five_mod_thirty_one hN31

theorem six_dvd_N_forces_three_dvd_R {b h R N : ℕ}
    (heq : PureEquation b h R N) (hD : Nat.Coprime 7 (5^b+1))
    (hN : 6 ∣ N) : 3 ∣ R := by
  have hd7 : 7 ∣ 5^N-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (5 : ZMod 7)^6 = 1) hN
  have hR7 := five_to_two heq (by decide) hD hd7
  exact exponent_dvd_of_modulus_dvd (by decide) order_two_mod_seven hR7

theorem b_one_forces_twenty {h R N : ℕ}
    (heq : PureEquation 1 h R N) (hR4 : 4 ∣ R) : 20 ∣ R := by
  have hR3 : 3 ∣ 2^R-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (2 : ZMod 3)^4 = 1) hR4
  have h9 : 9 ∣ 6*(2^R-1) := by
    simpa using mul_dvd_mul (by decide : 3 ∣ 6) hR3
  have h9left : 9 ∣ 2^h*6*(2^R-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right h9 _
  have heq' : 2^h*6*(2^R-1) = 5*(5^N-1) := by
    simpa [PureEquation] using heq
  rw [heq'] at h9left
  have h9N : 9 ∣ 5^N-1 :=
    (show Nat.Coprime 9 5 by decide).dvd_of_dvd_mul_left h9left
  have hN6 : 6 ∣ N := exponent_dvd_of_modulus_dvd
    (by decide) order_five_mod_nine h9N
  have hN3 : 3 ∣ N := (by decide : 3 ∣ 6).trans hN6
  have h31N : 31 ∣ 5^N-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (5 : ZMod 31)^3 = 1) hN3
  have h31R := five_to_two heq (by decide) (by decide) h31N
  have hR5 : 5 ∣ R := exponent_dvd_of_modulus_dvd
    (by decide) order_two_mod_thirty_one h31R
  exact (show Nat.Coprime 4 5 by decide).mul_dvd_of_dvd_of_dvd hR4 hR5

theorem b_two_forces_hundred {h R N : ℕ}
    (heq : PureEquation 2 h R N) (hNeven : Even N) (hR20 : 20 ∣ R) :
    100 ∣ R := by
  have hR5 : 5 ∣ R := (by decide : 5 ∣ 20).trans hR20
  have hN3 := five_dvd_R_forces_three_dvd_N heq hR5
  have hN2 : 2 ∣ N := even_iff_two_dvd.mp hNeven
  have hN6 : 6 ∣ N :=
    (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hN2 hN3
  have hR3 := six_dvd_N_forces_three_dvd_R heq (by decide) hN6
  have hR15 : 15 ∣ R :=
    (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd hR3 hR5
  have h151R : 151 ∣ 2^R-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (2 : ZMod 151)^15 = 1) hR15
  have h151N := two_to_five heq (by decide) h151R
  have hN75 : 75 ∣ N := exponent_dvd_of_modulus_dvd
    (by decide) order_five_mod_151 h151N
  have hN25 : 25 ∣ N := (by decide : 25 ∣ 75).trans hN75
  have h101N : 101 ∣ 5^N-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (5 : ZMod 101)^25 = 1) hN25
  have h101R := five_to_two heq (by decide) (by decide) h101N
  exact exponent_dvd_of_modulus_dvd (by decide) order_two_mod_101 h101R

theorem b_four_forces_twenty_five_hundred {h R N : ℕ}
    (heq : PureEquation 4 h R N) (hNeven : Even N) (hR500 : 500 ∣ R) :
    2500 ∣ R := by
  have hR5 : 5 ∣ R := (by decide : 5 ∣ 500).trans hR500
  have hN3 := five_dvd_R_forces_three_dvd_N heq hR5
  have hN2 : 2 ∣ N := even_iff_two_dvd.mp hNeven
  have hN6 : 6 ∣ N :=
    (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hN2 hN3
  have hR3 := six_dvd_N_forces_three_dvd_R heq (by decide) hN6
  have hR10 : 10 ∣ R := (by decide : 10 ∣ 500).trans hR500
  have hR30 : 30 ∣ R :=
    (show Nat.Coprime 3 10 by decide).mul_dvd_of_dvd_of_dvd hR3 hR10
  have h331R : 331 ∣ 2^R-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (2 : ZMod 331)^30 = 1) hR30
  have h331N := two_to_five heq (by decide) h331R
  have hN165 : 165 ∣ N := exponent_dvd_of_modulus_dvd
    (by decide) order_five_mod_331 h331N
  have hN11 : 11 ∣ N := (by decide : 11 ∣ 165).trans hN165
  have hN22 : 22 ∣ N :=
    (show Nat.Coprime 2 11 by decide).mul_dvd_of_dvd_of_dvd hN2 hN11
  have h23N : 23 ∣ 5^N-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (5 : ZMod 23)^22 = 1) hN22
  have h23R := five_to_two heq (by decide) (by decide) h23N
  have hR11 : 11 ∣ R := exponent_dvd_of_modulus_dvd
    (by decide) order_two_mod_23 h23R
  have hR125 : 125 ∣ R := (by decide : 125 ∣ 500).trans hR500
  have hR1375 : 1375 ∣ R :=
    (show Nat.Coprime 11 125 by decide).mul_dvd_of_dvd_of_dvd hR11 hR125
  have h13751R : 13751 ∣ 2^R-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (2 : ZMod 13751)^1375 = 1) hR1375
  have h13751N := two_to_five heq (by decide) h13751R
  have hN6875 : 6875 ∣ N := exponent_dvd_of_modulus_dvd
    (by decide) order_five_mod_13751 h13751N
  have hN625 : 625 ∣ N := (by decide : 625 ∣ 6875).trans hN6875
  have hR25 : 25 ∣ R := (by decide : 25 ∣ 500).trans hR500
  have h1801R : 1801 ∣ 2^R-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (2 : ZMod 1801)^25 = 1) hR25
  have h1801N := two_to_five heq (by decide) h1801R
  have hN900 : 900 ∣ N := exponent_dvd_of_modulus_dvd
    (by decide) order_five_mod_1801 h1801N
  have hN9 : 9 ∣ N := (by decide : 9 ∣ 900).trans hN900
  have hN5625 : 5625 ∣ N :=
    (show Nat.Coprime 9 625 by decide).mul_dvd_of_dvd_of_dvd hN9 hN625
  have h22501N : 22501 ∣ 5^N-1 := modulus_dvd_of_exponent_dvd
    (by decide) (by reduce_mod_char : (5 : ZMod 22501)^5625 = 1) hN5625
  have h22501R := five_to_two heq (by decide) (by decide) h22501N
  have hR22500 : 22500 ∣ R := exponent_dvd_of_modulus_dvd
    (by decide) order_two_mod_22501 h22501R
  exact (by decide : 2500 ∣ 22500).trans hR22500

/-- The exact arithmetic equation is incompatible with the stated
five-adic divisibility level. These are explicit input conditions. -/
theorem no_pure_equation_of_exact_divisibility {b h R N : ℕ}
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hNeven : Even N)
    (heq : PureEquation b h R N)
    (hlo : 4*5^(b-1) ∣ R) (hhi : ¬ 4*5^b ∣ R) : False := by
  rcases hb with rfl | rfl | rfl
  · apply hhi
    simpa using b_one_forces_twenty heq (by simpa using hlo)
  · apply hhi
    simpa using b_two_forces_hundred heq hNeven (by simpa using hlo)
  · apply hhi
    simpa using b_four_forces_twenty_five_hundred heq hNeven (by simpa using hlo)

/-- Valuation formulation. The hypothesis R > 0 is explicit because the
natural-number factorization of zero is zero. -/
theorem no_pure_equation_of_factorization {b h R N : ℕ}
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hRpos : 0 < R) (hNeven : Even N)
    (heq : PureEquation b h R N) (hR4 : 4 ∣ R)
    (hval : R.factorization 5 = b-1) : False := by
  have hbpos : 0 < b := by omega
  have h5low : 5^(b-1) ∣ R :=
    ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hRpos.ne').mpr (by omega)
  have hlo : 4*5^(b-1) ∣ R :=
    ((show Nat.Coprime 4 5 by decide).pow_right (b-1)).mul_dvd_of_dvd_of_dvd hR4 h5low
  have hhi : ¬ 4*5^b ∣ R := by
    intro hhigh
    have h5high : 5^b ∣ R := (dvd_mul_left (5^b) 4).trans hhigh
    have hle := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hRpos.ne').mp h5high
    omega
  exact no_pure_equation_of_exact_divisibility hb hNeven heq hlo hhi

#print no_pure_equation_of_exact_divisibility
#print no_pure_equation_of_factorization
#print axioms no_pure_equation_of_exact_divisibility
#print axioms no_pure_equation_of_factorization

end Erdos1052Phase4.PureFiveChain
