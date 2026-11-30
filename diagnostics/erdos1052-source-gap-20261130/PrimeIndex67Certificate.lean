/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
Kernel-checked Lucas certificates for (5^67 + 1) / 6.
The untrusted discovery data are in prime_index_source_audit.json.
Every factorization and modular-power calculation is proved below.
The Lucas criterion is Mathlib.NumberTheory.LucasPrimality.lucas_primality.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace Erdos1052PrimeIndex67

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_31 : Nat.Prime 31 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_67 : Nat.Prime 67 := by norm_num

private theorem prime_71 : Nat.Prime 71 := by norm_num

private theorem prime_103 : Nat.Prime 103 := by norm_num

private theorem prime_127 : Nat.Prime 127 := by norm_num

private theorem prime_199 : Nat.Prime 199 := by norm_num

private theorem prime_521 : Nat.Prime 521 := by norm_num

private theorem prime_2437 : Nat.Prime 2437 := by
  apply lucas_primality 2437 (2 : ZMod 2437)
  · change (2 : ZMod 2437) ^ 2436 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (2437 : ℕ) - 1 = 2 * (2 * (3 * (7 * (29)))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_7,
      Nat.prime_dvd_prime_iff_eq hq prime_29] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_3701 : Nat.Prime 3701 := by
  apply lucas_primality 3701 (2 : ZMod 3701)
  · change (2 : ZMod 3701) ^ 3700 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (3701 : ℕ) - 1 = 2 * (2 * (5 * (5 * (37)))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_5,
      Nat.prime_dvd_prime_iff_eq hq prime_37] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_5281 : Nat.Prime 5281 := by
  apply lucas_primality 5281 (7 : ZMod 5281)
  · change (7 : ZMod 5281) ^ 5280 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (5281 : ℕ) - 1 = 2 * (2 * (2 * (2 * (2 * (3 * (5 * (11))))))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_5,
      Nat.prime_dvd_prime_iff_eq hq prime_11] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_38993 : Nat.Prime 38993 := by
  apply lucas_primality 38993 (3 : ZMod 38993)
  · change (3 : ZMod 38993) ^ 38992 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (38993 : ℕ) - 1 = 2 * (2 * (2 * (2 * (2437)))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_2437] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_595123 : Nat.Prime 595123 := by
  apply lucas_primality 595123 (2 : ZMod 595123)
  · change (2 : ZMod 595123) ^ 595122 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (595123 : ℕ) - 1 = 2 * (3 * (11 * (71 * (127)))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_11,
      Nat.prime_dvd_prime_iff_eq hq prime_71,
      Nat.prime_dvd_prime_iff_eq hq prime_127] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_12207031 : Nat.Prime 12207031 := by
  apply lucas_primality 12207031 (6 : ZMod 12207031)
  · change (6 : ZMod 12207031) ^ 12207030 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (12207031 : ℕ) - 1 = 2 * (3 * (5 * (11 * (71 * (521))))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_5,
      Nat.prime_dvd_prime_iff_eq hq prime_11,
      Nat.prime_dvd_prime_iff_eq hq prime_71,
      Nat.prime_dvd_prime_iff_eq hq prime_521] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_190771747 : Nat.Prime 190771747 := by
  apply lucas_primality 190771747 (2 : ZMod 190771747)
  · change (2 : ZMod 190771747) ^ 190771746 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (190771747 : ℕ) - 1 = 2 * (3 * (11 * (11 * (71 * (3701))))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_11,
      Nat.prime_dvd_prime_iff_eq hq prime_71,
      Nat.prime_dvd_prime_iff_eq hq prime_3701] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_5855734783 : Nat.Prime 5855734783 := by
  apply lucas_primality 5855734783 (3 : ZMod 5855734783)
  · change (3 : ZMod 5855734783) ^ 5855734782 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (5855734783 : ℕ) - 1 = 2 * (3 * (3 * (3 * (3 * (3 * (3 * (103 * (38993)))))))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_103,
      Nat.prime_dvd_prime_iff_eq hq prime_38993] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

private theorem prime_386478495679 : Nat.Prime 386478495679 := by
  apply lucas_primality 386478495679 (3 : ZMod 386478495679)
  · change (3 : ZMod 386478495679) ^ 386478495678 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (386478495679 : ℕ) - 1 = 2 * (3 * (11 * (5855734783))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_11,
      Nat.prime_dvd_prime_iff_eq hq prime_5855734783] at hd
    rcases hd with rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

theorem cyclotomic_prime : Nat.Prime 11293772630057337854244300009061892827351888021 := by
  apply lucas_primality 11293772630057337854244300009061892827351888021 (2 : ZMod 11293772630057337854244300009061892827351888021)
  · change (2 : ZMod 11293772630057337854244300009061892827351888021) ^ 11293772630057337854244300009061892827351888020 = 1
    reduce_mod_char
  · intro q hq hd
    have fac : (11293772630057337854244300009061892827351888021 : ℕ) - 1 = 2 * (2 * (3 * (5 * (7 * (23 * (31 * (67 * (199 * (5281 * (595123 * (12207031 * (190771747 * (386478495679))))))))))))) := by norm_num
    rw [fac] at hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_5,
      Nat.prime_dvd_prime_iff_eq hq prime_7,
      Nat.prime_dvd_prime_iff_eq hq prime_23,
      Nat.prime_dvd_prime_iff_eq hq prime_31,
      Nat.prime_dvd_prime_iff_eq hq prime_67,
      Nat.prime_dvd_prime_iff_eq hq prime_199,
      Nat.prime_dvd_prime_iff_eq hq prime_5281,
      Nat.prime_dvd_prime_iff_eq hq prime_595123,
      Nat.prime_dvd_prime_iff_eq hq prime_12207031,
      Nat.prime_dvd_prime_iff_eq hq prime_190771747,
      Nat.prime_dvd_prime_iff_eq hq prime_386478495679] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals reduce_mod_char <;> decide

end Erdos1052PrimeIndex67

#print axioms Erdos1052PrimeIndex67.cyclotomic_prime
