/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BinarySource
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum

/-!
# The absolute five-adic bound for a unitary-divisor source

For a finite set of primes satisfying the unitary-divisor balance, the source
`2 ^ a + 1` is not divisible by `125`. Consequently its exponent at five is
at most two, expressed using both `padicValNat` and `Nat.factorization`.

The modular argument gives `a = 50 * u` with `Odd u`. Then both 41 and 101
are source divisors and force two occurrences of three on the left side.
The finite-prime product on the right contains three at most once.

The finite-prime supply helpers are adapted from the existing `FiveSupport`
lemmas of `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3`,
credited there to @jacklarmer (Codex). The source bound is the theorem from:
https://github.com/miracleyacchi-lab/open-math-agents/pull/41

This file imports only Mathlib and does not use an open Erdős conjecture.
-/

open scoped BigOperators

namespace Erdos1052FiveSourceBound

/-- Reduction of the exponent modulo a verified period of 2 modulo 125. -/
theorem two_pow_mod_125 (a : ℕ) :
    2 ^ a % 125 = 2 ^ (a % 100) % 125 := by
  calc
    2 ^ a % 125 =
        (2 ^ (a % 100) * (2 ^ 100) ^ (a / 100)) % 125 := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = 2 ^ (a % 100) % 125 := by
      rw [Nat.mul_mod, Nat.pow_mod (2 ^ 100) (a / 100) 125]
      norm_num

/-- The unique exponent class modulo 100 at which 2 is -1 modulo 125. -/
private theorem mod125_residue_certificate :
    ∀ r : Fin 100, (2 ^ (r : ℕ) + 1) % 125 = 0 → (r : ℕ) = 50 := by
  decide

/-- Divisibility by 125 forces a to be 50 times an odd natural number. -/
theorem exists_odd_mul_fifty_of_125_dvd {a : ℕ}
    (h125 : 125 ∣ 2 ^ a + 1) :
    ∃ u : ℕ, a = 50 * u ∧ Odd u := by
  have hr : a % 100 < 100 := Nat.mod_lt a (by decide)
  have hred : (2 ^ (a % 100) + 1) % 125 = 0 := by
    rw [Nat.add_mod, ← two_pow_mod_125 a, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd h125
  have hrem : a % 100 = 50 :=
    mod125_residue_certificate ⟨a % 100, hr⟩ hred
  refine ⟨2 * (a / 100) + 1, ?_, odd_two_mul_add_one _⟩
  have hdiv := Nat.mod_add_div a 100
  omega

/-- The entire fixed source at exponent 50 divides the hypothesized source. -/
theorem two_pow_fifty_add_one_dvd_of_125_dvd {a : ℕ}
    (h125 : 125 ∣ 2 ^ a + 1) :
    2 ^ 50 + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨u, rfl, hu⟩ := exists_odd_mul_fifty_of_125_dvd h125
  simpa only [one_pow, pow_mul] using
    hu.nat_add_dvd_pow_add_pow (2 ^ 50) 1

/-- The two distinct ordinary primes giving the collision at 3. -/
theorem forty_one_and_one_hundred_one_dvd_of_125_dvd {a : ℕ}
    (h125 : 125 ∣ 2 ^ a + 1) :
    41 ∣ 2 ^ a + 1 ∧ 101 ∣ 2 ^ a + 1 := by
  have hsource := two_pow_fifty_add_one_dvd_of_125_dvd h125
  constructor
  · exact dvd_trans (by norm_num : 41 ∣ 2 ^ 50 + 1) hsource
  · exact dvd_trans (by norm_num : 101 ∣ 2 ^ 50 + 1) hsource


end Erdos1052FiveSourceBound

namespace Erdos1052Phase3.BinarySource

/-- Source-only version: distinct ordinary parents 41 and 101 cannot both
supply the ordinary child 3. No full two-source balance is used. -/
theorem not_125_dvd_source {a : ℕ} (F : BinarySource a) :
    ¬ 125 ∣ 2^a+1 := by
  intro h125
  obtain ⟨h41, h101⟩ :=
    Erdos1052FiveSourceBound.forty_one_and_one_hundred_one_dvd_of_125_dvd h125
  have hr41 := F.source_prime_mem (by decide : Nat.Prime 41) (by decide) h41
  have hr101 := F.source_prime_mem (by decide : Nat.Prime 101) (by decide) h101
  have hn41 := F.root_mem_nodes hr41
  have hn101 := F.root_mem_nodes hr101
  have h341 := F.child_prime_mem hn41 (by decide : Nat.Prime 3)
    (by decide) (by decide) (by decide)
  have h3101 := F.child_prime_mem hn101 (by decide : Nat.Prime 3)
    (by decide) (by decide) (by decide)
  have h := F.unique_parent hn41 hn101 h341 h3101
  norm_num at h

theorem five_source_exponent_le_two {a : ℕ} (F : BinarySource a) : F.c ≤ 2 := by
  by_contra h
  have hc : 3 ≤ F.c := by omega
  have hd : 125 ∣ 5^F.c := by
    change 5^3 ∣ 5^F.c
    exact pow_dvd_pow 5 hc
  apply F.not_125_dvd_source
  rw [F.source_eq]
  exact dvd_mul_of_dvd_left hd _

#print axioms not_125_dvd_source
#print axioms five_source_exponent_le_two

end Erdos1052Phase3.BinarySource

