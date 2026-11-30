/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

private theorem not_dvd_prime_product {q : ℕ} {P : Finset ℕ}
    (hq : q.Prime) (hp : ∀ p ∈ P, p.Prime) (h : q ∉ P) :
    ¬ q ∣ ∏ p ∈ P, p := by
  intro hd
  obtain ⟨p, hmem, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact h ((Nat.prime_dvd_prime_iff_eq hq (hp p hmem)).mp hqp ▸ hmem)

/-- Any ordinary prime divisor of a factor on the left is a member of `P`,
and it occurs at most once in that factor. -/
theorem simple_prime {a e F G q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (E : F * G = 2^(a+1)*5^e*∏ p ∈ P, p) (hd : q ∣ F) :
    q ∈ P ∧ ¬ q^2 ∣ F := by
  have hblock : ¬ q ∣ 2^(a+1)*5^e := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow h))
    · exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
        (hq.dvd_of_dvd_pow h))
  have hmem : q ∈ P := by
    by_contra hn
    have hr : q ∣ F * G := hd.mul_right _
    rw [E] at hr
    exact (hq.dvd_mul.mp hr).elim hblock (not_dvd_prime_product hq hP hn)
  refine ⟨hmem, ?_⟩
  intro hsq
  have hr := hsq.mul_right G
  rw [E, pow_two, ← Finset.mul_prod_erase P (fun t => t) hmem,
    mul_left_comm] at hr
  have hd' := Nat.dvd_of_mul_dvd_mul_left hq.pos hr
  exact (hq.dvd_mul.mp hd').elim hblock (not_dvd_prime_product hq
    (fun p ht => hP p (Finset.mem_of_mem_erase ht)) (Finset.notMem_erase _ _))

/-- The whole left side cannot contain two factors of three. -/
theorem no_nine {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) :
    ¬ 9 ∣ (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
  intro hn
  have hd := (show 3 ∣ 9 by decide).trans hn
  exact (simple_prime hP Nat.prime_three (by decide) (by decide)
    (by simpa only [mul_one] using E : _ * 1 = _) hd).2 hn

/-- Two distinct members congruent to two modulo three would each supply
three, contradicting its single occurrence on the right. -/
theorem no_pair_bad {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {r s : ℕ} (hr : r ∈ P) (hs : s ∈ P) (hne : s ≠ r)
    (hmr : r % 3 = 2) (hms : s % 3 = 2) : False := by
  have hr3 : 3 ∣ r+1 := by omega
  have hs3 : 3 ∣ s+1 := by omega
  have hse : s ∈ P.erase r := Finset.mem_erase.mpr ⟨hne, hs⟩
  have hd := hs3.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hse)
  apply no_nine hP E
  apply Dvd.dvd.mul_left
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p+1) hr]
  exact mul_dvd_mul hr3 hd

/-- The two explicit source divisors 41 and 101 are incompatible with the
unitary-divisor identity. No bound on the size of `P` is used. -/
theorem source_41_101_collision {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (h41 : 41 ∣ 2^a+1) (h101 : 101 ∣ 2^a+1) : False := by
  have E' : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [Nat.add_comm (5^e) 1] using E
  have h41P : 41 ∈ P :=
    (simple_prime hP (by decide : Nat.Prime 41) (by decide) (by decide)
      (G := (1+5^e)*(∏ p ∈ P, (p+1)))
      (by simpa only [mul_assoc] using E') h41).1
  have h101P : 101 ∈ P :=
    (simple_prime hP (by decide : Nat.Prime 101) (by decide) (by decide)
      (G := (1+5^e)*(∏ p ∈ P, (p+1)))
      (by simpa only [mul_assoc] using E') h101).1
  exact no_pair_bad hP E' h41P h101P (by decide) (by decide) (by decide)

/-- Nondivisibility by 125 is the factorization-exponent bound at five. -/
theorem factorization_five_le_two_of_not_dvd {n : ℕ}
    (hn : n ≠ 0) (hnot : ¬ 125 ∣ n) : n.factorization 5 ≤ 2 := by
  by_contra h
  have hle : 3 ≤ n.factorization 5 := by omega
  have hdiv : 5^3 ∣ n :=
    ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn).mpr hle
  exact hnot (by simpa using hdiv)

/-- The equivalent `padicValNat` statement in the repository's notation. -/
theorem padicValNat_five_le_two_of_not_dvd {n : ℕ}
    (hn : n ≠ 0) (hnot : ¬ 125 ∣ n) : padicValNat 5 n ≤ 2 := by
  simpa only [Nat.factorization_def n (by decide : Nat.Prime 5)] using
    factorization_five_le_two_of_not_dvd hn hnot

/-- The unitary-divisor balance forbids a third factor of five in the source. -/
theorem not_dvd_125_of_balance {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hbalance : (2 ^ a + 1) * (5 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    ¬ 125 ∣ 2 ^ a + 1 := by
  intro h125
  obtain ⟨h41, h101⟩ := forty_one_and_one_hundred_one_dvd_of_125_dvd h125
  exact source_41_101_collision hP hbalance h41 h101

/-- The source exponent at five is at most two, in factorization notation. -/
theorem source_factorization_five_le_two {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hbalance : (2 ^ a + 1) * (5 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    (2 ^ a + 1).factorization 5 ≤ 2 := by
  exact factorization_five_le_two_of_not_dvd (Nat.succ_ne_zero _)
    (not_dvd_125_of_balance hP hbalance)

/-- The absolute upper bound on the five-adic valuation of the source. -/
theorem source_padicValNat_five_le_two {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hbalance : (2 ^ a + 1) * (5 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    padicValNat 5 (2 ^ a + 1) ≤ 2 := by
  exact padicValNat_five_le_two_of_not_dvd (Nat.succ_ne_zero _)
    (not_dvd_125_of_balance hP hbalance)

/-- The bound with the original unitary-perfect hypotheses.
The stronger preceding theorem does not need the exclusions or positivity. -/
theorem unitary_balance_source_bound {a e : ℕ} {P : Finset ℕ}
    (_ha : 1 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (hbalance : (2 ^ a + 1) * (5 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    padicValNat 5 (2 ^ a + 1) ≤ 2 := by
  exact source_padicValNat_five_le_two (fun p hp => (hP p hp).1) hbalance

end Erdos1052FiveSourceBound

