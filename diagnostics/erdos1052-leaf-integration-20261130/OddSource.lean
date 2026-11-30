/- SPDX-License-Identifier: Apache-2.0 -/
import BinarySource
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd binary source exponents

This file derives the odd-exponent obstruction from the complete source and
successor factorizations. Roots and leaves remain the actual finite forest
objects from `ForestCore`.
-/

open scoped BigOperators
open Erdos1052Forest

namespace Erdos1052Phase3
namespace BinarySource

theorem pow_mod_period (b m k n : ℕ) (hk : 1 < k) (hm : b^m % k = 1) :
    b^n % k = b^(n % m) % k := by
  have hpow : (b^m)^(n / m) % k = 1 := by
    rw [Nat.pow_mod, hm, one_pow, Nat.mod_eq_of_lt hk]
  have hn : n = n % m + m * (n / m) := (Nat.mod_add_div n m).symm
  conv_lhs => rw [hn, pow_add, pow_mul]
  rw [Nat.mul_mod, hpow]
  simp

theorem two_pow_mod_five (a : ℕ) : 2^a % 5 = 2^(a % 4) % 5 :=
  pow_mod_period 2 4 5 a (by decide) (by decide)

theorem two_pow_mod_three (a : ℕ) : 2^a % 3 = 2^(a % 2) % 3 :=
  pow_mod_period 2 2 3 a (by decide) (by decide)

theorem odd_mod_two {a : ℕ} (ha : Odd a) : a % 2 = 1 := by
  obtain ⟨k, hk⟩ := ha
  omega

theorem three_dvd_source_of_odd {a : ℕ} (ha : Odd a) : 3 ∣ 2^a+1 := by
  have h := two_pow_mod_three a
  rw [odd_mod_two ha] at h
  norm_num at h
  apply Nat.dvd_iff_mod_eq_zero.mpr
  simp [Nat.add_mod, h]

theorem five_not_dvd_source_of_odd {a : ℕ} (ha : Odd a) : ¬ 5 ∣ 2^a+1 := by
  have ha2 := odd_mod_two ha
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have h := two_pow_mod_five a
  rcases ha4 with ha4 | ha4 <;> rw [ha4] at h <;> norm_num at h
  all_goals
    simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]

theorem source_c_eq_zero_of_odd {a : ℕ} (F : BinarySource a) (ha : Odd a) :
    F.c = 0 := by
  by_contra hc
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc
  have h := congrArg (fun n : ℕ => n % 5) F.source_eq
  rw [hk, pow_succ] at h
  norm_num [Nat.mul_mod] at h
  exact five_not_dvd_source_of_odd ha (Nat.dvd_iff_mod_eq_zero.mpr h)

theorem three_root_of_odd {a : ℕ} (F : BinarySource a) (ha : Odd a) :
    3 ∈ F.roots :=
  F.source_prime_mem (by decide) (by decide) (three_dvd_source_of_odd ha)

theorem node_mod_three_of_three_root {a p : ℕ} (F : BinarySource a)
    (h3 : 3 ∈ F.roots) (hp : p ∈ F.nodes) (hp3 : p ≠ 3) : p % 3 = 1 := by
  have hzero : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h
    have he : 3 = p :=
      (Nat.prime_dvd_prime_iff_eq (by decide) (F.prime p hp)).mp hd
    exact hp3 he.symm
  have htwo : p % 3 ≠ 2 := by
    intro h
    have hd : 3 ∣ p+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hchild := F.child_prime_mem hp (by decide) (by decide) (by decide) hd
    exact F.toNatForest.root_not_child h3 hp hchild
  omega

theorem prod_mod_eq_one (S : Finset ℕ) (k : ℕ) (hk : 1 < k)
    (hS : ∀ p ∈ S, p % k = 1) : (∏ p ∈ S, p) % k = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.mod_eq_of_lt hk]
  | @insert p S hp ih =>
    have hp1 := hS p (Finset.mem_insert_self p S)
    have hS1 : ∀ q ∈ S, q % k = 1 :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Nat.mul_mod, hp1, ih hS1]
    simp [Nat.mod_eq_of_lt hk]

theorem children_product_mod_two {a p : ℕ} (F : BinarySource a)
    (hp : p ∈ F.nodes) : (∏ q ∈ F.children p, q) % 2 = 1 := by
  apply prod_mod_eq_one _ _ (by decide)
  intro q hq
  have hqn := F.children_mem hp hq
  exact (F.prime q hqn).eq_two_or_odd.resolve_left (F.ne_two q hqn)

theorem children_product_mod_three {a p : ℕ} (F : BinarySource a)
    (h3 : 3 ∈ F.roots) (hp : p ∈ F.nodes) :
    (∏ q ∈ F.children p, q) % 3 = 1 := by
  apply prod_mod_eq_one _ _ (by decide)
  intro q hq
  apply F.node_mod_three_of_three_root h3 (F.children_mem hp hq)
  intro heq
  subst q
  exact F.toNatForest.root_not_child h3 hp hq

theorem node_t_eq_zero_of_not_five_dvd {a p : ℕ} (F : BinarySource a)
    (hp : p ∈ F.nodes) (h5 : ¬ 5 ∣ p+1) : F.t p = 0 := by
  by_contra ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht
  have h := congrArg (fun n : ℕ => n % 5) (F.node_eq p hp)
  rw [hk, pow_succ] at h
  norm_num [Nat.mul_mod] at h
  exact h5 (Nat.dvd_iff_mod_eq_zero.mpr h)

theorem node_h_eq_two_of_mod_eight {a p : ℕ} (F : BinarySource a)
    (hp : p ∈ F.nodes) (ht : F.t p = 0) (h8 : (p+1) % 8 = 4) :
    F.h p = 2 := by
  have heq := F.node_eq p hp
  rw [ht, pow_zero, mul_one] at heq
  have hodd := F.children_product_mod_two hp
  have hpos := F.hpos p hp
  have hlt : F.h p < 3 := by
    by_contra! hge
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
    have h := congrArg (fun n : ℕ => n % 8) heq
    rw [hk, pow_add] at h
    norm_num [Nat.mul_mod] at h
    omega
  have hcases : F.h p = 1 ∨ F.h p = 2 := by omega
  rcases hcases with hh | hh
  · have h := congrArg (fun n : ℕ => n % 4) heq
    rw [hh] at h
    norm_num [Nat.mul_mod] at h
    omega
  · exact hh

theorem odd_source_partner_arithmetic {a q : ℕ} (ha : Odd a) (ha3 : 3 ≤ a)
    (hs : 2^a+1 = 3*q) : (q+1) % 8 = 4 ∧ ¬ 5 ∣ q+1 := by
  have hpow8 : 2^a % 8 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha3
    rw [hk, pow_add]
    norm_num [Nat.mul_mod]
  have hmod8 := congrArg (fun n : ℕ => n % 8) hs
  norm_num [Nat.add_mod, Nat.mul_mod, hpow8] at hmod8
  have h8 : (q+1) % 8 = 4 := by omega
  refine ⟨h8, ?_⟩
  have ha2 := odd_mod_two ha
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hpow5 := two_pow_mod_five a
  have hmod5 := congrArg (fun n : ℕ => n % 5) hs
  intro hd
  have hq5 := Nat.dvd_iff_mod_eq_zero.mp hd
  rcases ha4 with ha4 | ha4 <;> rw [ha4] at hpow5 <;> norm_num at hpow5
  all_goals
    norm_num [Nat.add_mod, Nat.mul_mod, hpow5] at hmod5
    omega

/-- An odd binary exponent in a complete ordinary successor forest with
at most two source roots must equal one. The proof uses source completeness
and the prohibition on reusing the source prime 3. -/
theorem odd_exponent_eq_one_of_roots_card_le_two {a : ℕ} (F : BinarySource a)
    (ha : Odd a) (hcard : F.roots.card ≤ 2) : a = 1 := by
  classical
  by_contra hne
  have ha2 := odd_mod_two ha
  have ha3 : 3 ≤ a := by omega
  have h3 := F.three_root_of_odd ha
  have hc := F.source_c_eq_zero_of_odd ha
  have hs : 2^a+1 = ∏ q ∈ F.roots, q := by
    simpa [hc] using F.source_eq
  have herase : (F.roots.erase 3).card ≤ 1 := by
    have h := Finset.card_erase_add_one h3
    omega
  have hnonempty : (F.roots.erase 3).Nonempty := by
    by_contra hn
    have he : F.roots.erase 3 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hprod := Finset.mul_prod_erase F.roots (fun q : ℕ => q) h3
    simp only [he, Finset.prod_empty, mul_one] at hprod
    have hpow : 2^a = 2^1 := by omega
    exact hne (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow)
  obtain ⟨q, hq⟩ := hnonempty
  have hq3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
  have hqr : q ∈ F.roots := (Finset.mem_erase.mp hq).2
  have hqn := F.root_mem_nodes hqr
  have hsingleton : F.roots.erase 3 = {q} := by
    ext p
    constructor
    · intro hp
      exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp herase) p hp q hq)
    · intro hp
      have he := Finset.mem_singleton.mp hp
      simpa [he] using hq
  have hprod : (∏ p ∈ F.roots, p) = 3*q := by
    rw [← Finset.mul_prod_erase F.roots (fun p : ℕ => p) h3, hsingleton]
    simp
  rw [hprod] at hs
  obtain ⟨hq8, hq5⟩ := odd_source_partner_arithmetic ha ha3 hs
  have ht := F.node_t_eq_zero_of_not_five_dvd hqn hq5
  have hh := F.node_h_eq_two_of_mod_eight hqn ht hq8
  have hmodq := F.node_mod_three_of_three_root h3 hqn hq3
  have hprod3 := F.children_product_mod_three h3 hqn
  have hnode := congrArg (fun n : ℕ => n % 3) (F.node_eq q hqn)
  rw [hh, ht] at hnode
  norm_num [Nat.mul_mod, hprod3] at hnode
  omega

theorem odd_exponent_eq_one_of_leaves_card_le_two {a : ℕ} (F : BinarySource a)
    (ha : Odd a) (hcard : F.leaves.card ≤ 2) : a = 1 :=
  F.odd_exponent_eq_one_of_roots_card_le_two ha
    (F.toNatForest.card_roots_le_card_leaves.trans hcard)

end BinarySource
end Erdos1052Phase3
