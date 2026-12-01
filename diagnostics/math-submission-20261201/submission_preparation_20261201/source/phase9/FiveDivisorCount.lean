/- SPDX-License-Identifier: Apache-2.0 -/
import CyclotomicPackets
import ExactFiveForest
import Mathlib.Data.Fintype.Card

/-!
# Every divisor of an odd exponent factor supplies a separate ordinary root

The packet product and its lower bounds are proved in CyclotomicPackets.
An ordinary prime is chosen from each packet. Exact source squarefreeness
makes these choices injective, giving an actual source-root count and then
an actual leaf count. The result holds for every positive multiplier b in
e = b*v, and hence for b = 2^s without a restriction on s.
-/

open scoped BigOperators
open Erdos1052Phase3

namespace Erdos1052Phase4

theorem exists_ordinary_prime_of_large_not_four_not_five {N : ℕ}
    (hN : 2 < N) (h4 : ¬ 4 ∣ N) (h5 : ¬ 5 ∣ N) :
    ∃ q, Ordinary q ∧ q ∣ N := by
  by_cases h2 : 2 ∣ N
  · obtain ⟨m, rfl⟩ := h2
    have hm : m ≠ 1 := by omega
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm
    have hqN : q ∣ 2*m := dvd_mul_of_dvd_right hqm 2
    refine ⟨q, ⟨hq, ?_, ?_⟩, hqN⟩
    · intro heq
      subst q
      exact h4 (by simpa using mul_dvd_mul (dvd_refl 2) hqm)
    · intro heq
      subst q
      exact h5 hqN
  · obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    refine ⟨q, ⟨hq, ?_, ?_⟩, hqN⟩
    · intro heq
      subst q
      exact h2 hqN
    · intro heq
      subst q
      exact h5 hqN

/-- Distinct factors in a complete packet product provide distinct
ordinary primes whenever the source has no repeated ordinary prime. -/
theorem card_le_ordinaryFactors_of_packets {S : Finset ℕ} {f : ℕ → ℕ} {N : ℕ}
    (hprod : (∏ d ∈ S, f d) = N) (hsize : ∀ d ∈ S, 2 < f d)
    (h4 : ¬ 4 ∣ N) (h5 : ¬ 5 ∣ N)
    (hsq : ∀ q, Ordinary q → ¬ q^2 ∣ N) :
    S.card ≤ (ordinaryFactors N).card := by
  classical
  have hN0 : N ≠ 0 := by
    intro hzero
    apply h4
    rw [hzero]
    exact dvd_zero 4
  have hdvd (d : ℕ) (hd : d ∈ S) : f d ∣ N := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem f hd
  have hprime (d : S) : ∃ q, Ordinary q ∧ q ∣ f d :=
    exists_ordinary_prime_of_large_not_four_not_five (hsize d d.property)
      (fun h => h4 (h.trans (hdvd d d.property)))
      (fun h => h5 (h.trans (hdvd d d.property)))
  let pick (d : S) : ℕ := Classical.choose (hprime d)
  have hpick (d : S) : Ordinary (pick d) ∧ pick d ∣ f d :=
    Classical.choose_spec (hprime d)
  let g : S → ordinaryFactors N := fun d =>
    ⟨pick d, mem_ordinaryFactors.mpr
      ⟨(hpick d).1, (hpick d).2.trans (hdvd d d.property), hN0⟩⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hqeq : pick i = pick j := congrArg Subtype.val hij
    have hj : j.val ∈ S.erase i.val := Finset.mem_erase.mpr ⟨Ne.symm hne, j.property⟩
    have hqj : pick i ∣ f j := by simpa only [hqeq] using (hpick j).2
    have hrest : pick i ∣ ∏ d ∈ S.erase i.val, f d :=
      hqj.trans (Finset.dvd_prod_of_mem f hj)
    have htwice : (pick i)^2 ∣ ∏ d ∈ S, f d := by
      rw [← Finset.mul_prod_erase S f i.property, pow_two]
      exact mul_dvd_mul (hpick i).2 hrest
    rw [hprod] at htwice
    exact hsq (pick i) (hpick i).1 htwice
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

theorem four_not_dvd_five_source (e : ℕ) : ¬ 4 ∣ 5^e+1 := by
  have hmod : (5^e+1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  intro hd
  have hzero := Nat.dvd_iff_mod_eq_zero.mp hd
  omega

theorem five_not_dvd_five_source (e : ℕ) : ¬ 5 ∣ 5^e+1 := by
  intro hd
  have h := ((show Nat.Prime 5 by decide).dvd_iff_one_le_factorization
    (Nat.succ_ne_zero (5^e))).mp hd
  rw [ExactData.five_source_factorization_five_eq_zero e] at h
  omega

end Erdos1052Phase4

namespace Erdos1052Phase3.ExactData

open Erdos1052Phase4

variable {a e b v : ℕ} {P : Finset ℕ}

/-- Every divisor of an odd positive factor of e gives a different actual
five-source root. No root-count or packet-positivity premise is assumed. -/
theorem odd_divisor_count_le_five_roots (E : ExactData a e P)
    (hb : 0 < b) (hv : Odd v) (he : e = b*v) :
    v.divisors.card ≤ E.fiveForest.roots.card := by
  have hB : 5 ≤ 5^b := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) hb
  have hB1 : 1 < 5^b := by omega
  have hprod : (∏ d ∈ v.divisors, cyclotomicPacket (5^b) d) = 5^e+1 := by
    rw [cyclotomicPacket_product hB1 hv, he, pow_mul]
  have hsize : ∀ d ∈ v.divisors, 2 < cyclotomicPacket (5^b) d := by
    intro d hd
    have h := base_le_cyclotomicPacket hB1 (Nat.pos_of_mem_divisors hd)
    omega
  rw [E.fiveForest_roots]
  exact card_le_ordinaryFactors_of_packets hprod hsize
    (four_not_dvd_five_source e) (five_not_dvd_five_source e)
    (fun q hq => E.ordinary_not_sq_five_source hq)

theorem odd_divisor_count_le_five_leaves (E : ExactData a e P)
    (hb : 0 < b) (hv : Odd v) (he : e = b*v) : v.divisors.card ≤ E.L5 :=
  (E.odd_divisor_count_le_five_roots hb hv he).trans E.fiveForest.card_roots_le_card_leaves

/-- Specialization to the odd part of e. This holds for every s, including
the requested H2 range s = 0, 1, 2. -/
theorem odd_part_divisor_count_le_five_roots (E : ExactData a e P)
    {s : ℕ} (hv : Odd v) (he : e = 2^s*v) :
    v.divisors.card ≤ E.fiveForest.roots.card :=
  E.odd_divisor_count_le_five_roots (Nat.two_pow_pos s) hv he

theorem odd_part_divisor_count_le_five_leaves (E : ExactData a e P)
    {s : ℕ} (hv : Odd v) (he : e = 2^s*v) : v.divisors.card ≤ E.L5 :=
  E.odd_divisor_count_le_five_leaves (Nat.two_pow_pos s) hv he

theorem three_add_odd_part_divisor_count_le_total_leaves (E : ExactData a e P)
    (ha : 0 < a) (he2 : 2 ≤ e) (h8 : ¬ 8 ∣ e)
    {s : ℕ} (hv : Odd v) (he : e = 2^s*v) :
    3 + v.divisors.card ≤ E.Ltotal := by
  have htwo := E.three_le_binary_leaves ha he2 h8
  have hfive := E.odd_part_divisor_count_le_five_leaves hv he
  rw [E.total_leaves_eq_binary_add_five]
  omega

#print axioms odd_divisor_count_le_five_roots
#print axioms odd_part_divisor_count_le_five_roots
#print axioms odd_part_divisor_count_le_five_leaves
#print axioms three_add_odd_part_divisor_count_le_total_leaves

end Erdos1052Phase3.ExactData
