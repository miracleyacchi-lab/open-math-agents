/- SPDX-License-Identifier: Apache-2.0 -/
import Rigidity
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

/-!
# Rigidity at a fixed binary exponent

At a fixed binary exponent, two exact balances with nested ordinary-prime
supports coincide. This rules out increasing the five exponent by a proper
odd multiplier, since source divisibility forces support inclusion.
-/

namespace Erdos1052FiveExtension

open scoped BigOperators

/-- Every five-source successor is twice an odd integer. -/
theorem five_successor_twice_odd (e : ℕ) :
    ∃ t : ℕ, Odd t ∧ 5^e+1 = 2*t := by
  have h := (show (5 : ℕ) ≡ 1 [MOD 4] by decide).pow e
  have hm : 5^e % 4 = 1 := by
    simpa only [Nat.ModEq, one_pow, Nat.one_mod] using h
  have hd := Nat.mod_add_div (5^e) 4
  refine ⟨2*(5^e/4)+1, ?_, ?_⟩
  · exact ⟨5^e/4, by omega⟩
  · omega

private theorem odd_prod {P : Finset ℕ} (hP : ∀ p ∈ P, Odd p) :
    Odd (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hnot ih =>
    rw [Finset.prod_insert hnot]
    exact (hP p (Finset.mem_insert_self _ _)).mul
      (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq)))

/-- Cancel the unchanged binary component and old ordinary support.
No primality, graph, or valuation assumption is used in this identity. -/
theorem nested_five_cross_identity {a e f : ℕ} {P Q : Finset ℕ}
    (hsub : P ⊆ Q)
    (E1 : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (E2 : (2^a+1)*(5^f+1)*(∏ p ∈ Q, (p+1)) =
      2^(a+1)*5^f*∏ p ∈ Q, p) :
    (5^f+1)*5^e*(∏ p ∈ Q\P, (p+1)) =
      (5^e+1)*5^f*∏ p ∈ Q\P, p := by
  have splitP : (∏ p ∈ Q\P, p)*(∏ p ∈ P, p) = ∏ p ∈ Q, p :=
    Finset.prod_sdiff (f := fun p : ℕ => p) hsub
  have splitS : (∏ p ∈ Q\P, (p+1))*(∏ p ∈ P, (p+1)) =
      ∏ p ∈ Q, (p+1) :=
    Finset.prod_sdiff (f := fun p : ℕ => p+1) hsub
  let C := (2^a+1)*(∏ p ∈ P, (p+1))
  have hC : 0 < C := by
    exact Nat.mul_pos (Nat.succ_pos _) (Finset.prod_pos (by intros; omega))
  apply Nat.mul_left_cancel hC
  calc
    C*((5^f+1)*5^e*(∏ p ∈ Q\P, (p+1))) =
        5^e*((2^a+1)*(5^f+1)*∏ p ∈ Q, (p+1)) := by
      rw [← splitS]
      dsimp [C]
      ring
    _ = 5^e*(2^(a+1)*5^f*∏ p ∈ Q, p) := by rw [E2]
    _ = (2^(a+1)*5^e*∏ p ∈ P, p)*(5^f*∏ p ∈ Q\P, p) := by
      rw [← splitP]
      ring
    _ = ((2^a+1)*(5^e+1)*∏ p ∈ P, (p+1))*(5^f*∏ p ∈ Q\P, p) := by
      rw [E1]
    _ = C*((5^e+1)*5^f*∏ p ∈ Q\P, p) := by dsimp [C]; ring

/-- At a fixed binary exponent, nested odd supports cannot change at all.
This stronger form requires only that all support elements are odd. -/
theorem fixed_binary_nested_unique {a e f : ℕ} {P Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, Odd p) (hsub : P ⊆ Q)
    (E1 : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (E2 : (2^a+1)*(5^f+1)*(∏ p ∈ Q, (p+1)) =
      2^(a+1)*5^f*∏ p ∈ Q, p) :
    P = Q ∧ e = f := by
  have cross := nested_five_cross_identity hsub E1 E2
  have hTP : Odd (∏ p ∈ Q\P, p) :=
    odd_prod (fun p hp => hQ p (Finset.mem_sdiff.mp hp).1)
  have hfive : Odd (5 : ℕ) := by decide
  obtain ⟨u,hu,hue⟩ := five_successor_twice_odd e
  obtain ⟨v,hv,hvf⟩ := five_successor_twice_odd f
  have reduced : v*5^e*(∏ p ∈ Q\P, (p+1)) =
      u*5^f*∏ p ∈ Q\P, p := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    simpa only [hue, hvf, mul_assoc] using cross
  have oddNumerator : Odd (∏ p ∈ Q\P, (p+1)) := by
    have hright : Odd (u*5^f*∏ p ∈ Q\P, p) :=
      (hu.mul (hfive.pow : Odd (5^f))).mul hTP
    rw [← reduced] at hright
    exact Nat.Odd.of_mul_right hright
  have heq : P = Q := by
    apply Finset.Subset.antisymm hsub
    intro p hpQ
    by_contra hpP
    have hpT : p ∈ Q\P := Finset.mem_sdiff.mpr ⟨hpQ,hpP⟩
    have heven : Even (∏ p ∈ Q\P, (p+1)) := by
      apply even_iff_two_dvd.mpr
      exact (hQ p hpQ).add_one.two_dvd.trans
        (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hpT)
    exact (Nat.not_even_iff_odd.mpr oddNumerator) heven
  refine ⟨heq, ?_⟩
  rw [heq] at cross
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at cross
  have hpowers : (5 : ℕ)^e = 5^f := by nlinarith
  exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 5)).injective hpowers

/-- Complete-source divisibility cannot change the five exponent when the
binary exponent is fixed, because it forces nested ordinary support. -/
theorem fixed_binary_unique_of_five_source_dvd {a e f : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (E1 : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (E2 : (2^a+1)*(5^f+1)*(∏ p ∈ Q, (p+1)) =
      2^(a+1)*5^f*∏ p ∈ Q, p)
    (hseed : 5^e+1 ∣ 5^f+1) : P = Q ∧ e = f := by
  have hsub : P ⊆ Q := by
    apply Erdos1052Rigidity.support_mono_of_complete_source_dvd hP hQ E1 E2
    exact mul_dvd_mul_left (2^a+1) hseed
  exact fixed_binary_nested_unique
    (fun p hp => (hQ p hp).1.odd_of_ne_two (hQ p hp).2.1) hsub E1 E2

/-- No actual fixed-binary-exponent solution can be extended by multiplying
its positive five exponent by a proper odd multiplier. -/
theorem no_proper_odd_five_multiplier {a e m : ℕ} {P Q : Finset ℕ}
    (he : 0 < e) (hm : 1 < m) (hodd : Odd m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (E1 : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (E2 : (2^a+1)*(5^(e*m)+1)*(∏ p ∈ Q, (p+1)) =
      2^(a+1)*5^(e*m)*∏ p ∈ Q, p) : False := by
  have hseed : 5^e+1 ∣ 5^(e*m)+1 := by
    simpa only [pow_mul, one_pow] using
      (Odd.nat_add_dvd_pow_add_pow (x := 5^e) (y := 1) hodd)
  have heq := (fixed_binary_unique_of_five_source_dvd hP hQ E1 E2 hseed).2
  have hlt : e < e*m := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hm he
  omega

#print axioms five_successor_twice_odd
#print axioms nested_five_cross_identity
#print axioms fixed_binary_nested_unique
#print axioms fixed_binary_unique_of_five_source_dvd
#print axioms no_proper_odd_five_multiplier

end Erdos1052FiveExtension
