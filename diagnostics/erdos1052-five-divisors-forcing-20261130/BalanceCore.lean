/- SPDX-License-Identifier: Apache-2.0 -/
import BinarySource
import FiveSourceBound
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Erdos1052Forest

namespace Erdos1052Phase3

def Ordinary (p : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ p ≠ 5

def ExactBalance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
    2^(a+1)*5^e*(∏ p ∈ P, p)

structure ExactData (a e : ℕ) (P : Finset ℕ) : Prop where
  ordinary : ∀ p ∈ P, Ordinary p
  balance : ExactBalance a e P

def ordinaryFactors (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).erase 5

@[simp] theorem mem_ordinaryFactors {n q : ℕ} :
    q ∈ ordinaryFactors n ↔ Ordinary q ∧ q ∣ n ∧ n ≠ 0 := by
  simp only [ordinaryFactors, Finset.mem_erase, Nat.mem_primeFactors, Ordinary]
  tauto

theorem primeFactors_power_split {n : ℕ} (hn : n ≠ 0) :
    n = 2^(n.factorization 2)*5^(n.factorization 5)*
      ∏ q ∈ ordinaryFactors n, q^(n.factorization q) := by
  classical
  let f : ℕ → ℕ := fun q => q^(n.factorization q)
  have peel (S : Finset ℕ) (r : ℕ) (h : r ∉ S → f r = 1) :
      ∏ q ∈ S, f q = f r * ∏ q ∈ S.erase r, f q := by
    by_cases hr : r ∈ S
    · exact (Finset.mul_prod_erase S f hr).symm
    · simp [Finset.erase_eq_of_notMem hr, h hr]
  have h2 : 2 ∉ n.primeFactors → f 2 = 1 := by
    intro h
    have hd : ¬ 2 ∣ n := fun hdiv => h (Nat.prime_two.mem_primeFactors hdiv hn)
    simp [f, Nat.factorization_eq_zero_of_not_dvd hd]
  have h5 : 5 ∉ n.primeFactors.erase 2 → f 5 = 1 := by
    intro h
    have hd : ¬ 5 ∣ n := by
      intro hdiv
      exact h (Finset.mem_erase.mpr ⟨by decide,
        (show Nat.Prime 5 by decide).mem_primeFactors hdiv hn⟩)
    simp [f, Nat.factorization_eq_zero_of_not_dvd hd]
  calc
    n = ∏ q ∈ n.primeFactors, f q := Nat.prod_primeFactors_pow_factorization hn
    _ = f 2 * ∏ q ∈ n.primeFactors.erase 2, f q := peel _ 2 h2
    _ = f 2 * (f 5 * ∏ q ∈ ordinaryFactors n, f q) := by rw [peel _ 5 h5]; rfl
    _ = _ := by dsimp [f]; ring

theorem ordinary_factorization_eq_one {n q : ℕ} (hq : q ∈ ordinaryFactors n)
    (hsq : ¬ q^2 ∣ n) : n.factorization q = 1 := by
  obtain ⟨ho, hd, hn⟩ := mem_ordinaryFactors.mp hq
  have hl := (ho.1.dvd_iff_one_le_factorization hn).mp hd
  have hu : n.factorization q < 2 := by
    by_contra h
    exact hsq ((ho.1.pow_dvd_iff_le_factorization hn).mpr (by omega))
  omega

theorem ordinary_factorization_split {n : ℕ} (hn : n ≠ 0)
    (hsq : ∀ q, Ordinary q → ¬ q^2 ∣ n) :
    n = 2^(n.factorization 2)*5^(n.factorization 5)*
      ∏ q ∈ ordinaryFactors n, q := by
  calc
    n = 2^(n.factorization 2)*5^(n.factorization 5)*
      ∏ q ∈ ordinaryFactors n, q^(n.factorization q) := primeFactors_power_split hn
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      rw [ordinary_factorization_eq_one hq (hsq q (mem_ordinaryFactors.mp hq).1), pow_one]

namespace ExactData

variable {a e : ℕ} {P : Finset ℕ} (E : ExactData a e P)

def leftSide (_E : ExactData a e P) : ℕ := (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1))

include E

theorem prime_mem_of_dvd_left {q : ℕ} (hq : Ordinary q)
    (hd : q ∣ E.leftSide) : q ∈ P := by
  exact (Erdos1052FiveSourceBound.simple_prime
    (fun p hp => (E.ordinary p hp).1) hq.1 hq.2.1 hq.2.2
    (G := 1) (by simpa [leftSide, ExactBalance] using E.balance) hd).1

theorem not_sq_dvd_left {q : ℕ} (hq : Ordinary q) : ¬ q^2 ∣ E.leftSide := by
  intro hsq
  have hd : q ∣ E.leftSide := (show q ∣ q^2 from ⟨q, by ring⟩).trans hsq
  exact (Erdos1052FiveSourceBound.simple_prime
    (fun p hp => (E.ordinary p hp).1) hq.1 hq.2.1 hq.2.2
    (G := 1) (by simpa [leftSide, ExactBalance] using E.balance) hd).2 hsq

theorem twoSource_dvd_left : 2^a+1 ∣ E.leftSide :=
  dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem fiveSource_dvd_left : 5^e+1 ∣ E.leftSide :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem successor_dvd_left {p : ℕ} (hp : p ∈ P) : p+1 ∣ E.leftSide :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp) _

theorem source_mem {q : ℕ} (hq : Ordinary q) (hd : q ∣ 2^a+1) : q ∈ P :=
  E.prime_mem_of_dvd_left hq (hd.trans E.twoSource_dvd_left)

theorem five_source_mem {q : ℕ} (hq : Ordinary q) (hd : q ∣ 5^e+1) : q ∈ P :=
  E.prime_mem_of_dvd_left hq (hd.trans E.fiveSource_dvd_left)

theorem successor_mem {p q : ℕ} (hp : p ∈ P) (hq : Ordinary q)
    (hd : q ∣ p+1) : q ∈ P :=
  E.prime_mem_of_dvd_left hq (hd.trans (E.successor_dvd_left hp))

theorem ordinary_not_sq_source {q : ℕ} (hq : Ordinary q) : ¬ q^2 ∣ 2^a+1 :=
  fun h => E.not_sq_dvd_left hq (h.trans E.twoSource_dvd_left)

theorem ordinary_not_sq_successor {p q : ℕ} (hp : p ∈ P) (hq : Ordinary q) :
    ¬ q^2 ∣ p+1 :=
  fun h => E.not_sq_dvd_left hq (h.trans (E.successor_dvd_left hp))

theorem unique_parent {p r q : ℕ} (hp : p ∈ P) (hr : r ∈ P)
    (hq : Ordinary q) (hqp : q ∣ p+1) (hqr : q ∣ r+1) : p = r := by
  classical
  by_contra hne
  have hr' : r ∈ P.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hr⟩
  have hd := hqr.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hr')
  have hs : q^2 ∣ ∏ t ∈ P, (t+1) := by
    rw [← Finset.mul_prod_erase P (fun t : ℕ => t+1) hp, pow_two]
    exact mul_dvd_mul hqp hd
  exact E.not_sq_dvd_left hq (dvd_mul_of_dvd_right hs _)

theorem source_not_successor {p q : ℕ} (hp : p ∈ P)
    (hq : Ordinary q) (hqs : q ∣ 2^a+1) : ¬ q ∣ p+1 := by
  intro hqp
  have hd := hqp.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hp)
  apply E.not_sq_dvd_left hq
  dsimp [leftSide]
  rw [mul_assoc, pow_two]
  exact mul_dvd_mul hqs (dvd_mul_of_dvd_right hd _)

theorem sources_disjoint {q : ℕ} (hq : Ordinary q)
    (hqs : q ∣ 2^a+1) : ¬ q ∣ 5^e+1 := by
  intro hqf
  apply E.not_sq_dvd_left hq
  exact dvd_mul_of_dvd_left (by simpa [pow_two] using mul_dvd_mul hqs hqf) _

theorem child_lt {p q : ℕ} (hp : p ∈ P) (hq : Ordinary q)
    (hd : q ∣ p+1) : q < p := by
  have ho := (E.ordinary p hp).1.odd_of_ne_two (E.ordinary p hp).2.1
  have h2 : 2 ∣ p+1 := even_iff_two_dvd.mp ho.add_one
  have hboth : q*2 ∣ p+1 :=
    Nat.Prime.dvd_mul_of_dvd_ne hq.2.1 hq.1 Nat.prime_two hd h2
  have hle := Nat.le_of_dvd (by omega : 0 < p+1) hboth
  have hqge := hq.1.two_le
  omega

end ExactData
end Erdos1052Phase3
