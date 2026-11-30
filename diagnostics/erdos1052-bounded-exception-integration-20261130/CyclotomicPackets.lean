/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complete cyclotomic packets for an odd power plus one

The product formula is derived by multiplying the expansion identity at
the prime 2 and cancelling the nonzero minus-source. Packet size follows
from Mathlib's proved cyclotomic evaluation bound.
-/

open scoped BigOperators
open Polynomial

namespace Erdos1052Phase4

noncomputable def cyclotomicPacket (B d : ℕ) : ℕ :=
  ((Polynomial.cyclotomic (d*2) ℤ).eval (B : ℤ)).natAbs

theorem eval_prod_cyclotomic_divisors {v : ℕ} (hv : 0 < v) (x : ℤ) :
    (∏ d ∈ v.divisors, (Polynomial.cyclotomic d ℤ).eval x) = x^v-1 := by
  have h := congrArg (Polynomial.eval x)
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hv ℤ)
  simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] using h

theorem eval_double_cyclotomic_product {B v : ℕ} (hB : 1 < B) (hv : Odd v) :
    (∏ d ∈ v.divisors, (Polynomial.cyclotomic (d*2) ℤ).eval (B : ℤ)) =
      (B : ℤ)^v+1 := by
  have hvpos : 0 < v := hv.pos
  have hexpand (d : ℕ) (hd : d ∈ v.divisors) :
      (Polynomial.cyclotomic d ℤ).eval ((B : ℤ)^2) =
        (Polynomial.cyclotomic (d*2) ℤ).eval (B : ℤ) *
          (Polynomial.cyclotomic d ℤ).eval (B : ℤ) := by
    have hd2 : ¬ 2 ∣ d := fun h => hv.not_two_dvd_nat
      (h.trans (Nat.dvd_of_mem_divisors hd))
    have h := congrArg (Polynomial.eval (B : ℤ))
      (Polynomial.cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hd2 ℤ)
    simpa only [Polynomial.expand_eval, Polynomial.eval_mul] using h
  have hprod :
      (∏ d ∈ v.divisors, (Polynomial.cyclotomic (d*2) ℤ).eval (B : ℤ)) *
        ((B : ℤ)^v-1) = ((B : ℤ)^2)^v-1 := by
    calc
      _ = (∏ d ∈ v.divisors, (Polynomial.cyclotomic (d*2) ℤ).eval (B : ℤ)) *
          (∏ d ∈ v.divisors, (Polynomial.cyclotomic d ℤ).eval (B : ℤ)) := by
        rw [eval_prod_cyclotomic_divisors hvpos]
      _ = ∏ d ∈ v.divisors, (Polynomial.cyclotomic d ℤ).eval ((B : ℤ)^2) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro d hd
        exact (hexpand d hd).symm
      _ = _ := eval_prod_cyclotomic_divisors hvpos _
  have hne : (B : ℤ)^v-1 ≠ 0 := by
    have hpow : B ≤ B^v := Nat.le_self_pow hvpos.ne' B
    have hpow' : (B : ℤ) ≤ (B : ℤ)^v := by exact_mod_cast hpow
    have hB' : (1 : ℤ) < B := by exact_mod_cast hB
    omega
  apply mul_right_cancel₀ hne
  rw [hprod]
  rw [← pow_mul, Nat.mul_comm 2 v, pow_mul]
  ring

theorem cyclotomicPacket_product {B v : ℕ} (hB : 1 < B) (hv : Odd v) :
    (∏ d ∈ v.divisors, cyclotomicPacket B d) = B^v+1 := by
  calc
    _ = (∏ d ∈ v.divisors,
        (Polynomial.cyclotomic (d*2) ℤ).eval (B : ℤ)).natAbs := by
      exact (map_prod Int.natAbsHom
        (fun d => (Polynomial.cyclotomic (d*2) ℤ).eval (B : ℤ)) v.divisors).symm
    _ = ((B : ℤ)^v+1).natAbs := by rw [eval_double_cyclotomic_product hB hv]
    _ = B^v+1 := by
      have hcast : (B : ℤ)^v+1 = ((B^v+1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, Int.natAbs_natCast]

theorem base_le_cyclotomicPacket {B d : ℕ} (hB : 1 < B) (hd : 0 < d) :
    B ≤ cyclotomicPacket B d := by
  have hindex : 1 < d*2 := by omega
  have h := Polynomial.sub_one_lt_natAbs_cyclotomic_eval
    (n := d*2) (q := B) hindex (by omega)
  change B-1 < cyclotomicPacket B d at h
  omega

theorem cyclotomicPacket_dvd_source {B v d : ℕ} (hB : 1 < B) (hv : Odd v)
    (hd : d ∈ v.divisors) : cyclotomicPacket B d ∣ B^v+1 := by
  rw [← cyclotomicPacket_product hB hv]
  exact Finset.dvd_prod_of_mem (cyclotomicPacket B) hd

#print axioms cyclotomicPacket_product
#print axioms base_le_cyclotomicPacket

end Erdos1052Phase4
