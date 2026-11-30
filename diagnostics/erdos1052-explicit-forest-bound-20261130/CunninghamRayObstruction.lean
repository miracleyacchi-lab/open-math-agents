/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A multiplier-two upward ray cannot consist entirely of odd primes

Starting at q, the exact recurrence x_(j+1)+1 = 2*x_j gives
x_j = 2^j*(q-1)+1. Fermat's theorem makes the (q-1)-st later term
divisible by q; it is strictly larger than q and therefore composite.
No compactness or infinite-forest assertion is assumed in this file.
-/

namespace Erdos1052Phase5.CunninghamRay

theorem prime_dvd_later_ray_term {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    q ∣ 2^(q-1)*(q-1)+1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hferm : (2 : ZMod q)^(q-1) = 1 := ZMod.pow_card_sub_one_eq_one htwo
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one, hferm]
  simp

theorem lt_later_ray_term {q : ℕ} (hq : 2 ≤ q) :
    q < 2^(q-1)*(q-1)+1 := by
  have he : 1 ≤ q-1 := by omega
  have hpow : 2 ≤ 2^(q-1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he
  have hmul := Nat.mul_le_mul_right (q-1) hpow
  omega

theorem later_ray_term_not_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ Nat.Prime (2^(q-1)*(q-1)+1) := by
  intro hp
  have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (prime_dvd_later_ray_term hq hq2)
  exact (ne_of_lt (lt_later_ray_term hq.two_le)) heq

theorem multiplier_two_ray_closed_form {f : ℕ → ℕ}
    (hzero : 1 ≤ f 0) (hstep : ∀ n, f (n+1)+1 = 2*f n) (n : ℕ) :
    f n = 2^n*(f 0-1)+1 := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have hs := hstep n
    rw [ih] at hs
    rw [pow_succ]
    nlinarith

/-- The exact ray version used after a putative infinite forest has an
eventual multiplier-two tail. Only the explicit recurrence is needed. -/
theorem no_infinite_odd_prime_multiplier_two_ray {f : ℕ → ℕ}
    (hprime : ∀ n, (f n).Prime) (hodd : f 0 ≠ 2)
    (hstep : ∀ n, f (n+1)+1 = 2*f n) : False := by
  have hform := multiplier_two_ray_closed_form (hprime 0).one_lt.le hstep (f 0-1)
  apply later_ray_term_not_prime (hprime 0) hodd
  rw [← hform]
  exact hprime _

#print axioms prime_dvd_later_ray_term
#print axioms later_ray_term_not_prime
#print axioms no_infinite_odd_prime_multiplier_two_ray

end Erdos1052Phase5.CunninghamRay
