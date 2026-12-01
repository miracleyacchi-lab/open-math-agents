/- SPDX-License-Identifier: Apache-2.0 -/
import CunninghamRayObstruction

/-!
# Explicit length and height bounds for finite pure prime segments

All recurrence and primality hypotheses are restricted to the finite
segment 0,...,m. No extension to an infinite prime ray is assumed.
These are the arithmetic endpoint bounds used in the finite cutoff
recurrence for bounded structural complexity.
-/

namespace Erdos1052Phase6.FiniteCunningham

open Erdos1052Phase5.CunninghamRay

theorem finite_multiplier_two_closed_form {f : ℕ → ℕ} {m : ℕ}
    (hzero : 1 ≤ f 0)
    (hstep : ∀ i < m, f (i+1)+1 = 2*f i) :
    ∀ i ≤ m, f i = 2^i*(f 0-1)+1 := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [pow_zero, one_mul]
    exact (Nat.sub_add_cancel hzero).symm
  | succ i ih =>
    intro him
    have hprev := ih (by omega)
    have hs := hstep i (by omega)
    rw [hprev] at hs
    rw [pow_succ]
    nlinarith

/-- The (q-1)-st later term is already composite, so a finite all-prime
segment beginning at an odd prime q cannot contain that index. -/
theorem finite_prime_segment_length_lt {f : ℕ → ℕ} {m : ℕ}
    (hprime : ∀ i ≤ m, (f i).Prime) (hodd : f 0 ≠ 2)
    (hstep : ∀ i < m, f (i+1)+1 = 2*f i) :
    m < f 0-1 := by
  by_contra h
  have hind : f 0-1 ≤ m := by omega
  have hform := finite_multiplier_two_closed_form
    (hprime 0 (Nat.zero_le m)).one_lt.le hstep (f 0-1) hind
  apply later_ray_term_not_prime (hprime 0 (Nat.zero_le m)) hodd
  rw [← hform]
  exact hprime _ hind

theorem finite_prime_segment_length_le {f : ℕ → ℕ} {m : ℕ}
    (hprime : ∀ i ≤ m, (f i).Prime) (hodd : f 0 ≠ 2)
    (hstep : ∀ i < m, f (i+1)+1 = 2*f i) :
    m ≤ f 0-2 := by
  have hlt := finite_prime_segment_length_lt hprime hodd hstep
  omega

/-- A finite pure prime segment starting at q <= H ends below H*2^H.
No bound on its length or endpoint is supplied as a separate hypothesis. -/
theorem finite_prime_segment_endpoint_le {f : ℕ → ℕ} {m H : ℕ}
    (hprime : ∀ i ≤ m, (f i).Prime) (hodd : f 0 ≠ 2)
    (hstep : ∀ i < m, f (i+1)+1 = 2*f i) (hstart : f 0 ≤ H) :
    f m ≤ H*2^H := by
  have hq : 1 ≤ f 0 := (hprime 0 (Nat.zero_le m)).one_lt.le
  have hH : 1 ≤ H := hq.trans hstart
  have hlen := finite_prime_segment_length_le hprime hodd hstep
  have hmH : m ≤ H := by omega
  have hform := finite_multiplier_two_closed_form hq hstep m le_rfl
  have hpow : 2^m ≤ 2^H := Nat.pow_le_pow_right (by decide) hmH
  have hsub : f 0-1 ≤ H-1 := Nat.sub_le_sub_right hstart 1
  have hmul := Nat.mul_le_mul hpow hsub
  have hone : 1 ≤ 2^H := Nat.one_le_pow _ _ (by decide)
  have hcap : 2^H*(H-1)+1 ≤ H*2^H := by
    calc
      2^H*(H-1)+1 ≤ 2^H*(H-1)+2^H := Nat.add_le_add_left hone _
      _ = 2^H*((H-1)+1) := by ring
      _ = H*2^H := by rw [Nat.sub_add_cancel hH, Nat.mul_comm]
  rw [hform]
  exact (Nat.add_le_add_right hmul 1).trans hcap

#print axioms finite_multiplier_two_closed_form
#print axioms finite_prime_segment_length_le
#print axioms finite_prime_segment_endpoint_le

end Erdos1052Phase6.FiniteCunningham
