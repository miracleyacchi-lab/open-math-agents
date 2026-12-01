/- SPDX-License-Identifier: Apache-2.0 -/
import RationalProductBound

/-!
# An explicit exponent bound directly from the unitary balance

This file derives `e ≤ a * 2^a` without assuming a source-forest decomposition.
The cardinality proof is adapted from the merged exact R3 reduction's
`support_card_le`; the source and author attribution are recorded in NOTICE.
This is a bound for e in terms of a, not an absolute bound for a.
-/

namespace Erdos1052ExactExponent

open scoped BigOperators

/-- Each simple odd prime consumes at least one unit of the two-adic budget.
Adapted from the upstream exact R3 reduction. -/
theorem support_card_le {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) : P.card ≤ a := by
  have heven : 2 ∣ 1+5^e := by
    have ho : Odd (5^e : ℕ) := (by decide : Odd (5 : ℕ)).pow
    obtain ⟨k, hk⟩ := ho
    omega
  have hprod : 2^P.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have ho := (hP p hp).1.odd_of_ne_two (hP p hp).2
    obtain ⟨k,hk⟩ := ho
    omega
  have hd : 2^(P.card+1) ∣ 2^(a+1) * (5^e * ∏ p ∈ P, p) := by
    have h := (mul_dvd_mul heven hprod).mul_left (2^a+1)
    rw [← mul_assoc, E, mul_assoc] at h
    simpa only [pow_succ, Nat.mul_comm 2 (2^P.card)] using h
  by_contra h
  have hl := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ P.card+1)).trans hd
  rw [pow_succ 2 (a+1)] at hl
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hl
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · have := Nat.prime_two.dvd_of_dvd_pow hf
    omega
  · obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2).symm

theorem square_linear_le_five {a : ℕ} (ha : 3 ≤ a) :
    (2*a+5)^2 ≤ 5^a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction d with
  | zero => norm_num
  | succ d ih =>
      have hstep : (2*(3+(d+1))+5)^2 ≤ 5*(2*(3+d)+5)^2 := by nlinarith
      calc
        (2*(3+(d+1))+5)^2 ≤ 5*(2*(3+d)+5)^2 := hstep
        _ ≤ 5*5^(3+d) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = 5^(3+(d+1)) := by rw [show 3+(d+1) = (3+d)+1 by omega, pow_succ]; ring

/-- A full exact-balance theorem, with no unproved forest inputs. -/
theorem five_exponent_le_binary {a e : ℕ} {P : Finset ℕ}
    (ha : 3 ≤ a) (he : 0 < e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p) : e ≤ a*2^a := by
  classical
  have hcard : P.card ≤ a := support_card_le (a := a) (e := e)
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
    (by simpa only [Nat.add_comm 1 (5^e)] using E)
  have two_dvd : 2 ∣ 2^a := dvd_pow_self 2 (by omega : a ≠ 0)
  have two_not_mem : 2^a ∉ P := by
    intro hp
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP _ hp).1).mp two_dvd
    exact (hP _ hp).2.1 hh.symm
  have five_not_mem : 5^e ∉ P := by
    intro hp
    have hd : 5 ∣ 5^e := dvd_pow_self 5 (by omega)
    have hh := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5)
      (hP _ hp).1).mp hd
    exact (hP _ hp).2.2 hh.symm
  have powers_ne : 2^a ≠ 5^e := by
    intro eq
    rw [eq] at two_dvd
    have h := Nat.prime_two.dvd_of_dvd_pow two_dvd
    omega
  have two_not_insert : 2^a ∉ insert (5^e) P := by simp [powers_ne, two_not_mem]
  let S := insert (2^a) (insert (5^e) P)
  have sc : S.card = P.card+2 := by
    simp only [S, Finset.card_insert_of_notMem two_not_insert,
      Finset.card_insert_of_notMem five_not_mem]
  have sp : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · positivity
    rcases Finset.mem_insert.mp hx with rfl | hx
    · positivity
    exact (hP x hx).1.pos
  have se : 5^e ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have balance : 1*(∏ x ∈ S, (x+1)) = 2*∏ x ∈ S, x := by
    simp only [S, one_mul, Finset.prod_insert two_not_insert,
      Finset.prod_insert five_not_mem]
    have h := E
    rw [pow_succ] at h
    nlinarith only [h]
  have bound := Erdos1052RationalProduct.component_bound (by decide : 0 < 1)
    (by decide : 1 < 2) sp balance se
  have coef : S.card*(1+1)+1 ≤ 2*a+5 := by omega
  have exponents : 2^(S.card-1) ≤ 2^(a+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have five_le : 5^e ≤ 5^(a*2^a) := by
    calc
      5^e ≤ (S.card*(1+1)+1)^(2^(S.card-1)) := bound
      _ ≤ (2*a+5)^(2^(S.card-1)) := Nat.pow_le_pow_left coef _
      _ ≤ (2*a+5)^(2^(a+1)) := Nat.pow_le_pow_right (by omega) exponents
      _ = ((2*a+5)^2)^(2^a) := by rw [← pow_mul, pow_succ]; congr 1; omega
      _ ≤ (5^a)^(2^a) := Nat.pow_le_pow_left (square_linear_le_five ha) _
      _ = 5^(a*2^a) := by rw [pow_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp five_le

#print axioms five_exponent_le_binary

end Erdos1052ExactExponent
