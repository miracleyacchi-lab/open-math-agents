/- SPDX-License-Identifier: Apache-2.0 -/
import NeutralBridge
import ExactBalanceExponentBound

/-!
# Explicit bounds from the full unitary balance

For positive exponents, the full balance and the ordinary prime support imply
an explicit bound on the represented integer in terms of its binary exponent.
They also bound the binary exponent in terms of the number of ordinary primes.
These results do not give an absolute bound for the binary exponent.

The two imported numerical bounds are unchanged from the preceding research
artifact; their source attribution is retained there and in the verification
manifest.  The present proofs use the exact balance, with no forest hypothesis.
-/

namespace Erdos1052Construction

open scoped BigOperators

private theorem exact_balance_component_data {a e : ℕ} {P : Finset ℕ}
    (ha : 1 ≤ a) (he : 1 ≤ e)
    (hP : OrdinarySupport P) (E : ExactBalance a e P) :
    ∃ S : Finset ℕ,
      S.card = P.card + 2 ∧
      (∀ x ∈ S, 0 < x) ∧
      1 * (∏ x ∈ S, (x + 1)) = 2 * (∏ x ∈ S, x) ∧
      (∏ x ∈ S, x) = 2^a * 5^e * (∏ p ∈ P, p) ∧
      2^a ∈ S := by
  classical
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
  have two_not_insert : 2^a ∉ insert (5^e) P := by
    simp [powers_ne, two_not_mem]
  let S := insert (2^a) (insert (5^e) P)
  have sc : S.card = P.card + 2 := by
    simp only [S, Finset.card_insert_of_notMem two_not_insert,
      Finset.card_insert_of_notMem five_not_mem]
  have sp : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · positivity
    rcases Finset.mem_insert.mp hx with rfl | hx
    · positivity
    exact (hP x hx).1.pos
  have balance : 1 * (∏ x ∈ S, (x + 1)) = 2 * (∏ x ∈ S, x) := by
    simp only [S, one_mul, Finset.prod_insert two_not_insert,
      Finset.prod_insert five_not_mem]
    have h := E
    unfold ExactBalance at h
    rw [pow_succ] at h
    nlinarith only [h]
  have value : (∏ x ∈ S, x) = 2^a * 5^e * (∏ p ∈ P, p) := by
    simp only [S, Finset.prod_insert two_not_insert,
      Finset.prod_insert five_not_mem, mul_assoc]
  exact ⟨S, sc, sp, balance, value, Finset.mem_insert_self _ _⟩

/-- The represented integer is explicitly bounded once the binary exponent is
bounded.  No restriction on the residue class of either exponent is needed. -/
theorem exact_balance_value_le {a e : ℕ} {P : Finset ℕ}
    (ha : 1 ≤ a) (he : 1 ≤ e)
    (hP : OrdinarySupport P) (E : ExactBalance a e P) :
    2^a * 5^e * (∏ p ∈ P, p) ≤ (2*a + 5)^((a + 2) * 2^(a + 1)) := by
  classical
  obtain ⟨S, sc, sp, balance, value, _⟩ :=
    exact_balance_component_data ha he hP E
  have hcard : P.card ≤ a := Erdos1052ExactExponent.support_card_le (a := a) (e := e)
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
    (by simpa only [ExactBalance, Nat.add_comm 1 (5^e)] using E)
  have pointwise : ∀ x ∈ S, x ≤ (2*a + 5)^(2^(a + 1)) := by
    intro x hx
    have bound := Erdos1052RationalProduct.component_bound
      (by decide : 0 < 1) (by decide : 1 < 2) sp balance hx
    have coef : S.card * (1 + 1) + 1 ≤ 2*a + 5 := by omega
    have exponents : 2^(S.card - 1) ≤ 2^(a + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact bound.trans ((Nat.pow_le_pow_left coef _).trans
      (Nat.pow_le_pow_right (by omega) exponents))
  calc
    2^a * 5^e * (∏ p ∈ P, p) = ∏ x ∈ S, x := value.symm
    _ ≤ ∏ _x ∈ S, (2*a + 5)^(2^(a + 1)) := Finset.prod_le_prod' pointwise
    _ = ((2*a + 5)^(2^(a + 1)))^S.card := Finset.prod_const _
    _ ≤ ((2*a + 5)^(2^(a + 1)))^(a + 2) :=
      Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)
    _ = (2*a + 5)^((a + 2) * 2^(a + 1)) := by
      rw [← pow_mul, Nat.mul_comm (2^(a + 1)) (a + 2)]

private theorem linear_card_bound_le_two_power (K : ℕ) :
    2*K + 5 ≤ 2^(K + 3) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [show K + 1 + 3 = (K + 3) + 1 by omega, pow_succ]
      nlinarith

/-- Unbounded binary exponents require unboundedly many ordinary prime factors.
This conclusion also uses the exact balance, not only local source conditions. -/
theorem binary_exponent_le_of_support_card_le {a e K : ℕ} {P : Finset ℕ}
    (ha : 1 ≤ a) (he : 1 ≤ e)
    (hP : OrdinarySupport P) (E : ExactBalance a e P)
    (hcard : P.card ≤ K) : a ≤ (K + 3) * 2^(K + 1) := by
  obtain ⟨S, sc, sp, balance, _, two_mem⟩ :=
    exact_balance_component_data ha he hP E
  have bound := Erdos1052RationalProduct.component_bound
    (by decide : 0 < 1) (by decide : 1 < 2) sp balance two_mem
  have coef : S.card * (1 + 1) + 1 ≤ 2*K + 5 := by omega
  have exponents : 2^(S.card - 1) ≤ 2^(K + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have pow_bound : 2^a ≤ 2^((K + 3) * 2^(K + 1)) := by
    calc
      2^a ≤ (S.card * (1 + 1) + 1)^(2^(S.card - 1)) := bound
      _ ≤ (2*K + 5)^(2^(S.card - 1)) := Nat.pow_le_pow_left coef _
      _ ≤ (2*K + 5)^(2^(K + 1)) :=
        Nat.pow_le_pow_right (by omega) exponents
      _ ≤ (2^(K + 3))^(2^(K + 1)) :=
        Nat.pow_le_pow_left (linear_card_bound_le_two_power K) _
      _ = 2^((K + 3) * 2^(K + 1)) := by rw [pow_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow_bound

/-- A uniform value bound for all solutions whose binary exponent is at most A. -/
theorem exact_balance_value_le_of_binary_exponent_le {a e A : ℕ} {P : Finset ℕ}
    (ha : 1 ≤ a) (he : 1 ≤ e)
    (hP : OrdinarySupport P) (E : ExactBalance a e P)
    (haA : a ≤ A) :
    2^a * 5^e * (∏ p ∈ P, p) ≤ (2*A + 5)^((A + 2) * 2^(A + 1)) := by
  calc
    2^a * 5^e * (∏ p ∈ P, p) ≤ (2*a + 5)^((a + 2) * 2^(a + 1)) :=
      exact_balance_value_le ha he hP E
    _ ≤ (2*A + 5)^((a + 2) * 2^(a + 1)) :=
      Nat.pow_le_pow_left (by omega) _
    _ ≤ (2*A + 5)^((A + 2) * 2^(A + 1)) :=
      Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Bounded binary exponents permit only finitely many represented integers.
Any additional conditions from the original reduction merely take a subset. -/
theorem finite_values_of_binary_exponent_le (A : ℕ) :
    Set.Finite {n : ℕ | ∃ a e : ℕ, ∃ P : Finset ℕ,
      1 ≤ a ∧ a ≤ A ∧ 1 ≤ e ∧ OrdinarySupport P ∧ ExactBalance a e P ∧
      n = 2^a * 5^e * (∏ p ∈ P, p)} := by
  apply (Set.finite_le_nat ((2*A + 5)^((A + 2) * 2^(A + 1)))).subset
  rintro n ⟨a, e, P, ha, haA, he, hP, E, rfl⟩
  exact exact_balance_value_le_of_binary_exponent_le ha he hP E haA

#print axioms exact_balance_value_le
#print axioms binary_exponent_le_of_support_card_le
#print axioms exact_balance_value_le_of_binary_exponent_le
#print axioms finite_values_of_binary_exponent_le

end Erdos1052Construction
