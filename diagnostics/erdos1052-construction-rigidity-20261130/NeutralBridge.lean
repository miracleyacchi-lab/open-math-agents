/- SPDX-License-Identifier: Apache-2.0 -/
import Rigidity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity

/-!
# From actual unitary-perfect balances to neutral extensions

The five exponent is fixed. No forest, retention, or neutral-balance hypothesis
is assumed: support inclusion is deduced from the two exact integer balances.
This file does not prove a uniform bound on either exponent.
-/

namespace Erdos1052Construction

open scoped BigOperators

def OrdinarySupport (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5

def ExactBalance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)) =
    2^(a+1)*5^e*(∏ p ∈ P, p)

/-- The literal neutral-extension interface of upstream PR #78561. -/
def Neutral (a b : ℕ) : Prop :=
  ∃ (R : ℕ) (T : Finset ℕ),
    (∀ p ∈ T, p.Prime ∧ p ≠ 2) ∧
    (2^a+1)*R = 2^b+1 ∧
    R*(∏ p ∈ T, (1+p)) = 2^(b-a)*(∏ p ∈ T, p)

theorem seed_dvd_of_odd_multiplier (a : ℕ) {m : ℕ} (hm : Odd m) :
    2^a+1 ∣ 2^(a*m)+1 := by
  simpa only [pow_mul, one_pow] using
    (Odd.nat_add_dvd_pow_add_pow (x := 2^a) (y := 1) hm)

/-- Cancellation is justified by the original balance and forced support
inclusion, not by an assumed independent extension forest. -/
theorem neutral_of_balance_of_seed_dvd {a b e : ℕ} {P Q : Finset ℕ}
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance a e P) (E2 : ExactBalance b e Q)
    (hseed : 2^a+1 ∣ 2^b+1) : Neutral a b := by
  have hsub : P ⊆ Q :=
    Erdos1052Rigidity.support_mono_of_seed_dvd hP hQ E1 E2 hseed
  have hab : a ≤ b := by
    have hs := Nat.le_of_dvd (by positivity : 0 < (2 : ℕ)^b+1) hseed
    exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp (by omega)
  obtain ⟨R, hR⟩ := hseed
  let T := Q \ P
  have hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have hpQ : p ∈ Q := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hQ p hpQ).1, (hQ p hpQ).2.1⟩
  have splitP : (∏ p ∈ T, p)*(∏ p ∈ P, p) = ∏ p ∈ Q, p :=
    Finset.prod_sdiff (f := fun p : ℕ => p) hsub
  have splitS : (∏ p ∈ T, (p+1))*(∏ p ∈ P, (p+1)) =
      ∏ p ∈ Q, (p+1) :=
    Finset.prod_sdiff (f := fun p : ℕ => p+1) hsub
  have hpow : 2^(b+1) = 2^(a+1)*2^(b-a) := by
    rw [← pow_add]
    congr 1
    omega
  let K := 2^(a+1)*5^e*(∏ p ∈ P, p)
  have hK : 0 < K := by
    have hp : 0 < ∏ p ∈ P, p :=
      Finset.prod_pos (fun p hp => (hP p hp).1.pos)
    dsimp [K]
    positivity
  have hcancel : K*(R*(∏ p ∈ T, (p+1))) =
      K*(2^(b-a)*(∏ p ∈ T, p)) := by
    calc
      K*(R*(∏ p ∈ T, (p+1))) =
          ((2^a+1)*(5^e+1)*(∏ p ∈ P, (p+1)))*
            (R*(∏ p ∈ T, (p+1))) := by rw [E1]
      _ = ((2^a+1)*R)*(5^e+1)*
          ((∏ p ∈ T, (p+1))*(∏ p ∈ P, (p+1))) := by ring
      _ = (2^b+1)*(5^e+1)*(∏ p ∈ Q, (p+1)) := by rw [← hR, splitS]
      _ = 2^(b+1)*5^e*(∏ p ∈ Q, p) := E2
      _ = (2^(a+1)*2^(b-a))*5^e*
          ((∏ p ∈ T, p)*(∏ p ∈ P, p)) := by rw [hpow, splitP]
      _ = K*(2^(b-a)*(∏ p ∈ T, p)) := by dsimp [K]; ring
  refine ⟨R, T, hT, hR.symm, ?_⟩
  simpa only [Nat.add_comm] using (Nat.mul_left_cancel hK hcancel)

theorem neutral_of_balance_of_odd_multiplier {a e m : ℕ} {P Q : Finset ℕ}
    (hP : OrdinarySupport P) (hQ : OrdinarySupport Q)
    (E1 : ExactBalance a e P) (E2 : ExactBalance (a*m) e Q)
    (hm : Odd m) : Neutral a (a*m) :=
  neutral_of_balance_of_seed_dvd hP hQ E1 E2
    (seed_dvd_of_odd_multiplier a hm)

#print axioms seed_dvd_of_odd_multiplier
#print axioms neutral_of_balance_of_seed_dvd
#print axioms neutral_of_balance_of_odd_multiplier

end Erdos1052Construction
