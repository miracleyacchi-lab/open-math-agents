/- SPDX-License-Identifier: Apache-2.0 -/
import BalanceCore
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Arithmetic restrictions on a complete source-chain intercept

The affine equation and full source equation are explicit hypotheses.
They do not imply a fixed finite prime support for the intercept.
-/

namespace Erdos1052Phase8.InterceptSourceArithmetic

theorem twice_intercept_lt_root {Q A z β : ℕ}
    (hz : 3 ≤ z) (hβ : β < A) (haff : Q+β = A*z) : 2*β < Q := by
  nlinarith

/-- A divisor of the intercept cannot be the prime chain root. -/
theorem intercept_prime_source_divisor_fixed {Q A z β D N ℓ : ℕ}
    (hQ : Q.Prime) (hℓ : ℓ.Prime) (hz : 3 ≤ z)
    (hβpos : 0 < β) (hβ : β < A) (haff : Q+β = A*z)
    (hsource : D*Q = N+1) (hdivβ : ℓ ∣ β) (hdivN : ℓ ∣ N+1) : ℓ ∣ D := by
  rw [← hsource] at hdivN
  rcases hℓ.dvd_mul.mp hdivN with hD | hroot
  · exact hD
  · have heq := (Nat.prime_dvd_prime_iff_eq hℓ hQ).mp hroot
    have hrootβ : Q ∣ β := by simpa [heq] using hdivβ
    have hle := Nat.le_of_dvd hβpos hrootβ
    have hlt := twice_intercept_lt_root hz hβ haff
    omega

theorem smooth_terminal_product_lt_twice_root {Q A W β : ℕ}
    (hW : 4 ≤ W) (hβ : β < A) (haff : Q+β = A*(W-1)) :
    A*W < 2*Q := by
  have hWsub : W-1+1 = W := Nat.sub_add_cancel (by omega)
  nlinarith

theorem full_quotient_lt_power {Q b e : ℕ} (he : b < e)
    (hsource : (5^b+1)*Q = 5^e+1) : Q < 5^(e-b) := by
  have heq : b+(e-b) = e := by omega
  have hpow : 5^e = 5^b*5^(e-b) := by rw [← pow_add, heq]
  have hk : 1 < 5^(e-b) := Nat.one_lt_pow (by omega) (by decide)
  rw [hpow] at hsource
  by_contra h
  have hle : 5^(e-b) ≤ Q := by omega
  nlinarith [Nat.mul_le_mul_left (5^b+1) hle]

/-- The component cannot supply all the source's five-adic budget.
This bounds a total component valuation by e-b-1, not by a constant. -/
theorem component_five_budget_strict {Q H T r u b e β : ℕ}
    (hr : 1 ≤ r) (hW : 4 ≤ 2^r*5^u)
    (hβ : β < 2^H*5^T)
    (haff : Q+β = (2^H*5^T)*(2^r*5^u-1))
    (he : b < e) (hsource : (5^b+1)*Q = 5^e+1) : T+u+b < e := by
  have hprod := smooth_terminal_product_lt_twice_root hW hβ haff
  have hid : (2^H*5^T)*(2^r*5^u) = 2^(H+r)*5^(T+u) := by
    simp only [pow_add]
    ring
  rw [hid] at hprod
  have htwo : 2 ≤ 2^(H+r) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ H+r by omega)
    simpa using h
  have hfive : 5^(T+u) < Q := by
    have hmul := Nat.mul_le_mul_right (5^(T+u)) htwo
    omega
  have hsrc := full_quotient_lt_power he hsource
  have hexp : T+u < e-b := (Nat.pow_lt_pow_iff_right (by decide : 1 < (5:ℕ))).mp
    (hfive.trans hsrc)
  omega

/-- Elementary valuation transfer without subtracting natural numbers:
adding a multiple of p^(T+1) cannot change exact p-order T. -/
theorem exact_power_divisibility_transfer {p T X Y v : ℕ} (hp : 0 < p)
    (hv : ¬ p ∣ v) (hY : p^(T+1) ∣ Y) (heq : X+Y = p^T*v) :
    p^T ∣ X ∧ ¬ p^(T+1) ∣ X := by
  have hsmallY : p^T ∣ Y := (pow_dvd_pow p (by omega : T ≤ T+1)).trans hY
  have hsum : p^T ∣ X+Y := by rw [heq]; exact dvd_mul_right _ _
  have hX : p^T ∣ X := by
    have := Nat.dvd_sub hsum hsmallY
    simpa using this
  refine ⟨hX, ?_⟩
  intro hlarge
  have hboth : p^(T+1) ∣ p^T*v := by rw [← heq]; exact dvd_add hlarge hY
  rw [pow_succ] at hboth
  exact hv ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp)).mp hboth)

theorem intercept_five_valuation_identity {Q H T z β b e : ℕ}
    (hb : 0 < b) (hT : T < e) (hz : ¬ 5 ∣ z)
    (haff : Q+β = (2^H*5^T)*z)
    (hsource : (5^b+1)*Q = 5^e+1) :
    ((5^b+1)*β+1).factorization 5 = T := by
  let D := 5^b+1
  have hp : Nat.Prime 5 := by decide
  have hD : ¬ 5 ∣ D := by
    have hd : 5 ∣ 5^b := dvd_pow_self 5 (by omega)
    intro h
    have h1 : 5 ∣ 1 := by
      have := Nat.dvd_sub h hd
      simp [D] at this
    exact hp.not_dvd_one h1
  have h2 : ¬ 5 ∣ 2^H := by
    intro h
    have := hp.dvd_of_dvd_pow h
    norm_num at this
  have hv : ¬ 5 ∣ D*2^H*z := by
    intro h
    rcases hp.dvd_mul.mp h with hleft | hright
    · rcases hp.dvd_mul.mp hleft with hleft | hright
      · exact hD hleft
      · exact h2 hright
    · exact hz hright
  have hY : 5^(T+1) ∣ 5^e := pow_dvd_pow 5 (by omega)
  have heq : (D*β+1)+5^e = 5^T*(D*2^H*z) := by
    have hmul := congrArg (fun x : ℕ => D*x) haff
    change D*Q = 5^e+1 at hsource
    nlinarith [hmul, hsource]
  obtain ⟨hdiv, hnot⟩ := exact_power_divisibility_transfer (by decide : 0 < (5:ℕ)) hv hY heq
  have hn : D*β+1 ≠ 0 := by omega
  have hlo := (hp.pow_dvd_iff_le_factorization hn).mp hdiv
  have hhi : (D*β+1).factorization 5 < T+1 := by
    by_contra h
    exact hnot ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
  change (D*β+1).factorization 5 = T
  omega

/-- After m multiplier-two steps and a pure dyadic reset 2^h, h>=2,
the remaining intercept enters with an even coefficient. -/
theorem first_reset_intercept_two_valuation {m h γ β : ℕ}
    (hh : 2 ≤ h) (hβ : β+1 = 2^m*(2+2^h*γ)) :
    (β+1).factorization 2 = m+1 := by
  have hpow : 2^(h-1)*2 = 2^h := by
    rw [← pow_succ]
    congr 1
    omega
  have heq : β+1 = 2^(m+1)*(1+2^(h-1)*γ) := by
    rw [hβ, pow_succ, ← hpow]
    ring
  have hdiv : 2 ∣ 2^(h-1)*γ :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : h-1 ≠ 0)) _
  have hnot : ¬ 2 ∣ 1+2^(h-1)*γ := by
    intro h
    have hbad := Nat.dvd_sub h hdiv
    norm_num at hbad
  rw [heq, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnot]

/-- A genuine exact-balance support, used only to delimit local claims.
Its exponent e=4 does not satisfy the target H2 cutoff e>=41. -/
def controlSupport : Finset ℕ := {3,7,11,13,19,37,79,109,157,313}

theorem control_exactData : Erdos1052Phase3.ExactData 18 4 controlSupport := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [controlSupport, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Erdos1052Phase3.Ordinary]
  · norm_num [Erdos1052Phase3.ExactBalance, controlSupport]

/-- The affine intercept may itself be an actual internal prime and
need not divide either complete source. -/
theorem actual_internal_intercept_control :
    109+1 = 10*11 ∧ 11+1 = 4*3 ∧ 3+1 = 4 ∧
    109+11 = 40*3 ∧ 11 ∈ controlSupport ∧
    ¬ 11 ∣ 2^18+1 ∧ ¬ 11 ∣ 5^4+1 := by
  norm_num [controlSupport]

#print axioms twice_intercept_lt_root
#print axioms intercept_prime_source_divisor_fixed
#print axioms component_five_budget_strict
#print axioms exact_power_divisibility_transfer
#print axioms intercept_five_valuation_identity
#print axioms first_reset_intercept_two_valuation
#print axioms control_exactData
#print axioms actual_internal_intercept_control

end Erdos1052Phase8.InterceptSourceArithmetic
