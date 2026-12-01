import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Only the odd-prime values of d, together with d=2, are needed
for the first-axis coverage problem. This is not yet a geometric theorem. -/

namespace OMA.GridPrimeReduction

theorem first_axis_cases (a : ℕ) (ha : 5 ≤ a) :
    (∃ t : ℕ, a = 6+4*t) ∨
    (∃ p t : ℕ, p.Prime ∧ 3 ≤ p ∧ a = p+2+p*t) := by
  let n := a-2
  have hn : 3 ≤ n := by dsimp [n]; omega
  have han : a = n+2 := by dsimp [n]; omega
  by_cases h4 : n%4=0
  · left
    exact ⟨n/4-1,by omega⟩
  · right
    let m := if n%2=0 then n/2 else n
    have hm : 1 < m := by dsimp [m]; split <;> omega
    have hmo : m%2=1 := by dsimp [m]; split <;> omega
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hp₂ : p ≠ 2 := by
      intro h
      subst p
      obtain ⟨j,hj⟩ := hpd
      omega
    have hp₃ : 3 ≤ p := by have := hp.two_le; omega
    have hmdiv : m ∣ n := by
      dsimp [m]
      split
      · exact ⟨2,by omega⟩
      · exact dvd_refl n
    obtain ⟨k,hk⟩ := dvd_trans hpd hmdiv
    cases k with
    | zero => simp at hk; omega
    | succ t =>
      refine ⟨p,t,hp,hp₃,?_⟩
      rw [Nat.mul_succ] at hk
      omega

/-- A prime p≥3 is odd, so we may write it as d=2s+1.
With g₀=d+h, a₀=d+2 and h=(d²−1)/2, one base and one
reusable increment prove the optimal dimension count along a≡2 mod d. -/
theorem odd_progression_balance (s t : ℕ) :
    let d := 2*s+1
    let h := 2*s*(s+1)
    let a := d+2+d*t
    let g := d+h*(t+1)
    a+2*d*g = a*d*d+2 := by
  dsimp only
  ring

/-- A predicate expressing existence of one exact grid-square seed
for each first-axis dimension. This theorem is only the arithmetic
covering implication; the prime-family local rank obligations remain. -/
theorem all_first_axes_from_prime_families (P : ℕ → Prop)
    (h₂ : ∀ t : ℕ, P (6+4*t))
    (hp : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ t : ℕ, P (p+2+p*t)) :
    ∀ a : ℕ, 5 ≤ a → P a := by
  intro a ha
  rcases first_axis_cases a ha with ⟨t,ht⟩ | ⟨p,t,hp',hge,ht⟩
  · rw [ht]
    exact h₂ t
  · rw [ht]
    exact hp p hp' hge t

#print axioms first_axis_cases
#print axioms odd_progression_balance
#print axioms all_first_axes_from_prime_families

end OMA.GridPrimeReduction
