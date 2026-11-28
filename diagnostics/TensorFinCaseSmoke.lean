import Mathlib

/-! Smoke test for the Fin 7 case split used in the full tensor certificate. -/

namespace OMA.TensorFinCaseSmoke

theorem fin7_cases (P : Fin 7 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (i : Fin 7) : P i := by
  have hi_cases :
      i = (0 : Fin 7) ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
      i = 4 ∨ i = 5 ∨ i = 6 := by
    omega
  rcases hi_cases with h0' | h1' | h2' | h3' | h4' | h5' | h6'
  · subst i
    exact h0
  · subst i
    exact h1
  · subst i
    exact h2
  · subst i
    exact h3
  · subst i
    exact h4
  · subst i
    exact h5
  · subst i
    exact h6

end OMA.TensorFinCaseSmoke
