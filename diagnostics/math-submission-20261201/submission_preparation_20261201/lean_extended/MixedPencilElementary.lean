import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FriedlandMixed

/-- The marked points cover the first n rows and columns of a singleton;
the other coordinate products cover the complementary rectangle. -/
theorem singleton_sum (n d e : ℕ) :
    ∃ x : Fin n → (Fin n ⊕ Fin d) → ℂ, ∃ y : Fin n → (Fin n ⊕ Fin e) → ℂ,
    ∃ X : (Fin d × Fin e) → (Fin n ⊕ Fin d) → ℂ,
    ∃ Y : (Fin d × Fin e) → (Fin n ⊕ Fin e) → ℂ,
    ∀ T : (Fin n ⊕ Fin d) → (Fin n ⊕ Fin e) → ℂ,
      ∃ u : Fin n → (Fin n ⊕ Fin d) → ℂ,
      ∃ v : Fin n → (Fin n ⊕ Fin e) → ℂ,
      ∃ w : (Fin d × Fin e) → ℂ, ∀ i j,
      T i j = (∑ t, (u t i*y t j + x t i*v t j)) +
        ∑ t, X t i*(Y t j*w t) := by
  classical
  let x (t : Fin n) (i : Fin n ⊕ Fin d) : ℂ := if i = .inl t then 1 else 0
  let y (t : Fin n) (j : Fin n ⊕ Fin e) : ℂ := if j = .inl t then 1 else 0
  let X (t : Fin d × Fin e) (i : Fin n ⊕ Fin d) : ℂ := if i = .inr t.1 then 1 else 0
  let Y (t : Fin d × Fin e) (j : Fin n ⊕ Fin e) : ℂ := if j = .inr t.2 then 1 else 0
  refine ⟨x,y,X,Y,?_⟩
  intro T
  refine ⟨fun t i => T i (.inl t),fun t j => j.elim (fun _ => 0)
    (fun j => T (.inl t) (.inr j)),fun t => T (.inr t.1) (.inr t.2),?_⟩
  intro i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [x,y,X,Y,Fintype.sum_prod_type,Finset.sum_ite_eq,
      mul_ite,ite_mul]

/-- The residual arithmetic assumptions at h=3 leave exactly the
three middle widths listed in the research handoff. This does not assert
the rank equalities, which need the finite tangent certificates. -/
theorem h3_candidates (b : ℕ) (hb : 6 ≤ b) (hi : b < 16) (nd : ¬ 3 ∣ b)
    (gap : min (2*(b-1)) ((2*b-3)*(b+1)/(b+3)) ≠ b+2)
    (outside : let r := 2*b-3
      let N := min (2*(b-1)) (r*(b+1)/(b+3))
      ¬(N ≤ r ∧ r+1 ≤ (r-N+2)*(b/3)+(r-N))) :
    b=11 ∨ b=13 ∨ b=14 := by
  interval_cases b <;> norm_num at *

end FriedlandMixed

#print axioms FriedlandMixed.singleton_sum
#print axioms FriedlandMixed.h3_candidates
