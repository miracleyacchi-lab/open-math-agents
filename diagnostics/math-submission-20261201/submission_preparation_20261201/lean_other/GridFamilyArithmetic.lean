import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Completed arithmetic extracted from the recovered D7/D11 family templates.
No local tangent span, grid gluing, or bounded tensor witness is asserted.
-/

namespace OMA.RecoveredGridArithmetic

/-- The exact ceiling identity follows from the grid balance alone. -/
theorem balanced_grid_ceiling (a d g : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hbalance : a + 2 * d * g = a * d * d + 2) :
    a * (d * g) * (d * g) ⌈/⌉ (a + d * g + d * g - 2) = g * g := by
  have he : a + d * g + d * g = a * d * d + 2 := by nlinarith
  have hden : a + d * g + d * g - 2 = a * d * d := by omega
  have hnum : a * (d * g) * (d * g) = (a * d * d) * (g * g) := by ring
  rw [hnum, hden]
  exact smul_ceilDiv (Nat.mul_pos (Nat.mul_pos ha hd) hd) (g * g)

/-- The arithmetic conclusion of `GridD7Family.lean.in`, independently
of that template's unresolved geometric dependencies. -/
theorem d7_exact_ceiling (t : ℕ) :
    (9 + 7 * t) * ((31 + 24 * t) * 7) * ((31 + 24 * t) * 7) ⌈/⌉
      ((9 + 7 * t) + ((31 + 24 * t) * 7) + ((31 + 24 * t) * 7) - 2) =
      (31 + 24 * t) * (31 + 24 * t) := by
  have hbalance : (9 + 7 * t) + 2 * 7 * (31 + 24 * t) =
      (9 + 7 * t) * 7 * 7 + 2 := by ring
  simpa [Nat.mul_comm] using balanced_grid_ceiling (9 + 7 * t) 7 (31 + 24 * t)
    (by positivity) (by decide) hbalance

/-- The arithmetic conclusion of `GridD11Family.lean.in`, independently
of that template's unresolved geometric dependencies. -/
theorem d11_exact_ceiling (t : ℕ) :
    (13 + 11 * t) * ((71 + 60 * t) * 11) * ((71 + 60 * t) * 11) ⌈/⌉
      ((13 + 11 * t) + ((71 + 60 * t) * 11) + ((71 + 60 * t) * 11) - 2) =
      (71 + 60 * t) * (71 + 60 * t) := by
  have hbalance : (13 + 11 * t) + 2 * 11 * (71 + 60 * t) =
      (13 + 11 * t) * 11 * 11 + 2 := by ring
  simpa [Nat.mul_comm] using balanced_grid_ceiling (13 + 11 * t) 11 (71 + 60 * t)
    (by positivity) (by decide) hbalance

end OMA.RecoveredGridArithmetic

#print axioms OMA.RecoveredGridArithmetic.balanced_grid_ceiling
#print axioms OMA.RecoveredGridArithmetic.d7_exact_ceiling
#print axioms OMA.RecoveredGridArithmetic.d11_exact_ceiling
