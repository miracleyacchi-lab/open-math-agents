import Mathlib

/-! Research candidate; no kernel acceptance claimed. The scalar lemmas
are components of the first-order normal computation. They do not prove
existence of the normal systems or the parent tensor spanning theorem. -/
namespace OMA.DeficitOnePerturbation

theorem row_derivative (aj at' alt alj bst blt v : ℂ)
    (hne : aj ≠ at')
    (he : (aj - at') * v = (alt - alj) * (bst - blt)) :
    v = (alt - alj) * (bst - blt) / (aj - at') := by
  apply (eq_div_iff (sub_ne_zero.mpr hne)).2
  calc
    v * (aj - at') = (aj - at') * v := mul_comm _ _
    _ = _ := he

theorem column_derivative (bi bs al v : ℂ)
    (hne : bi ≠ bs) (he : (bi - bs) * v = (bi - bs) * al) : v = al := by
  have hz : (bi - bs) * (v - al) = 0 := by
    rw [mul_sub, he, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))

theorem rectangle_cancel (u v w : ℂ) : (u + w) - v - w = u - v := by ring

theorem pole_diagonal (A a0 a b0 b beta : ℂ) (hne : b0 ≠ b) :
    (((A - a0) * (b - b) - (A - a) * (b0 - b)) / (b0 - b)) * beta =
      -(A - a) * beta := by
  have h : b0 - b ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h] <;> ring

theorem pole_off_diagonal (A a0 a b0 b c beta : ℂ) :
    (c - c) * (((A - a0) / (b0 - c) - (A - a) / (b - c)) * beta) = 0 := by
  simp

end OMA.DeficitOnePerturbation

#print axioms OMA.DeficitOnePerturbation.row_derivative
#print axioms OMA.DeficitOnePerturbation.column_derivative
#print axioms OMA.DeficitOnePerturbation.rectangle_cancel
#print axioms OMA.DeficitOnePerturbation.pole_diagonal
#print axioms OMA.DeficitOnePerturbation.pole_off_diagonal
