/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Intercept prime heights under the explicit exponent cap

These natural-number inequalities connect a bound on the actual source
exponents to a bound on every divisor of a positive segment intercept.
The affine segment equation and root-height hypothesis are explicit; the
canonical skeleton interface remains in the accompanying paper proof.
-/

namespace Erdos1052Phase8.InterceptPrimeCap

theorem multiplier_lt_top {A β z q : ℕ}
    (hβ : β < A) (hz : 3 ≤ z) (hsegment : q+β = A*z) : A < q := by
  have hscale := Nat.mul_le_mul_left A hz
  nlinarith

theorem intercept_lt_top {A β z q : ℕ}
    (hβ : β < A) (hz : 3 ≤ z) (hsegment : q+β = A*z) : β < q :=
  hβ.trans (multiplier_lt_top hβ hz hsegment)

theorem source_height_le_five_cap {a e B : ℕ}
    (ha : a ≤ B) (he : e ≤ B) :
    max (2^a+1) (5^e+1) ≤ 5^B+1 := by
  apply max_le
  · apply Nat.add_le_add_right
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 5) a).trans
      (Nat.pow_le_pow_right (by decide) ha)
  · exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) he) 1

/-- The positive-intercept premise is essential: every natural divides
zero, while the convention J(0)=1 is handled separately in the paper. -/
theorem intercept_divisor_le_five_cap {a e B A β z q r : ℕ}
    (ha : a ≤ B) (he : e ≤ B)
    (hβpos : 0 < β) (hβ : β < A) (hz : 3 ≤ z)
    (hsegment : q+β = A*z)
    (hq : q ≤ max (2^a+1) (5^e+1)) (hr : r ∣ β) :
    r ≤ 5^B+1 := by
  exact (Nat.le_of_dvd hβpos hr).trans
    ((intercept_lt_top hβ hz hsegment).le.trans
      (hq.trans (source_height_le_five_cap ha he)))

#print axioms multiplier_lt_top
#print axioms intercept_lt_top
#print axioms source_height_le_five_cap
#print axioms intercept_divisor_le_five_cap

end Erdos1052Phase8.InterceptPrimeCap
