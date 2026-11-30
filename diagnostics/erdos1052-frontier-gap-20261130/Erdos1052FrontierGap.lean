import Mathlib

namespace Erdos1052FrontierGap

-- Algebraic core; the forest-to-numerator bridge is in the written proof.
theorem weighted_gap_cross {r b z g : ℚ}
    (hr : 0 < r) (hb : 0 < b) (hb2 : b < 2*r)
    (hz : 0 < z) (hg : 0 < g) (hgb : g ≤ b)
    (hnum : g ≤ (2*r-b)*z-b) :
    (2*r-b)*g*(z+1) ≤ 4*r*((2*r-b)*z-b) := by
  have hd : 0 < 2*r-b := by linarith
  have hz1 : 0 ≤ z+1 := by linarith
  by_cases h : 4*r ≤ (2*r-b)*(z+1)
  · have hN : (2*r-b)*(z+1) ≤ 2*((2*r-b)*z-b) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2*r by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show g ≤ 2*r by linarith)
      (mul_nonneg hd.le hz1)
    calc
      (2*r-b)*g*(z+1) = g*((2*r-b)*(z+1)) := by ring
      _ ≤ (2*r)*((2*r-b)*(z+1)) := h2
      _ ≤ (2*r)*(2*((2*r-b)*z-b)) := h1
      _ = 4*r*((2*r-b)*z-b) := by ring
  · have h1 := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) hg.le
    have h2 := mul_le_mul_of_nonneg_left hnum (show 0 ≤ 4*r by positivity)
    calc
      (2*r-b)*g*(z+1) = g*((2*r-b)*(z+1)) := by ring
      _ ≤ g*(4*r) := h1
      _ = 4*r*g := by ring
      _ ≤ 4*r*((2*r-b)*z-b) := h2

theorem weighted_gap {r b z g : ℚ}
    (hr : 0 < r) (hb : 0 < b) (hb2 : b < 2*r)
    (hz : 0 < z) (hg : 0 < g) (hgb : g ≤ b)
    (hnum : g ≤ (2*r-b)*z-b) :
    (2*r-b)*g/(4*r^2) ≤ 2*z/(z+1)-b/r := by
  have hz1 : 0 < z+1 := by linarith
  have he : 2*z/(z+1)-b/r = ((2*r-b)*z-b)/(r*(z+1)) := by
    field_simp [ne_of_gt hr, ne_of_gt hz1] <;> ring
  rw [he]
  apply (div_le_div_iff₀ (by positivity : 0 < 4*r^2)
    (by positivity : 0 < r*(z+1))).2
  have h := mul_le_mul_of_nonneg_left (weighted_gap_cross hr hb hb2 hz hg hgb hnum) hr.le
  calc
    (2*r-b)*g*(r*(z+1)) = r*((2*r-b)*g*(z+1)) := by ring
    _ ≤ r*(4*r*((2*r-b)*z-b)) := h
    _ = ((2*r-b)*z-b)*(4*r^2) := by ring

-- A transfer gap with integer positive numerator G*k.
theorem transfer_gap {g r d k : ℚ}
    (hg : 0 ≤ g) (hr : 0 < r) (hd : 0 < d) (hk : 1 ≤ k) :
    g/(d*r) ≤ (g*k)/(d*r) := by
  apply div_le_div_of_nonneg_right _ (mul_pos hd hr).le
  simpa using mul_le_mul_of_nonneg_left hk hg

#print axioms weighted_gap_cross
#print axioms weighted_gap
#print axioms transfer_gap
end Erdos1052FrontierGap
