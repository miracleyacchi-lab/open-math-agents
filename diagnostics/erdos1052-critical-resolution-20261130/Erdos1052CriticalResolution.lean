/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib

/-!
Research-only arithmetic core. The actual-forest connection and finite
certificate enumeration are proved on paper, not formalized here.
Lean 4.33.1 / pinned Mathlib intended; kernel run pending.
-/

namespace Erdos1052CriticalResolution

def ray (b : ℤ) (j : ℕ) : ℤ := (2 : ℤ)^j * (b-1) + 1

theorem ray_succ (b : ℤ) (j : ℕ) : ray b (j+1) + 1 = 2 * ray b j := by
  simp only [ray, pow_succ]
  ring

theorem child_divides_ray (b q : ℤ) (j : ℕ)
    (hq : q ∣ b+1) (hpow : q ∣ (2:ℤ)^(j+1)-1) : q ∣ ray b j := by
  obtain ⟨c,hc⟩ := hq
  obtain ⟨d,hd⟩ := hpow
  refine ⟨(2:ℤ)^j*c-d, ?_⟩
  simp only [ray]
  rw [pow_succ] at hd
  linear_combination (2:ℤ)^j*hc - hd

theorem self_divides_ray (b : ℤ) (j : ℕ)
    (hpow : b ∣ (2:ℤ)^j-1) : b ∣ ray b j := by
  obtain ⟨d,hd⟩ := hpow
  refine ⟨(2:ℤ)^j-d, ?_⟩
  simp only [ray]
  linear_combination -hd

theorem five_divides_ray_three (b : ℤ) (h : (5:ℤ) ∣ b+1) :
    (5:ℤ) ∣ ray b 3 := by
  apply child_divides_ray b 5 3 h
  norm_num

theorem mersenne_divides_ray (r : ℕ) :
    ((2:ℤ)^r-1) ∣ ray ((2:ℤ)^r-1) r := by
  exact self_divides_ray _ _ (dvd_refl _)

theorem target_mono {x y : ℚ} (hx : 0 < x) (hxy : x ≤ y) :
    2*x/(x+1) ≤ 2*y/(y+1) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  apply (div_le_div_iff₀ (by linarith : 0 < x+1) (by linarith : 0 < y+1)).mpr
  nlinarith

theorem target_above_iff {B R z : ℚ} (hR : 0 < R) (hz : 0 < z) :
    B/R < 2*z/(z+1) ↔ B < (2*R-B)*z := by
  rw [div_lt_div_iff₀ hR (by linarith : 0 < z+1)]
  constructor <;> intro h <;> nlinarith

theorem discrete_gap_lower {B R z0 z : ℚ} (hz0 : 0 < z0) (hz : z0 ≤ z) :
    2*z0/(z0+1)-B/R ≤ 2*z/(z+1)-B/R := by
  exact sub_le_sub_right (target_mono hz0 hz) _

#print axioms ray_succ
#print axioms child_divides_ray
#print axioms self_divides_ray
#print axioms five_divides_ray_three
#print axioms mersenne_divides_ray
#print axioms target_mono
#print axioms target_above_iff
#print axioms discrete_gap_lower

end Erdos1052CriticalResolution
