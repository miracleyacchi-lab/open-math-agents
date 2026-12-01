import Mathlib

/-! Research candidate: two-row shared graph kernel and arithmetic.
Not compiled in this environment. The geometric construction of the separating
maps is a separate obligation, not assumed to have been formalized. -/
namespace GaleTwoRowRounding

variable {K V Q : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

theorem shared_kernel_zero
    (p : V →ₗ[K] Q) (f₁ f₂ : Q →ₗ[K] V) (D : Submodule K V)
    (separate : ∀ z : V, z ∈ D → z = f₁ (p z) → z = f₂ (p z) → z = 0)
    (x y z : V) (hz : z ∈ D)
    (hx : x = f₁ (p x)) (hy : y = f₂ (p y))
    (hleft : x + z = 0) (hright : y + z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hzx : z = -x := by
    calc
      z = -x + (x + z) := by abel
      _ = -x := by rw [hleft, add_zero]
  have hzy : z = -y := by
    calc
      z = -y + (y + z) := by abel
      _ = -y := by rw [hright, add_zero]
  have hz₁ : z = f₁ (p z) := by
    calc
      z = -x := hzx
      _ = -(f₁ (p x)) := congrArg (fun v : V => -v) hx
      _ = f₁ (p z) := by rw [hzx, map_neg, map_neg]
  have hz₂ : z = f₂ (p z) := by
    calc
      z = -y := hzy
      _ = -(f₂ (p y)) := congrArg (fun v : V => -v) hy
      _ = f₂ (p z) := by rw [hzy, map_neg, map_neg]
  have zero := separate z hz hz₁ hz₂
  exact ⟨by simpa [zero] using hleft, by simpa [zero] using hright, zero⟩

theorem pair_capacity (h m : ℕ) :
    h * m + h / 2 = h * (2*m+1) / 2 := by
  have he : h * (2*m+1) = 2*(h*m)+h := by ring
  rw [he]
  omega

theorem capacity_of_budget (h m r : ℕ)
    (budget : 2*r ≤ h*(2*m+1)) : r ≤ h*m+h/2 := by
  have he : h*(2*m+1) = 2*(h*m)+h := by ring
  rw [he] at budget
  omega

theorem narrow_capacity (a h r : ℤ) (ha : 5 ≤ a)
    (hr : r = a*a-a-1) (budget : 2*r ≤ h*(2*a+1)) : r ≤ h*a := by
  have hmin : a-1 ≤ h := by
    by_contra! bad
    have hle : h ≤ a-2 := by omega
    have hm := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2*a+1 by omega)
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hmin (show 0 ≤ a by omega)
  nlinarith

end GaleTwoRowRounding
