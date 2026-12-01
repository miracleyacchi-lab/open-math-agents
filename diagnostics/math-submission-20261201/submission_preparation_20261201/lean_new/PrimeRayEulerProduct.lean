import PrimeRayIrrationalLimit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
The ordered Euler product along a prime ray converges to a positive irrational
number. The partial product includes the initial prime, and the finite
telescoping identity holds without primality or a lower multiplier bound.
-/

open Filter
open scoped BigOperators Topology
open PrimeRayIrrationalLimit

namespace PrimeRayEulerProduct

noncomputable def partialProduct (p : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (N + 1), ((p i : ℝ) + 1) / (p i : ℝ)

/-- Exact finite telescoping, including the initial factor. Only positive
labels and the finite recurrence identities are needed. -/
theorem partialProduct_eq_normalized (p A m : ℕ → ℕ) (hA0 : A 0 = 1) :
    ∀ N : ℕ, (∀ i ≤ N, 0 < p i) →
      (∀ i < N, p (i + 1) + 1 = m i * p i) →
      (∀ i < N, A (i + 1) = m i * A i) →
      partialProduct p N = ((p 0 : ℝ) + 1) / ratio p A N := by
  intro N
  induction N with
  | zero =>
      intro _ _ _
      simp [partialProduct, ratio, hA0]
  | succ N ih =>
      intro hpos hpstep hAstep
      have hprev := ih (fun i hi => hpos i (by omega))
        (fun i hi => hpstep i (by omega)) (fun i hi => hAstep i (by omega))
      have hpN : (0 : ℝ) < p N := by exact_mod_cast hpos N (by omega)
      have hpnext : (0 : ℝ) < p (N + 1) := by
        exact_mod_cast hpos (N + 1) (by omega)
      have hp : (p (N + 1) : ℝ) + 1 = (m N : ℝ) * p N := by
        exact_mod_cast hpstep N (by omega)
      have hA : (A (N + 1) : ℝ) = (m N : ℝ) * A N := by
        exact_mod_cast hAstep N (by omega)
      change (∏ i ∈ Finset.range ((N + 1) + 1),
        ((p i : ℝ) + 1) / (p i : ℝ)) = _
      rw [Finset.prod_range_succ]
      change partialProduct p N * (((p (N + 1) : ℝ) + 1) / p (N + 1)) = _
      rw [hprev]
      simp only [ratio, div_div_eq_mul_div]
      rw [hp, hA]
      field_simp [ne_of_gt hpN, ne_of_gt hpnext]

/-- The ordered product has the positive limit prescribed by any normalized
limit of the prime ray. This is a sequence of finite products, not a claim
about a separately defined unordered infinite product. -/
theorem positive_ordered_product_limit (p A m : ℕ → ℕ) {x : ℝ}
    (hA0 : A 0 = 1) (hprime : ∀ i, (p i).Prime)
    (hm : ∀ i, 2 ≤ m i)
    (hpstep : ∀ i, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i, A (i + 1) = m i * A i)
    (hlim : Tendsto (ratio p A) atTop (𝓝 x)) :
    0 < ((p 0 : ℝ) + 1) / x ∧
      Tendsto (partialProduct p) atTop (𝓝 (((p 0 : ℝ) + 1) / x)) := by
  have hl := (limit_interval_bounds p A m hA0 hm hpstep hAstep hlim 0).1
  simp only [lowerRatio, hA0, Nat.cast_one, div_one] at hl
  have hp2 : (2 : ℝ) ≤ p 0 := by exact_mod_cast (hprime 0).two_le
  have hxpos : 0 < x := by linarith
  refine ⟨div_pos (by positivity) hxpos, ?_⟩
  have heq : partialProduct p = fun N => ((p 0 : ℝ) + 1) / ratio p A N := by
    funext N
    exact partialProduct_eq_normalized p A m hA0 N
      (fun i _ => (hprime i).pos) (fun i _ => hpstep i) (fun i _ => hAstep i)
  rw [heq]
  exact tendsto_const_nhds.div hlim (ne_of_gt hxpos)

/-- Every infinite prime ray with natural multipliers at least two has a
positive irrational ordered Euler-product limit, including its initial prime. -/
theorem exists_positive_irrational_product_limit (p A m : ℕ → ℕ)
    (hA0 : A 0 = 1) (hprime : ∀ i, (p i).Prime)
    (hm : ∀ i, 2 ≤ m i)
    (hpstep : ∀ i, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i, A (i + 1) = m i * A i) :
    ∃ y : ℝ, 0 < y ∧ Irrational y ∧
      Tendsto (partialProduct p) atTop (𝓝 y) := by
  obtain ⟨x, hxirr, hlim⟩ := exists_irrational_limit p A m hA0 hprime hm hpstep hAstep
  obtain ⟨hypos, hprod⟩ :=
    positive_ordered_product_limit p A m hA0 hprime hm hpstep hAstep hlim
  refine ⟨((p 0 : ℝ) + 1) / x, hypos, ?_, hprod⟩
  have hi : Irrational (((p 0 + 1 : ℕ) : ℝ) / x) :=
    irrational_natCast_div_iff.mpr ⟨Nat.succ_ne_zero _, hxirr⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hi

end PrimeRayEulerProduct

#print axioms PrimeRayEulerProduct.partialProduct_eq_normalized
#print axioms PrimeRayEulerProduct.positive_ordered_product_limit
#print axioms PrimeRayEulerProduct.exists_positive_irrational_product_limit
