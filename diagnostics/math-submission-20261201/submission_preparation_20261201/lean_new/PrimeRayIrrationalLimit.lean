import ExplicitEndpointBound
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
The normalized intercept of every infinite prime ray exists and is irrational.
The analytic bridge uses only monotonicity and closed order bounds; the
arithmetic contradiction comes from the finite, explicit endpoint machinery.
-/

open Filter
open scoped Topology

namespace PrimeRayIrrationalLimit

noncomputable def ratio (p A : ℕ → ℕ) (i : ℕ) : ℝ := (p i : ℝ) / A i

noncomputable def lowerRatio (p A : ℕ → ℕ) (i : ℕ) : ℝ := ((p i : ℝ) - 1) / A i

/-- The normalized upper endpoints decrease strictly and the lower
endpoints increase. No primality assumption is needed for this calculation. -/
theorem normalized_interval_monotonicity (p A m : ℕ → ℕ)
    (hA0 : A 0 = 1) (hm : ∀ i, 2 ≤ m i)
    (hpstep : ∀ i, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i, A (i + 1) = m i * A i) :
    (∀ i, 0 < A i) ∧ Antitone (ratio p A) ∧
    Monotone (lowerRatio p A) ∧
    (∀ i, ratio p A (i + 1) < ratio p A i) := by
  have hApos : ∀ i, 0 < A i := by
    intro i
    induction i with
    | zero => simp [hA0]
    | succ i ih =>
        rw [hAstep]
        exact Nat.mul_pos (by have := hm i; omega) ih
  have hAreal : ∀ i, (0 : ℝ) < A i := by
    intro i
    exact_mod_cast hApos i
  have hupper : ∀ i, ratio p A (i + 1) < ratio p A i := by
    intro i
    have hp : (p (i + 1) : ℝ) + 1 = (m i : ℝ) * p i := by
      exact_mod_cast hpstep i
    have hA : (A (i + 1) : ℝ) = (m i : ℝ) * A i := by
      exact_mod_cast hAstep i
    have hs := congrArg (fun x : ℝ => x * (A i : ℝ)) hp
    apply (div_lt_div_iff₀ (hAreal (i + 1)) (hAreal i)).mpr
    rw [hA]
    nlinarith [hAreal i]
  have hlower : ∀ i, lowerRatio p A i ≤ lowerRatio p A (i + 1) := by
    intro i
    have hp : (p (i + 1) : ℝ) + 1 = (m i : ℝ) * p i := by
      exact_mod_cast hpstep i
    have hA : (A (i + 1) : ℝ) = (m i : ℝ) * A i := by
      exact_mod_cast hAstep i
    have hmreal : (2 : ℝ) ≤ m i := by exact_mod_cast hm i
    have hs := congrArg (fun x : ℝ => x * (A i : ℝ)) hp
    have hprod := mul_nonneg (sub_nonneg.mpr hmreal) (le_of_lt (hAreal i))
    apply (div_le_div_iff₀ (hAreal i) (hAreal (i + 1))).mpr
    rw [hA]
    nlinarith
  exact ⟨hApos, antitone_nat_of_succ_le (fun i => le_of_lt (hupper i)),
    monotone_nat_of_le_succ hlower, hupper⟩

/-- Any normalized limit belongs to every half-open intercept interval. -/
theorem limit_interval_bounds (p A m : ℕ → ℕ) {x : ℝ}
    (hA0 : A 0 = 1) (hm : ∀ i, 2 ≤ m i)
    (hpstep : ∀ i, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i, A (i + 1) = m i * A i)
    (hlim : Tendsto (ratio p A) atTop (𝓝 x)) :
    ∀ i, lowerRatio p A i ≤ x ∧ x < ratio p A i := by
  obtain ⟨hApos, hanti, hmono, hstrict⟩ :=
    normalized_interval_monotonicity p A m hA0 hm hpstep hAstep
  have hcompare : ∀ i, lowerRatio p A i ≤ ratio p A i := by
    intro i
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  intro i
  constructor
  · apply ge_of_tendsto hlim
    exact eventually_atTop.mpr ⟨i, fun j hij => le_trans (hmono hij) (hcompare j)⟩
  · have hup : x ≤ ratio p A (i + 1) := by
      apply le_of_tendsto hlim
      exact eventually_atTop.mpr ⟨i + 1, fun j hij => hanti hij⟩
    exact lt_of_le_of_lt hup (hstrict i)

/-- Every real limit of the normalized labels of an infinite prime ray is
irrational. Multipliers may contain arbitrary primes and may be unbounded. -/
theorem irrational_of_tendsto (p A m : ℕ → ℕ) {x : ℝ}
    (hA0 : A 0 = 1) (hprime : ∀ i, (p i).Prime)
    (hm : ∀ i, 2 ≤ m i)
    (hpstep : ∀ i, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i, A (i + 1) = m i * A i)
    (hlim : Tendsto (ratio p A) atTop (𝓝 x)) : Irrational x := by
  have hb := limit_interval_bounds p A m hA0 hm hpstep hAstep hlim
  have hApos := (normalized_interval_monotonicity p A m hA0 hm hpstep hAstep).1
  have hxpos : 0 ≤ x := by
    have hl := (hb 0).1
    have hp2 : (2 : ℝ) ≤ p 0 := by exact_mod_cast (hprime 0).two_le
    simp only [lowerRatio, hA0, Nat.cast_one, div_one] at hl
    linarith
  rintro ⟨q, hq⟩
  have hqnonneg : 0 ≤ q := by
    have hreal : (0 : ℝ) ≤ q := by simpa [hq] using hxpos
    exact_mod_cast hreal
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hqnonneg
  let C := q.num.toNat
  let D := q.den
  have hD : 0 < D := q.den_pos
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hCcast : (C : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hrep : x = (C : ℝ) / D := by
    calc
      x = (q : ℝ) := hq.symm
      _ = (q.num : ℝ) / q.den := Rat.cast_def q
      _ = (C : ℝ) / D := by rw [hCcast]
  have hnatural : ∀ i, C * A i < D * p i ∧ D * p i ≤ C * A i + D := by
    intro i
    have hAi : (0 : ℝ) < A i := by exact_mod_cast hApos i
    have hlow := (hb i).1
    have hhigh := (hb i).2
    rw [hrep] at hlow hhigh
    have h₁ := (div_lt_div_iff₀ hDreal hAi).mp hhigh
    have h₂ := (div_le_div_iff₀ hAi hDreal).mp hlow
    have hlo : (C : ℝ) * A i < (D : ℝ) * p i := by nlinarith
    have hhi : (D : ℝ) * p i ≤ (C : ℝ) * A i + D := by nlinarith
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let r : ℕ → ℕ := fun i => D * p i - C * A i
  have hidentity : ∀ i, D * p i = C * A i + r i := by
    intro i
    have hb := hnatural i
    dsimp [r]
    omega
  have hr : ∀ i, 1 ≤ r i ∧ r i ≤ D := by
    intro i
    have hb := hnatural i
    dsimp [r]
    constructor <;> omega
  have hrstep : ∀ i, r (i + 1) + D = m i * r i := by
    intro i
    have he : C * (m i * A i) + (r (i + 1) + D) =
        C * (m i * A i) + m i * r i := by
      calc
        C * (m i * A i) + (r (i + 1) + D) = D * (p (i + 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one, hidentity (i + 1), hAstep i]
          ring
        _ = D * (m i * p i) := congrArg (fun y => D * y) (hpstep i)
        _ = m i * (D * p i) := by ring
        _ = m i * (C * A i + r i) := by rw [hidentity i]
        _ = C * (m i * A i) + m i * r i := by ring
    exact Nat.add_left_cancel he
  exact ExplicitEndpointBound.no_infinite_bounded_remainders p A m r
    hD hprime hm hpstep hAstep hr hrstep hidentity

/-- The normalized intercept limit exists and is irrational for every
infinite prime ray with integer multipliers at least two. -/
theorem exists_irrational_limit (p A m : ℕ → ℕ)
    (hA0 : A 0 = 1) (hprime : ∀ i, (p i).Prime)
    (hm : ∀ i, 2 ≤ m i)
    (hpstep : ∀ i, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i, A (i + 1) = m i * A i) :
    ∃ x : ℝ, Irrational x ∧ Tendsto (ratio p A) atTop (𝓝 x) := by
  have hanti := (normalized_interval_monotonicity p A m hA0 hm hpstep hAstep).2.1
  have hbounded : BddBelow (Set.range (ratio p A)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨i, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlim := tendsto_atTop_ciInf hanti hbounded
  exact ⟨_, irrational_of_tendsto p A m hA0 hprime hm hpstep hAstep hlim, hlim⟩

end PrimeRayIrrationalLimit

#print axioms PrimeRayIrrationalLimit.irrational_of_tendsto
#print axioms PrimeRayIrrationalLimit.exists_irrational_limit
