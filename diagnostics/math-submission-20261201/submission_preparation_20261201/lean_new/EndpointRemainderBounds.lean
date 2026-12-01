import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Finite backward bounds from a positive endpoint defect.

The arithmetic does not assume primality or smooth multiplier support.
The natural-number endpoint equality is written without truncated subtraction:
`D * p N = C * A N + E`.
-/

namespace EndpointRemainderBounds

/-- One backward step preserves the interval `1 .. D + E`. -/
theorem previous_remainder_bounds {D E m r r' : ℤ}
    (hD : 0 < D) (hE : 0 < E) (hm : 2 ≤ m)
    (hr' : 1 ≤ r' ∧ r' ≤ D + E) (hstep : r' + D = m * r) :
    1 ≤ r ∧ r ≤ D + E := by
  have hrpos : 0 < r := by
    by_contra h
    have hrnonpos : r ≤ 0 := by omega
    have hprod : m * r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hrnonpos
    omega
  have htwice : 2 * r ≤ m * r :=
    mul_le_mul_of_nonneg_right hm (le_of_lt hrpos)
  constructor <;> omega

/-- Once both successive remainders are bounded, the multiplier is bounded. -/
theorem remainder_multiplier_bound {D E m r r' : ℤ}
    (hm : 0 ≤ m) (hr : 1 ≤ r) (hr' : r' ≤ D + E)
    (hstep : r' + D = m * r) : m ≤ 2 * D + E := by
  have hprod : m ≤ m * r := by
    simpa using mul_le_mul_of_nonneg_left hr hm
  omega

/-- Propagate a terminal interval bound backward over a finite recurrence. -/
theorem prefix_remainder_bounds (r m : ℕ → ℤ) {N : ℕ} {D E : ℤ}
    (hD : 0 < D) (hE : 0 < E)
    (hm : ∀ i < N, 2 ≤ m i)
    (hstep : ∀ i < N, r (i + 1) + D = m i * r i)
    (hterminal : 1 ≤ r N ∧ r N ≤ D + E) :
    ∀ i ≤ N, 1 ≤ r i ∧ r i ≤ D + E := by
  revert hm hstep hterminal
  induction N with
  | zero =>
      intro hm hstep hterminal i hi
      have hi0 : i = 0 := by omega
      simpa [hi0] using hterminal
  | succ N ih =>
      intro hm hstep hterminal
      have hprev : 1 ≤ r N ∧ r N ≤ D + E :=
        previous_remainder_bounds hD hE (hm N (by omega)) hterminal
          (hstep N (by omega))
      have hprefix := ih (fun i hi => hm i (by omega))
        (fun i hi => hstep i (by omega)) hprev
      intro i hi
      by_cases hsmall : i ≤ N
      · exact hprefix i hsmall
      · have hiEq : i = N + 1 := by omega
        simpa [hiEq] using hterminal

/-- A positive endpoint defect gives positive, uniformly bounded integer
remainders at every prefix, together with a uniform multiplier bound. -/
theorem endpoint_integer_bounds (p A m : ℕ → ℕ) {N C D E : ℕ}
    (hD : 0 < D) (hE : 0 < E)
    (hm : ∀ i < N, 2 ≤ m i)
    (hpstep : ∀ i < N, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i < N, A (i + 1) = m i * A i)
    (hendpoint : D * p N = C * A N + E) :
    (∀ i ≤ N, 1 ≤ (D : ℤ) * p i - (C : ℤ) * A i ∧
      (D : ℤ) * p i - (C : ℤ) * A i ≤ D + E) ∧
    (∀ i < N, m i ≤ 2 * D + E) := by
  let r : ℕ → ℤ := fun i => (D : ℤ) * p i - (C : ℤ) * A i
  have hDz : 0 < (D : ℤ) := by exact_mod_cast hD
  have hEz : 0 < (E : ℤ) := by exact_mod_cast hE
  have hmz : ∀ i < N, (2 : ℤ) ≤ m i := by
    intro i hi
    exact_mod_cast hm i hi
  have hstep : ∀ i < N, r (i + 1) + D = (m i : ℤ) * r i := by
    intro i hi
    have hpz : (p (i + 1) : ℤ) + 1 = (m i : ℤ) * p i := by
      exact_mod_cast hpstep i hi
    have hAz : (A (i + 1) : ℤ) = (m i : ℤ) * A i := by
      exact_mod_cast hAstep i hi
    dsimp [r]
    linear_combination (D : ℤ) * hpz - (C : ℤ) * hAz
  have hend : r N = (E : ℤ) := by
    have hcast : (D : ℤ) * p N = (C : ℤ) * A N + E := by
      exact_mod_cast hendpoint
    dsimp [r]
    omega
  have hterminal : 1 ≤ r N ∧ r N ≤ (D : ℤ) + E := by
    rw [hend]
    constructor <;> omega
  have hprefix := prefix_remainder_bounds r (fun i => (m i : ℤ))
    hDz hEz hmz hstep hterminal
  refine ⟨hprefix, ?_⟩
  intro i hi
  have hbound : (m i : ℤ) ≤ 2 * D + E :=
    remainder_multiplier_bound (by have := hmz i hi; omega)
      (hprefix i (by omega)).1 (hprefix (i + 1) (by omega)).2 (hstep i hi)
  exact_mod_cast hbound

/-- The same prefix bounds using only natural-number inequalities. -/
theorem endpoint_natural_bounds (p A m : ℕ → ℕ) {N C D E : ℕ}
    (hD : 0 < D) (hE : 0 < E)
    (hm : ∀ i < N, 2 ≤ m i)
    (hpstep : ∀ i < N, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i < N, A (i + 1) = m i * A i)
    (hendpoint : D * p N = C * A N + E) :
    (∀ i ≤ N, C * A i + 1 ≤ D * p i ∧
      D * p i ≤ C * A i + (D + E)) ∧
    (∀ i < N, m i ≤ 2 * D + E) := by
  obtain ⟨hprefix, hmult⟩ :=
    endpoint_integer_bounds p A m hD hE hm hpstep hAstep hendpoint
  refine ⟨?_, hmult⟩
  intro i hi
  have hbounds := hprefix i hi
  have hlo : (C : ℤ) * A i + 1 ≤ (D : ℤ) * p i := by omega
  have hhi : (D : ℤ) * p i ≤ (C : ℤ) * A i + (D + E) := by omega
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- When `A 0 = 1`, the endpoint also bounds the coefficient C independently
of the length and multiplier word. -/
theorem endpoint_coefficient_bound (p A m : ℕ → ℕ) {N C D E : ℕ}
    (hD : 0 < D) (hE : 0 < E) (hA0 : A 0 = 1)
    (hm : ∀ i < N, 2 ≤ m i)
    (hpstep : ∀ i < N, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i < N, A (i + 1) = m i * A i)
    (hendpoint : D * p N = C * A N + E) : C < D * p 0 := by
  have h := (endpoint_natural_bounds p A m hD hE hm hpstep hAstep hendpoint).1
    0 (by omega)
  have h' : C + 1 ≤ D * p 0 := by simpa [hA0] using h.1
  omega

end EndpointRemainderBounds

#print axioms EndpointRemainderBounds.endpoint_integer_bounds
#print axioms EndpointRemainderBounds.endpoint_natural_bounds
#print axioms EndpointRemainderBounds.endpoint_coefficient_bound
