import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Research components of the rank-(ab-a-b) circuit. The current local verification record
is supplied with this copy. These lemmas isolate the
last dual step and the even/odd weighted limiting determinant argument;
the polynomial interpolation and factorization hypotheses still need
formal proofs in the concrete tensor construction. -/

namespace OMA.DeficitTwoVandermonde

/-- The actual dual argument: if the incident constraints give two
coefficients per label, and the 2n evaluated basis vectors are independent,
the common moment-kernel tensor with a zero sum is zero. -/
theorem circuit_dual_zero {E K : Type*} [Fintype K]
    (q t : K → E → ℂ) (d : E → ℂ) (hd : ∀ e, d e ≠ 0)
    (hBasis : Function.Injective
      (fun A : K → ℂ × ℂ => fun e =>
        ∑ k, ((A k).1 * q k e + (A k).2 * t k e)))
    (w : K → E → ℂ)
    (hrep : ∀ k, ∃ a b : ℂ, ∀ e,
      d e * w k e = a * q k e + b * t k e)
    (hsum : ∀ e, ∑ k, w k e = 0) :
    ∀ k e, w k e = 0 := by
  classical
  choose a b hab using hrep
  let A : K → ℂ × ℂ := fun k => (a k, b k)
  let O : K → ℂ × ℂ := fun _ => (0, 0)
  have hAO : A = O := by
    apply hBasis
    funext e
    change (∑ k, (a k * q k e + b k * t k e)) =
      ∑ k : K, ((0 : ℂ) * q k e + 0 * t k e)
    calc
      (∑ k, (a k * q k e + b k * t k e)) =
          ∑ k, d e * w k e := by
        apply Finset.sum_congr rfl
        intro k _
        exact (hab k e).symm
      _ = d e * (∑ k, w k e) := (Finset.mul_sum _ _ _).symm
      _ = ∑ k : K, ((0 : ℂ) * q k e + 0 * t k e) := by
        rw [hsum e]
        simp
  intro k e
  have hk : (a k, b k) = ((0 : ℂ), (0 : ℂ)) := congrFun hAO k
  have ha : a k = 0 := congrArg Prod.fst hk
  have hb : b k = 0 := congrArg Prod.snd hk
  have hz : d e * w k e = 0 := by simpa [ha, hb] using hab k e
  exact (mul_eq_zero.mp hz).resolve_left (hd e)

/-- Equal-size weighted blocks: the two limiting coordinate maps force both
group sums to vanish. -/
theorem even_group_sums {V : Type*} [AddCommGroup V] (A B : V)
    (h : A + B = 0) (hB : B = 0) : A = 0 ∧ B = 0 := by
  exact ⟨by simpa [hB] using h, hB⟩

/-- For an odd number of labels, weights 0, 1, 2 give the displayed
relations. Two independent restrictions on the middle two-dimensional
summand then kill the singleton. -/
theorem odd_group_sums {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B C : V) (f g : V →ₗ[ℂ] ℂ)
    (h : A + B + C = 0) (h' : B + (C + C) = 0)
    (hf : f A = 0) (hg : g B = 0)
    (hsep : f C = 0 → g C = 0 → C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hB : B = -(C + C) := by
    calc
      B = (B + (C + C)) - (C + C) := by abel
      _ = -(C + C) := by rw [h']; simp
  have hA : A = C := by
    calc
      A = (A + B + C) - (B + C) := by abel
      _ = C := by rw [h, hB]; abel
  have hfc : f C = 0 := hA ▸ hf
  have hgc' : -(g C + g C) = 0 := by simpa [hB] using hg
  have hgc : g C = 0 := by
    linear_combination -(1 / 2 : ℂ) * hgc'
  have hc : C = 0 := hsep hfc hgc
  exact ⟨hA.trans hc, by simp [hB, hc], hc⟩

/-- The exact arithmetic endpoint for equal first two axes, before
translating from integer arithmetic to the original Nat.ceilDiv. -/
theorem square_band_iff (a c : ℤ) (ha : 4 ≤ a) :
    a*a*c ≤ (a*a-2*a)*(2*a+c-2) ↔ c ≤ (a-1)*(a-2) := by
  have hEq : (a*a-2*a)*(2*a+c-2)-a*a*c =
      2*a*((a-1)*(a-2)-c) := by ring
  constructor
  · intro h
    by_contra! hbad
    have hp : 0 < 2*a*(c-(a-1)*(a-2)) :=
      mul_pos (by omega) (sub_pos.mpr hbad)
    nlinarith only [hEq, h, hp]
  · intro h
    have hp : 0 ≤ 2*a*((a-1)*(a-2)-c) :=
      mul_nonneg (by omega) (sub_nonneg.mpr h)
    nlinarith only [hEq, hp]

end OMA.DeficitTwoVandermonde

#print axioms OMA.DeficitTwoVandermonde.circuit_dual_zero
#print axioms OMA.DeficitTwoVandermonde.even_group_sums
#print axioms OMA.DeficitTwoVandermonde.odd_group_sums
#print axioms OMA.DeficitTwoVandermonde.square_band_iff
