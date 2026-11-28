import Mathlib

/-!
# Linear dimension obstruction to a seven-slice width-2 cross-block

The issue is mathematical, not numerical: a fixed set of six rank-one
points has only 24 variation parameters in the two size-2 axes, whereas
a 7×2×2 target tensor has 28 independent coefficients.

This obstruction rules out an attempted one-step Cross(7,2,6) growth
argument. It does NOT rule out other constructions or prove the entire
generic-rank conjecture.
-/

namespace OMA.SevenCrossObstruction

/-- A 28-coordinate complex vector space cannot be the image of a
24-coordinate vector space under a linear map. -/
theorem no_28_by_24_surjection (A : Matrix (Fin 28) (Fin 24) ℂ) :
    ¬ Function.Surjective A.mulVec := by
  intro hs
  have hls : Function.Surjective A.mulVecLin := by
    simpa only [Matrix.coe_mulVecLin] using hs
  have hdim := LinearMap.finrank_le_finrank_of_surjective hls
  have h28 : Module.finrank ℂ (Fin 28 → ℂ) = 28 := by
    simp
  have h24 : Module.finrank ℂ (Fin 24 → ℂ) = 24 := by
    simp
  rw [h28, h24] at hdim
  omega

/-- The seven-slice critical ceiling changes by only six when passing
from 83 to 85, unlike the eventual seven-per-two-dimensions growth. -/
def critical7 (m : ℕ) : ℕ :=
  7*m*m ⌈/⌉ (7+2*m-2)

theorem critical_odd_transition :
    critical7 83 = 283 ∧ critical7 85 = 289 ∧ critical7 87 = 296 := by
  decide +kernel

/-- The six-point cross hypothesis at seven first-axis coordinates.
The two variation vectors have dimension 6×2×2 = 24. -/
def CrossSevenTwoSix : Prop :=
  ∃ x1 x2 : Fin 6 → Fin 7 → ℂ,
    ∃ y z : Fin 6 → Fin 2 → ℂ,
      ∀ T : Fin 7 → Fin 2 → Fin 2 → ℂ,
        ∃ v w : Fin 6 → Fin 2 → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (x2 t i * (v t j * z t k) +
              x1 t i * (y t j * w t k))

/-- The obvious six-point adaptation cannot span the 7×2×2 cross
tensor. No assumption about any special values of its coefficients. -/
theorem no_cross_seven_two_six : ¬ CrossSevenTwoSix := by
  rintro ⟨x1, x2, y, z, hw⟩
  let A : Matrix (Fin 7 × Fin 2 × Fin 2)
      (Fin 6 × (Fin 2 ⊕ Fin 2)) ℂ :=
    fun (i,j,k) (t,d) =>
      match d with
      | .inl jj => if jj=j then x2 t i * z t k else 0
      | .inr kk => if kk=k then x1 t i * y t j else 0
  have onto : Function.Surjective A.mulVec := by
    intro T
    obtain ⟨v,w,hv⟩ := hw (fun i j k => T (i,j,k))
    refine ⟨fun (t,d) => d.elim (v t) (w t), ?_⟩
    funext ⟨i,j,k⟩
    change (∑ q : Fin 6 × (Fin 2 ⊕ Fin 2),
      A (i,j,k) q * q.2.elim (v q.1) (w q.1)) = T (i,j,k)
    calc
      _ = ∑ t : Fin 6,
          (x2 t i * (v t j * z t k) +
            x1 t i * (y t j * w t k)) := by
          simp [A, Fintype.sum_prod_type, Fintype.sum_sum_type,
            apply_ite, Finset.sum_ite_eq', mul_comm, add_assoc]
          apply Finset.sum_congr rfl
          intro t _
          ring
      _ = T (i,j,k) := (hv i j k).symm
  have hlin : Function.Surjective A.mulVecLin := by
    simpa only [Matrix.coe_mulVecLin] using onto
  have dimBound := LinearMap.finrank_le_finrank_of_surjective hlin
  have hrows : Module.finrank ℂ
      ((Fin 7 × Fin 2 × Fin 2) → ℂ) = 28 := by
    simp [Module.finrank_pi]
  have hcols : Module.finrank ℂ
      ((Fin 6 × (Fin 2 ⊕ Fin 2)) → ℂ) = 24 := by
    simp [Module.finrank_pi]
  rw [hrows, hcols] at dimBound
  omega

/-- General cross-block spanning condition for tensor dimensions a×h×h
with e rank-one summands and only the two h-coordinate variations. -/
def CrossGeneral (a h e : ℕ) : Prop :=
  ∃ x1 x2 : Fin e → Fin a → ℂ,
    ∃ y z : Fin e → Fin h → ℂ,
      ∀ T : Fin a → Fin h → Fin h → ℂ,
        ∃ v w : Fin e → Fin h → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (x2 t i * (v t j * z t k) +
              x1 t i * (y t j * w t k))

/-- A necessary dimension-count inequality for the general Cross
hypothesis. The proof uses only linearity and finrank monotonicity under
surjective linear maps; no generic-rank conjecture is assumed. -/
theorem cross_dimension_necessary (a h e : ℕ)
    (hc : CrossGeneral a h e) : a*h*h ≤ 2*e*h := by
  obtain ⟨x1, x2, y, z, hw⟩ := hc
  let A : Matrix (Fin a × Fin h × Fin h)
      (Fin e × (Fin h ⊕ Fin h)) ℂ :=
    fun (i,j,k) (t,d) =>
      match d with
      | .inl jj => if jj=j then x2 t i * z t k else 0
      | .inr kk => if kk=k then x1 t i * y t j else 0
  have onto : Function.Surjective A.mulVec := by
    intro T
    obtain ⟨v,w,hv⟩ := hw (fun i j k => T (i,j,k))
    refine ⟨fun (t,d) => d.elim (v t) (w t), ?_⟩
    funext ⟨i,j,k⟩
    change (∑ q : Fin e × (Fin h ⊕ Fin h),
      A (i,j,k) q * q.2.elim (v q.1) (w q.1)) = T (i,j,k)
    calc
      _ = ∑ t : Fin e,
          (x2 t i * (v t j * z t k) +
            x1 t i * (y t j * w t k)) := by
          simp [A, Fintype.sum_prod_type, Fintype.sum_sum_type,
            apply_ite, Finset.sum_ite_eq', mul_comm, add_assoc]
          apply Finset.sum_congr rfl
          intro t _
          ring
      _ = T (i,j,k) := (hv i j k).symm
  have hlin : Function.Surjective A.mulVecLin := by
    simpa only [Matrix.coe_mulVecLin] using onto
  have dimBound := LinearMap.finrank_le_finrank_of_surjective hlin
  have hrows : Module.finrank ℂ
      ((Fin a × Fin h × Fin h) → ℂ) = a*h*h := by
    simp [Module.finrank_pi]
    ring
  have hcols : Module.finrank ℂ
      ((Fin e × (Fin h ⊕ Fin h)) → ℂ) = 2*e*h := by
    simp [Module.finrank_pi]
    ring
  rw [hrows, hcols] at dimBound
  exact dimBound

/-- Width-two cross spanning needs at least as many summands
as first-axis coordinates. The previously Lean-verified Cross(a,2,a)
construction is therefore dimension-optimal within this ansatz. -/
theorem cross_two_lower_bound (a e : ℕ)
    (hc : CrossGeneral a 2 e) : a ≤ e := by
  have h := cross_dimension_necessary a 2 e hc
  omega

#print axioms OMA.SevenCrossObstruction.cross_two_lower_bound

#print axioms OMA.SevenCrossObstruction.cross_dimension_necessary

#print axioms OMA.SevenCrossObstruction.no_cross_seven_two_six

#print axioms OMA.SevenCrossObstruction.no_28_by_24_surjection
#print axioms OMA.SevenCrossObstruction.critical_odd_transition

end OMA.SevenCrossObstruction
