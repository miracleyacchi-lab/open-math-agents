import TensorSevenNineCore
import TensorSevenNineSlice_0
import TensorSevenNineSlice_1
import TensorSevenNineSlice_2
import TensorSevenNineSlice_3
import TensorSevenNineSlice_4
import TensorSevenNineSlice_5
import TensorSevenNineSlice_6

namespace OMA.TensorSevenNine

private theorem column_identity :
    ∀ i : Fin 567, ∀ j : Fin 625,
      tangent (rowEquiv.symm i) (colEquiv.symm j) =
        intBit ((colWord j.val).testBit i.val) := by
  intro idx col
  obtain ⟨⟨i,j,k⟩,rfl⟩ := rowEquiv.surjective idx
  have hi_cases :
      i = (0 : Fin 7) ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
      i = 4 ∨ i = 5 ∨ i = 6 := by
    omega
  rcases hi_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst i
    simpa only [Equiv.symm_apply_apply] using slice_column_0 j k col
  · subst i
    simpa only [Equiv.symm_apply_apply] using slice_column_1 j k col
  · subst i
    simpa only [Equiv.symm_apply_apply] using slice_column_2 j k col
  · subst i
    simpa only [Equiv.symm_apply_apply] using slice_column_3 j k col
  · subst i
    simpa only [Equiv.symm_apply_apply] using slice_column_4 j k col
  · subst i
    simpa only [Equiv.symm_apply_apply] using slice_column_5 j k col
  · subst i
    simpa only [Equiv.symm_apply_apply] using slice_column_6 j k col

private theorem inverse_certificate :
    ∀ i : Fin 567, xorColumns colWord (rightMask i.val) 625 =
      2 ^ i.val := by
  intro idx
  obtain ⟨⟨i,j,k⟩,rfl⟩ := rowEquiv.surjective idx
  have hi_cases :
      i = (0 : Fin 7) ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
      i = 4 ∨ i = 5 ∨ i = 6 := by
    omega
  rcases hi_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst i
    exact slice_inverse_0 j k
  · subst i
    exact slice_inverse_1 j k
  · subst i
    exact slice_inverse_2 j k
  · subst i
    exact slice_inverse_3 j k
  · subst i
    exact slice_inverse_4 j k
  · subst i
    exact slice_inverse_5 j k
  · subst i
    exact slice_inverse_6 j k

private theorem tangent_surj :
    Function.Surjective (tangent.map (Int.castRingHom ℂ)).mulVec := by
  let A : Matrix (Fin 567) (Fin 625) ℤ :=
    fun i j => tangent (rowEquiv.symm i) (colEquiv.symm j)
  have hs : Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec :=
    surj_of_xor A colWord rightMask column_identity inverse_certificate
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (rowEquiv.symm i))
  refine ⟨fun j => v (colEquiv j), ?_⟩
  funext i
  have h := congrFun hv (rowEquiv i)
  change (∑ j : Fin 625, ((A (rowEquiv i) j : ℤ) : ℂ) * v j) =
    T (rowEquiv.symm (rowEquiv i)) at h
  change (∑ j : Cols, ((tangent i j : ℤ) : ℂ) * v (colEquiv j)) = T i
  have he := colEquiv.sum_comp
    (fun j : Fin 625 => ((tangent i (colEquiv.symm j) : ℤ) : ℂ) * v j)
  simp only [Equiv.symm_apply_apply] at he
  rw [he]
  simpa only [A, Equiv.symm_apply_apply] using h

/-- A full tangent spanning witness for the 7 × 9 × 9 format. -/
theorem complex_witness :
    ∃ X : Fin 25 → Fin 7 → ℂ,
    ∃ Y Z : Fin 25 → Fin 9 → ℂ,
      ∀ T : Fin 7 → Fin 9 → Fin 9 → ℂ,
        ∃ U : Fin 25 → Fin 7 → ℂ,
        ∃ V W : Fin 25 → Fin 9 → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (U t i * (Y t j * Z t k) +
              X t i * (V t j * Z t k) +
              X t i * (Y t j * W t k)) := by
  refine ⟨fun t i => (x t i : ℂ), fun t j => (y t j : ℂ),
    fun t k => (z t k : ℂ), ?_⟩
  intro T
  obtain ⟨b,hb⟩ := tangent_surj (fun (i,j,k) => T i j k)
  refine ⟨fun t i => b (t,.inl i),
    fun t j => b (t,.inr (.inl j)),
    fun t k => b (t,.inr (.inr k)), ?_⟩
  intro i j k
  refine (congrFun hb (i,j,k)).symm.trans ?_
  change (∑ t : Cols, ((tangent (i,j,k) t : ℤ) : ℂ)*b t) = _
  simp [tangent, Fintype.sum_prod_type, Fintype.sum_sum_type,
    apply_ite, Finset.sum_ite_eq', mul_comm, add_assoc]
  apply Finset.sum_congr rfl
  intro t _
  ring

end OMA.TensorSevenNine

/-- Complex tangent surjectivity for the concrete 7 × 9 × 9 format,
independently of a reduction extending the present square-family hypothesis. -/
namespace TensorSquareExtra

theorem bounded_7_9 :
    let r := 7*9*9 ⌈/⌉ (7+9+9-2)
    let D := 2*(7*9*9)+1
    ∃ x : Fin r → Fin 7 → Fin D,
    ∃ y z : Fin r → Fin 9 → Fin D,
      ∀ T : Fin 7 → Fin 9 → Fin 9 → ℂ,
        ∃ u : Fin r → Fin 7 → ℂ,
        ∃ v w : Fin r → Fin 9 → ℂ,
          ∀ i j k, T i j k = ∑ t,
            (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
             ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
             ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k)) := by
  exact CriticalReduction.bounded_of_witness
    OMA.TensorSevenNine.complex_witness

end TensorSquareExtra
/-! The explicit 7×9×9 certificate proves the isolated R2 finite step. -/
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.H1 := by
  exact TensorSquareExtra.bounded_7_9

#print axioms OMA.solution
