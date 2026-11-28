import Mathlib

/-!
# Cross-block tangent certificate for the seven-slice square family

A concrete 28×28 integer matrix, from the proposed Cross(7,2,7) witness,
has a right inverse over ZMod 3. The inverse rows are stored in base 3.

Independent exact arithmetic check:
det(A) = -640000, det(A) mod 3 = 2,
A * B = identity mod 3.

This diagnostic must still pass Lean; it does not by itself prove
the remaining 7×m×m family or Friedland's general conjecture.
-/

namespace OMA.CrossSevenGF3

private def prodFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A × B ≃ Fin (a*b) :=
  (f.prodCongr g).trans finProdFinEquiv

private def sumFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A ⊕ B ≃ Fin (a+b) :=
  (Equiv.sumCongr f g).trans finSumFinEquiv

private abbrev Rows := Fin 7 × Fin 2 × Fin 2
private abbrev Cols := Fin 7 × (Fin 2 ⊕ Fin 2)
private def rowEquiv : Rows ≃ Fin 28 :=
  prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))
private def colEquiv : Cols ≃ Fin 28 :=
  prodFin (Equiv.refl _) (sumFin (Equiv.refl _) (Equiv.refl _))

private def x₁ (t i : Fin 7) : ℤ := if t=i then 1 else 0
private def x₂ (t i : Fin 7) : ℤ :=
  if i.val = (t.val+1)%7 ∨ i.val = (t.val+6)%7 then 1 else 0
private def y (t : Fin 7) (j : Fin 2) : ℤ :=
  if j = 0 then 1 else t.val
private def z (t : Fin 7) (k : Fin 2) : ℤ :=
  if k = 0 then 1 else t.val

/-- The cross-block tangent linear map, ordered by rowEquiv and colEquiv. -/
private def tangent : Matrix (Fin 28) (Fin 28) ℤ :=
  fun row col =>
    let ijk := rowEquiv.symm row
    let td := colEquiv.symm col
    match td.2 with
    | .inl j => if j = ijk.2.1 then x₂ td.1 ijk.1 * z td.1 ijk.2.2 else 0
    | .inr k => if k = ijk.2.2 then x₁ td.1 ijk.1 * y td.1 ijk.2.1 else 0

/-- Each inverse row is a 28-digit base-three integer. -/
private def inverseRows : Array ℕ := #[
  10167463319472,
  10167463313316,
  174339613720,
  393690,
  196884,
  27,
  20334960108144,
  23917032,
  23917518,
  23914845,
  3271819824,
  354321,
  1894383774,
  3271878846,
  209221949025,
  209213444025,
  104622663906,
  38263752,
  7627879420470,
  15252357231441,
  15252615511767,
  15251194969974,
  62800383033,
  188324621406,
  244074908115,
  63,
  5368614859800,
  16099904121210
]
private def inverse : Matrix (Fin 28) (Fin 28) ℤ :=
  fun row col => (((inverseRows[row.val]?.getD 0) / 3 ^ col.val) % 3 : ℤ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem certificate :
    tangent.map (Int.castRingHom (ZMod 3)) *
      inverse.map (Int.castRingHom (ZMod 3)) = 1 := by
  apply Matrix.ext
  intro row col
  have verified :
      ∀ r c : Fin 28,
      (tangent.map (Int.castRingHom (ZMod 3)) *
        inverse.map (Int.castRingHom (ZMod 3))) r c =
        (1 : Matrix (Fin 28) (Fin 28) (ZMod 3)) r c := by
    decide +kernel
  exact verified row col

/-- A nonzero mod-three determinant of the integer square matrix
    forces invertibility over complex numbers. -/
private theorem complex_surj (A B : Matrix (Fin 28) (Fin 28) ℤ)
    (h : A.map (Int.castRingHom (ZMod 3)) *
      B.map (Int.castRingHom (ZMod 3)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have h2 : ((C.det : ℤ) : ZMod 3) = 1 := by
    change (Int.castRingHom (ZMod 3)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply,
      show C = A * B from rfl, Matrix.map_mul, h, Matrix.det_one]
  have hn : C.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at h2
    exact zero_ne_one h2
  have hu : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hn
  have onto : Function.Surjective (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro v
  obtain ⟨w,hw⟩ := onto v
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec w, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hw

/-- The 7×2×2 cross-block tangent matrix is surjective over complex numbers. -/
theorem cross_tangent_surjective :
    Function.Surjective (tangent.map (Int.castRingHom ℂ)).mulVec :=
  complex_surj tangent inverse certificate

#print axioms OMA.CrossSevenGF3.cross_tangent_surjective

end OMA.CrossSevenGF3
