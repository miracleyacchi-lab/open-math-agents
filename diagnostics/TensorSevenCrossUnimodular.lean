import Mathlib

/-!
A 7 × 2 × 2 cross-sector witness with an *integral* inverse.

Split the first dimension as 7 = 3 + 2 + 2.  The 3-block has
integer tangent matrix determinant 1, and each 2-block has determinant -1.
The full 28 × 28 cross-sector matrix therefore has determinant 1.
Unlike a finite-field certificate, its full right inverse is integral.

The packed 28-column and signed inverse data were independently reconstructed
and checked in Python / exact integer arithmetic. This Lean source is a
candidate until a Lean kernel check has been executed.
-/

namespace TensorSevenCrossUnimodular

private def bit (b : Bool) : ℤ := if b then 1 else 0
private def bitAt (words : Array ℕ) (i j : ℕ) : ℤ :=
  bit ((words[i]?.getD 0).testBit j)
private def signedAt (positive negative : Array ℕ) (i j : ℕ) : ℤ :=
  bitAt positive i j - bitAt negative i j

private def x1Words : Array ℕ := #[
  0x4, 0x2, 0x1, 0x8, 0x8, 0x20, 0x20
]
private def x2Words : Array ℕ := #[
  0x6, 0x5, 0x3, 0x10, 0x10, 0x40, 0x40
]
private def yWords : Array ℕ := #[
  0x2, 0x1, 0x3, 0x1, 0x2, 0x1, 0x2
]
private def zWords : Array ℕ := #[
  0x2, 0x1, 0x3, 0x1, 0x2, 0x1, 0x2
]
private def positiveInverse : Array ℕ := #[
  0x200, 0x80, 0x409, 0x840, 0x100, 0x106, 0x18, 0x28, 0x42, 0x40, 0x9, 0x8, 0x10000, 0x40000, 0x1000, 0x2000, 0x20000, 0x80000, 0x4000, 0x8000, 0x1000000, 0x4000000, 0x100000, 0x200000, 0x2000000, 0x8000000, 0x400000, 0x800000
]
private def negativeInverse : Array ℕ := #[
  0x0, 0x40, 0x106, 0x80, 0x0, 0x9, 0x42, 0x242, 0x8, 0x0, 0x142, 0x40, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0
]
private def columns : Array ℕ := #[
  0x220, 0x880, 0x400, 0x800, 0x101, 0x404, 0x10, 0x20, 0x33, 0xcc, 0x5, 0xa, 0x10000, 0x40000, 0x1000, 0x2000, 0x20000, 0x80000, 0x4000, 0x8000, 0x1000000, 0x4000000, 0x100000, 0x200000, 0x2000000, 0x8000000, 0x400000, 0x800000
]

private def x1 (t i : Fin 7) : ℤ := bitAt x1Words t.val i.val
private def x2 (t i : Fin 7) : ℤ := bitAt x2Words t.val i.val
private def y (t : Fin 7) (j : Fin 2) : ℤ := bitAt yWords t.val j.val
private def z (t : Fin 7) (k : Fin 2) : ℤ := bitAt zWords t.val k.val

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

private def tangent : Matrix Rows Cols ℤ
  | (i,j,k),(t,.inl jj) => if jj=j then x2 t i * z t k else 0
  | (i,j,k),(t,.inr kk) => if kk=k then x1 t i * y t j else 0

private def A : Matrix (Fin 28) (Fin 28) ℤ :=
  fun i j => tangent (rowEquiv.symm i) (colEquiv.symm j)
private def B : Matrix (Fin 28) (Fin 28) ℤ :=
  fun j i => signedAt positiveInverse negativeInverse j.val i.val

/- A check that all 28 packed tangent columns match the integer factors. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem column_identity :
    ∀ i j : Fin 28, A i j = bitAt columns j.val i.val := by
  decide +kernel

/- The main *integral*, not merely finite-field, right-inverse identity. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem integral_right_inverse : A * B = 1 := by
  ext i j
  have h : ∀ r c : Fin 28,
      (A * B) r c = (1 : Matrix (Fin 28) (Fin 28) ℤ) r c := by
    decide +kernel
  exact h i j

private theorem onto :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  intro target
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec target, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, integral_right_inverse]
  simp

private theorem tangent_onto :
    Function.Surjective (tangent.map (Int.castRingHom ℂ)).mulVec := by
  intro T
  obtain ⟨v,hv⟩ := onto (fun i => T (rowEquiv.symm i))
  refine ⟨fun j => v (colEquiv j), ?_⟩
  funext i
  have h := congrFun hv (rowEquiv i)
  change (∑ j : Fin 28, ((A (rowEquiv i) j : ℤ) : ℂ) * v j) =
    T (rowEquiv.symm (rowEquiv i)) bitAt h
  change (∑ j : Cols, ((tangent i j : ℤ) : ℂ) * v (colEquiv j)) = T i
  have he := colEquiv.sum_comp
    (fun j : Fin 28 => ((tangent i (colEquiv.symm j) : ℤ) : ℂ) * v j)
  simp only [Equiv.symm_apply_apply] bitAt he
  rw [he]
  simpa only [A, Equiv.symm_apply_apply] using h

/-- Cross-sector hypothesis for seven first-axis coordinates, width two,
with exactly seven extra rank-one summands. -/
theorem witness :
    ∃ X1 X2 : Fin 7 → Fin 7 → ℂ,
    ∃ Y Z : Fin 7 → Fin 2 → ℂ,
      ∀ T : Fin 7 → Fin 2 → Fin 2 → ℂ,
        ∃ V W : Fin 7 → Fin 2 → ℂ,
          ∀ i j k, T i j k = ∑ t,
            (X2 t i * (V t j * Z t k) + X1 t i * (Y t j * W t k)) := by
  refine ⟨fun t i => (x1 t i : ℂ), fun t i => (x2 t i : ℂ),
    fun t j => (y t j : ℂ), fun t k => (z t k : ℂ), ?_⟩
  intro T
  obtain ⟨b,hb⟩ := tangent_onto (fun (i,j,k) => T i j k)
  refine ⟨fun t j => b (t,.inl j), fun t k => b (t,.inr k), ?_⟩
  intro i j k
  refine (congrFun hb (i,j,k)).symm.trans ?_
  change (∑ q : Cols, ((tangent (i,j,k) q : ℤ) : ℂ) * b q) = _
  simp [tangent, Fintype.sum_prod_type, Fintype.sum_sum_type,
    apply_ite, Finset.sum_ite_eq', mul_comm, mul_assoc, add_assoc]
  apply Finset.sum_congr rfl
  intro t _
  ring

#print axioms TensorSevenCrossUnimodular.witness

end TensorSevenCrossUnimodular
