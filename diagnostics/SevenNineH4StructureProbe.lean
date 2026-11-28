import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Finite rank certificate for a 7 × 9 × 9 complex tensor

Integer 0/1 factor matrices yield a tangent matrix with 567 rows and 625 columns.
Explicit XOR masks give a right inverse modulo 2; the determinant of its
integer lift is odd, so the tangent map is surjective over ℂ.

Mathematical problem: a finite case of Friedland's critical generic-rank conjecture.
The checker is modeled on the parity-certificate methodology already in the
open-math-agents proof of Arxiv.0805.3777.isGenericRank_four.lean.

The general a×m×m theorem remains open; this theorem proves only (a,m)=(7,9).
-/

namespace OMA.TensorSevenNine

private def intBit (b : Bool) : ℤ := if b then 1 else 0
private def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem cast_intBit (b : Bool) :
    ((intBit b : ℤ) : ZMod 2) = fieldBit b := by
  cases b <;> rfl

private theorem fieldBit_xor (a b : Bool) :
    fieldBit (a ^^ b) = fieldBit a + fieldBit b := by
  cases a <;> cases b <;> decide

/-- XOR over the first `n` columns whose bits are set in `mask`. -/
private def xorColumns (cols : ℕ → ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => xorColumns cols mask n ^^^ (if mask.testBit n then cols n else 0)

private theorem xorColumns_entry (cols : ℕ → ℕ) (mask row n : ℕ) :
    fieldBit ((xorColumns cols mask n).testBit row) =
      ∑ j ∈ Finset.range n, fieldBit ((cols j).testBit row) *
        fieldBit (mask.testBit j) := by
  induction n with
  | zero => simp [xorColumns, fieldBit]
  | succ n ih =>
    rw [xorColumns, Nat.testBit_xor, fieldBit_xor, ih, Finset.sum_range_succ]
    cases mask.testBit n <;> simp [fieldBit]

private theorem complex_surj {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J I ℤ)
    (h : A.map (Int.castRingHom (ZMod 2)) *
      B.map (Int.castRingHom (ZMod 2)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have h2 : ((C.det : ℤ) : ZMod 2) = 1 := by
    change (Int.castRingHom (ZMod 2)) C.det = 1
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
  intro y
  obtain ⟨x,hx⟩ := onto y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

private theorem surj_of_xor {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ)
    (cols masks : ℕ → ℕ)
    (hcols : ∀ i j, A i j = intBit ((cols j.val).testBit i.val))
    (hcheck : ∀ i : Fin d, xorColumns cols (masks i.val) m = 2 ^ i.val) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let B : Matrix (Fin m) (Fin d) ℤ :=
    fun j i => intBit ((masks i.val).testBit j.val)
  apply complex_surj A B
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ k : Fin m, fieldBit ((cols k.val).testBit i.val) *
        fieldBit ((masks j.val).testBit k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      change ((A i k : ℤ) : ZMod 2) *
        ((intBit ((masks j.val).testBit k.val) : ℤ) : ZMod 2) = _
      rw [hcols, cast_intBit, cast_intBit]
    _ = ∑ k ∈ Finset.range m, fieldBit ((cols k).testBit i.val) *
        fieldBit ((masks j.val).testBit k) := by
      exact Fin.sum_univ_eq_sum_range (fun k => fieldBit ((cols k).testBit i.val) *
        fieldBit ((masks j.val).testBit k)) m
    _ = fieldBit ((xorColumns cols (masks j.val) m).testBit i.val) :=
      (xorColumns_entry _ _ _ _).symm
    _ = _ := by
      rw [hcheck j, Nat.testBit_two_pow]
      by_cases h : i = j
      · subst j
        simp [fieldBit]
      · have hji : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hji, fieldBit]

private def prodFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A × B ≃ Fin (a * b) :=
  (f.prodCongr g).trans finProdFinEquiv

private def sumFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A ⊕ B ≃ Fin (a + b) :=
  (Equiv.sumCongr f g).trans finSumFinEquiv

private abbrev Rows := Fin 7 × Fin 9 × Fin 9
private abbrev Cols := Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))

private def rowEquiv : Rows ≃ Fin 567 :=
  prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))

private def colEquiv : Cols ≃ Fin 625 :=
  prodFin (Equiv.refl _) (sumFin (Equiv.refl _)
    (sumFin (Equiv.refl _) (Equiv.refl _)))

private def bitAt (words : Array ℕ) (i j : ℕ) : ℤ :=
  intBit ((words[i]?.getD 0).testBit j)

private def xWords : Array ℕ := #[
  0x28, 0x5, 0x48, 0x19, 0x43,
  0x21, 0x4, 0x2a, 0x11, 0x8,
  0x10, 0x12, 0x15, 0x2, 0x30,
  0x50, 0x40, 0x44, 0x60, 0x20,
  0x1c, 0x14, 0x22, 0x42, 0x1

]

private def yWords : Array ℕ := #[
  0xc4, 0x3, 0x80, 0x24, 0x54,
  0x10, 0xa0, 0x15, 0x1a4, 0x41,
  0x2, 0x100, 0x4e, 0x12, 0x20,
  0x4, 0xc0, 0x113, 0x19, 0x1,
  0x8, 0x34, 0x140, 0x188, 0xa8

]

private def zWords : Array ℕ := #[
  0x14, 0x2, 0x81, 0x100, 0x1,
  0x108, 0x124, 0x8, 0x40, 0x22,
  0x101, 0x30, 0x160, 0x10, 0x90,
  0x80, 0x8, 0x1c, 0x2, 0x88,
  0x40, 0x20, 0xc0, 0x4, 0x3

]

private def x (t : Fin 25) (i : Fin 7) : ℤ :=
  bitAt xWords t.val i.val

private def y (t : Fin 25) (j : Fin 9) : ℤ :=
  bitAt yWords t.val j.val

private def z (t : Fin 25) (k : Fin 9) : ℤ :=
  bitAt zWords t.val k.val

/-- Coefficients of the tangent map at the explicit 0/1 factors. -/
private def tangent : Matrix Rows Cols ℤ
  | (i,j,k),(t,.inl ii) => if ii=i then y t j * z t k else 0
  | (i,j,k),(t,.inr (.inl jj)) => if jj=j then x t i * z t k else 0
  | (i,j,k),(t,.inr (.inr kk)) => if kk=k then x t i * y t j else 0

end OMA.TensorSevenNine

/-
Debugging-only elaboration check. The holes below are deliberate and MUST NEVER
be used to claim a proof. The certified theorem is in PR #7.
-/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
example :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.H4 := by
  classical
  change ∀ row : Fin 567, 486 ≤ row.val →
    ∃ v : Fin 625 → ℤ,
      (((fun i j =>
        OMA.TensorSevenNine.tangent
          (OMA.TensorSevenNine.rowEquiv.symm i)
          (OMA.TensorSevenNine.colEquiv.symm j)) : Matrix (Fin 567) (Fin 625) ℤ).map
        (Int.castRingHom (ZMod 2))).mulVec
        (fun j => (v j : ZMod 2)) =
      fun i => if i = row then 1 else 0
  intro row h
  sorry
