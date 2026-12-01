import Mathlib

/-!
# Exact 28 × 28 binary cross-sector certificate for 7 × 2 × 2 tensor blocks.

Seven rank-one generators, whose two selected factor variations produce
28 directions. A mod-2 right inverse proves surjectivity over ℂ.
This only supplies the CROSS hypothesis in a block-growth argument, not a
proof of the full Friedland conjecture.
-/

namespace TensorSevenCross

private def bit (b : Bool) : ℤ := if b then 1 else 0
private def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem cast_bit (b : Bool) : ((bit b : ℤ) : ZMod 2) = fieldBit b := by
  cases b <;> rfl

private theorem fieldBit_xor (a b : Bool) :
    fieldBit (a ^^ b) = fieldBit a + fieldBit b := by
  cases a <;> cases b <;> decide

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
    (hcols : ∀ i j, A i j = bit ((cols j.val).testBit i.val))
    (hcheck : ∀ i : Fin d, xorColumns cols (masks i.val) m = 2 ^ i.val) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let B : Matrix (Fin m) (Fin d) ℤ :=
    fun j i => bit ((masks i.val).testBit j.val)
  apply complex_surj A B
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ k : Fin m, fieldBit ((cols k.val).testBit i.val) *
        fieldBit ((masks j.val).testBit k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      change ((A i k : ℤ) : ZMod 2) *
        ((bit ((masks j.val).testBit k.val) : ℤ) : ZMod 2) = _
      rw [hcols, cast_bit, cast_bit]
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

private abbrev Rows := Fin 7 × Fin 2 × Fin 2
private abbrev Cols := Fin 7 × (Fin 2 ⊕ Fin 2)

private def rowEquiv : Rows ≃ Fin 28 :=
  prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))

private def colEquiv : Cols ≃ Fin 28 :=
  prodFin (Equiv.refl _) (sumFin (Equiv.refl _) (Equiv.refl _))

private def bitAt (words : Array ℕ) (i j : ℕ) : ℤ :=
  bit ((words[i]?.getD 0).testBit j)

private def x1Words : Array ℕ := #[
  0x2c, 0x77, 0x2e, 0x78, 0x72, 0x26, 0x5
]
private def x2Words : Array ℕ := #[
  0x6c, 0x47, 0x50, 0xf, 0x40, 0x65, 0x1f
]
private def yWords : Array ℕ := #[
  0x3, 0x2, 0x1, 0x3, 0x3, 0x1, 0x1
]
private def zWords : Array ℕ := #[
  0x1, 0x3, 0x3, 0x3, 0x2, 0x2, 0x2
]
private def columnWords : Array ℕ := #[
  0x1101100, 0x4404400, 0x505500, 0xa0aa00, 0x3000333, 0xc000ccc, 0x4440444, 0x8880888, 0x3030000, 0xc0c0000, 0x101110, 0x202220, 0x3333, 0xcccc, 0x5555000, 0xaaaa000, 0x2000000, 0x8000000, 0x5550050, 0xaaa00a0, 0x2200202, 0x8800808, 0x100110, 0x200220, 0x22222, 0x88888, 0x101, 0x202
]
private def rightMasks : Array ℕ := #[
  0xc50f5d1, 0xc900411, 0xf57c6d5, 0xf9b0419, 0xc11811, 0xc010411, 0x3fe6826, 0xf318411, 0x850f5d1, 0x4900411, 0x2c33e55, 0xe030c99, 0x400400, 0x800800, 0x37b3437, 0x3b80800, 0x5411101, 0x5810c11, 0xfd29a86, 0xf118491, 0x8d1edc0, 0x8110000, 0x1791677, 0x1ba0880, 0xc11c10, 0x10000, 0xc11c17, 0x20000
]

private def x1 (t : Fin 7) (i : Fin 7) : ℤ := bitAt x1Words t.val i.val
private def x2 (t : Fin 7) (i : Fin 7) : ℤ := bitAt x2Words t.val i.val
private def y (t : Fin 7) (j : Fin 2) : ℤ := bitAt yWords t.val j.val
private def z (t : Fin 7) (k : Fin 2) : ℤ := bitAt zWords t.val k.val

private def tangent : Matrix Rows Cols ℤ
  | (i,j,k),(t,.inl jj) => if jj=j then x2 t i * z t k else 0
  | (i,j,k),(t,.inr kk) => if kk=k then x1 t i * y t j else 0

private def colWord (j : ℕ) : ℕ := columnWords[j]?.getD 0
private def rightMask (i : ℕ) : ℕ := rightMasks[i]?.getD 0

set_option maxRecDepth 10000 in
private theorem column_identity :
    ∀ i : Fin 28, ∀ j : Fin 28,
      tangent (rowEquiv.symm i) (colEquiv.symm j) =
        bit ((colWord j.val).testBit i.val) := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem inverse_certificate :
    ∀ i : Fin 28,
      xorColumns colWord (rightMask i.val) 28 = 2 ^ i.val := by
  decide +kernel

private theorem tangent_surjective :
    Function.Surjective (tangent.map (Int.castRingHom ℂ)).mulVec := by
  let A : Matrix (Fin 28) (Fin 28) ℤ :=
    fun i j => tangent (rowEquiv.symm i) (colEquiv.symm j)
  have hs : Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec :=
    surj_of_xor A colWord rightMask column_identity inverse_certificate
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (rowEquiv.symm i))
  refine ⟨fun j => v (colEquiv j), ?_⟩
  funext i
  have h := congrFun hv (rowEquiv i)
  change (∑ j : Fin 28, ((A (rowEquiv i) j : ℤ) : ℂ) * v j) =
    T (rowEquiv.symm (rowEquiv i)) at h
  change (∑ j : Cols, ((tangent i j : ℤ) : ℂ) * v (colEquiv j)) = T i
  have he := colEquiv.sum_comp
    (fun j : Fin 28 => ((tangent i (colEquiv.symm j) : ℤ) : ℂ) * v j)
  simp only [Equiv.symm_apply_apply] at he
  rw [he]
  simpa only [A, Equiv.symm_apply_apply] using h

/-- The CROSS hypothesis needed by a block-growth argument for first dimension 7,
    block width 2, with seven new rank-one summands. -/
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
  obtain ⟨b,hb⟩ := tangent_surjective (fun (i,j,k) => T i j k)
  refine ⟨fun t j => b (t,.inl j), fun t k => b (t,.inr k), ?_⟩
  intro i j k
  refine (congrFun hb (i,j,k)).symm.trans ?_
  change (∑ q : Cols, ((tangent (i,j,k) q : ℤ) : ℂ) * b q) = _
  simp [tangent, Fintype.sum_prod_type, Fintype.sum_sum_type,
    apply_ite, Finset.sum_ite_eq', mul_comm, mul_assoc, add_assoc]

end TensorSevenCross
