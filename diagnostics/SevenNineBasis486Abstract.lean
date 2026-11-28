import Mathlib

/-! A generic rowwise GF(2) tangent/action identity, avoiding the
large 567-by-625 packed integer matrix and its auxiliary column words. -/

namespace OMA.SevenNineBoolBridge

private def bit (b : Bool) : ℤ := if b then 1 else 0
private def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_cast (b : Bool) : ((bit b : ℤ) : ZMod 2) = fieldBit b := by
  cases b <;> rfl
private theorem bit_and (a b : Bool) : fieldBit (a && b) = fieldBit a * fieldBit b := by
  cases a <;> cases b <;> decide

private def xWords : Array ℕ := #[0x28, 0x5, 0x48, 0x19, 0x43, 0x21, 0x4, 0x2a, 0x11, 0x8, 0x10, 0x12, 0x15, 0x2, 0x30, 0x50, 0x40, 0x44, 0x60, 0x20, 0x1c, 0x14, 0x22, 0x42, 0x1]
private def yWords : Array ℕ := #[0xc4, 0x3, 0x80, 0x24, 0x54, 0x10, 0xa0, 0x15, 0x1a4, 0x41, 0x2, 0x100, 0x4e, 0x12, 0x20, 0x4, 0xc0, 0x113, 0x19, 0x1, 0x8, 0x34, 0x140, 0x188, 0xa8]
private def zWords : Array ℕ := #[0x14, 0x2, 0x81, 0x100, 0x1, 0x108, 0x124, 0x8, 0x40, 0x22, 0x101, 0x30, 0x160, 0x10, 0x90, 0x80, 0x8, 0x1c, 0x2, 0x88, 0x40, 0x20, 0xc0, 0x4, 0x3]

private def xB (t : Fin 25) (i : Fin 7) : Bool :=
  ((xWords[t.val]?.getD 0).testBit i.val)
private def yB (t : Fin 25) (j : Fin 9) : Bool :=
  ((yWords[t.val]?.getD 0).testBit j.val)
private def zB (t : Fin 25) (k : Fin 9) : Bool :=
  ((zWords[t.val]?.getD 0).testBit k.val)

private abbrev Rows := Fin 7 × Fin 9 × Fin 9
private abbrev Cols := Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))
private def prodFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A × B ≃ Fin (a*b) :=
  (f.prodCongr g).trans finProdFinEquiv
private def sumFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A ⊕ B ≃ Fin (a+b) :=
  (Equiv.sumCongr f g).trans finSumFinEquiv
private def colEquiv : Cols ≃ Fin 625 :=
  prodFin (Equiv.refl _) (sumFin (Equiv.refl _)
    (sumFin (Equiv.refl _) (Equiv.refl _)))

private def tangent : Matrix Rows Cols ℤ
  | (i,j,k),(t,.inl ii) => if ii=i then bit (yB t j) * bit (zB t k) else 0
  | (i,j,k),(t,.inr (.inl jj)) => if jj=j then bit (xB t i) * bit (zB t k) else 0
  | (i,j,k),(t,.inr (.inr kk)) => if kk=k then bit (xB t i) * bit (yB t j) else 0

private def actionZ (mask : ℕ) (i : Fin 7) (j k : Fin 9) : ZMod 2 :=
  ∑ t : Fin 25, (
    fieldBit (yB t j && zB t k && mask.testBit (t.val*25+i.val)) +
    fieldBit (xB t i && zB t k && mask.testBit (t.val*25+(7+j.val))) +
    fieldBit (xB t i && yB t j && mask.testBit (t.val*25+(16+k.val))))

private theorem colval1 (t : Fin 25) (i : Fin 7) :
    (colEquiv (t,.inl i)).val = t.val*25+i.val := by
  simp [colEquiv, prodFin, sumFin, finProdFinEquiv, finSumFinEquiv]
  omega
private theorem colval2 (t : Fin 25) (j : Fin 9) :
    (colEquiv (t,.inr (.inl j))).val = t.val*25+(7+j.val) := by
  simp [colEquiv, prodFin, sumFin, finProdFinEquiv, finSumFinEquiv]
  omega
private theorem colval3 (t : Fin 25) (k : Fin 9) :
    (colEquiv (t,.inr (.inr k))).val = t.val*25+(16+k.val) := by
  simp [colEquiv, prodFin, sumFin, finProdFinEquiv, finSumFinEquiv]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bridge (mask : ℕ) (i : Fin 7) (j k : Fin 9) :
    (∑ c : Cols,
      (((tangent (i,j,k) c : ℤ) : ZMod 2) *
        fieldBit (mask.testBit (colEquiv c).val))) =
      actionZ mask i j k := by
  simp [tangent, actionZ, Fintype.sum_prod_type, Fintype.sum_sum_type,
    apply_ite, Finset.sum_ite_eq', bit_cast, bit_and,
    colval1, colval2, colval3, mul_comm, mul_left_comm, mul_assoc, add_assoc]

private def rowEquiv : Rows ≃ Fin 567 :=
  prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))

private def packedA : Matrix (Fin 567) (Fin 625) ℤ :=
  fun r c => tangent (rowEquiv.symm r) (colEquiv.symm c)

private def mask486 : ℕ := 0x2000000000000008100800000000000000000000000000000000000000102000000000000000000000000000000000000000000008300000000000000
private instance : DecidableEq (ZMod 2) := ZMod.decidableEq 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct486Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask486 i j k =
        if 81*i.val+9*j.val+k.val = 486 then 1 else 0 := by
  decide +kernel

private def repack (T : Matrix Rows Cols ℤ)
    (er : Rows ≃ Fin 567) (ec : Cols ≃ Fin 625) :
    Matrix (Fin 567) (Fin 625) ℤ :=
  fun i j => T (er.symm i) (ec.symm j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem generic_basis (T : Matrix Rows Cols ℤ)
    (er : Rows ≃ Fin 567) (ec : Cols ≃ Fin 625)
    (mask : ℕ) (row : Fin 567)
    (h : ∀ r : Rows,
      (∑ c : Cols, ((T r c : ℤ) : ZMod 2) *
        fieldBit (mask.testBit (ec c).val)) =
      if er r = row then 1 else 0) :
    ∃ v : Fin 625 → ℤ,
      ((repack T er ec).map
        (Int.castRingHom (ZMod 2))).mulVec
        (fun j => (v j : ZMod 2)) =
      fun i => if i = row then 1 else 0 := by
  refine ⟨fun j => bit (mask.testBit j.val), ?_⟩
  funext i
  change (∑ j : Fin 625,
    ((T (er.symm i) (ec.symm j) : ℤ) : ZMod 2) *
      ((bit (mask.testBit j.val) : ℤ) : ZMod 2)) =
      (if i = row then 1 else 0)
  simp only [bit_cast]
  have he := ec.sum_comp (fun j : Fin 625 =>
    ((T (er.symm i) (ec.symm j) : ℤ) : ZMod 2) *
      fieldBit (mask.testBit j.val))
  simp only [Equiv.symm_apply_apply] at he
  rw [← he]
  simpa only [Equiv.apply_symm_apply] using h (er.symm i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem matrixBasis486 :
    ∃ v : Fin 625 → ℤ,
      (packedA.map (Int.castRingHom (ZMod 2))).mulVec
        (fun c => (v c : ZMod 2)) =
      fun r => if r.val = 486 then 1 else 0 := by
  have hb : ∀ r : Rows,
      (∑ c : Cols, ((tangent r c : ℤ) : ZMod 2) *
        fieldBit (mask486.testBit (colEquiv c).val)) =
      if rowEquiv r = (486 : Fin 567) then 1 else 0 := by
    intro r
    rcases r with ⟨i,j,k⟩
    rw [bridge]
    have hv : (rowEquiv (i,j,k)).val =
        81*i.val+9*j.val+k.val := by
      simp [rowEquiv, prodFin, finProdFinEquiv]
      omega
    have h486 : (486 : Fin 567).val = 486 := rfl
    simpa only [Fin.ext_iff, hv, h486] using direct486Z i j k
  obtain ⟨v, hv⟩ := generic_basis tangent rowEquiv colEquiv
    mask486 (486 : Fin 567) hb
  refine ⟨v, ?_⟩
  funext i
  have hi := congrFun hv i
  change (((packedA.map (Int.castRingHom (ZMod 2))).mulVec
      (fun j => (v j : ZMod 2))) i) = (if i = (486 : Fin 567) then 1 else 0) at hi
  have h486 : (486 : Fin 567).val = 486 := rfl
  simpa only [Fin.ext_iff, h486] using hi

#print axioms OMA.SevenNineBoolBridge.matrixBasis486

end OMA.SevenNineBoolBridge
