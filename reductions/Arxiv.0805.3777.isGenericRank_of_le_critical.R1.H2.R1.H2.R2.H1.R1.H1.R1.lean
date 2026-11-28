import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-! Exactly partitions the first 162 right-inverse basis targets into
two 81-row groups. Each hypothesis uses the same concrete integer matrix;
this implication adds no new axiom and does not weaken the parent H1. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  let xx : Array ℕ := #[0x28, 0x5, 0x48, 0x19, 0x43, 0x21, 0x4, 0x2a, 0x11, 0x8, 0x10, 0x12, 0x15, 0x2, 0x30, 0x50, 0x40, 0x44, 0x60, 0x20, 0x1c, 0x14, 0x22, 0x42, 0x1]
  let yy : Array ℕ := #[0xc4, 0x3, 0x80, 0x24, 0x54, 0x10, 0xa0, 0x15, 0x1a4, 0x41, 0x2, 0x100, 0x4e, 0x12, 0x20, 0x4, 0xc0, 0x113, 0x19, 0x1, 0x8, 0x34, 0x140, 0x188, 0xa8]
  let zz : Array ℕ := #[0x14, 0x2, 0x81, 0x100, 0x1, 0x108, 0x124, 0x8, 0x40, 0x22, 0x101, 0x30, 0x160, 0x10, 0x90, 0x80, 0x8, 0x1c, 0x2, 0x88, 0x40, 0x20, 0xc0, 0x4, 0x3]
  let bit : Array ℕ → ℕ → ℕ → ℤ := fun arr t i =>
    if (arr[t]?.getD 0).testBit i then 1 else 0
  let E : (Fin 7 × Fin 9 × Fin 9) ≃ Fin 567 :=
    ((Equiv.refl (Fin 7)).prodCongr
      (finProdFinEquiv : (Fin 9 × Fin 9) ≃ Fin 81)).trans
      (finProdFinEquiv : (Fin 7 × Fin 81) ≃ Fin 567)
  let e : (Fin 7 ⊕ (Fin 9 ⊕ Fin 9)) ≃ Fin 25 :=
    (Equiv.sumCongr (Equiv.refl (Fin 7))
      (finSumFinEquiv : (Fin 9 ⊕ Fin 9) ≃ Fin 18)).trans
      (finSumFinEquiv : (Fin 7 ⊕ Fin 18) ≃ Fin 25)
  let F : (Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))) ≃ Fin 625 :=
    ((Equiv.refl (Fin 25)).prodCongr e).trans
      (finProdFinEquiv : (Fin 25 × Fin 25) ≃ Fin 625)
  let tangent : Matrix (Fin 7 × Fin 9 × Fin 9)
      (Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))) ℤ :=
    fun (i,j,k) (t,s) =>
      match s with
      | .inl ii => if ii=i then bit yy t.val j.val * bit zz t.val k.val else 0
      | .inr (.inl jj) => if jj=j then bit xx t.val i.val * bit zz t.val k.val else 0
      | .inr (.inr kk) => if kk=k then bit xx t.val i.val * bit yy t.val j.val else 0
  let A : Matrix (Fin 567) (Fin 625) ℤ := fun i j =>
    tangent (E.symm i) (F.symm j)
  ∀ row : Fin 567, (row.val < 81) → ∃ v : Fin 625 → ℤ,
    (A.map (Int.castRingHom (ZMod 2))).mulVec (fun j => (v j : ZMod 2)) =
      fun i => if i = row then 1 else 0

def H2 : Prop :=
  let xx : Array ℕ := #[0x28, 0x5, 0x48, 0x19, 0x43, 0x21, 0x4, 0x2a, 0x11, 0x8, 0x10, 0x12, 0x15, 0x2, 0x30, 0x50, 0x40, 0x44, 0x60, 0x20, 0x1c, 0x14, 0x22, 0x42, 0x1]
  let yy : Array ℕ := #[0xc4, 0x3, 0x80, 0x24, 0x54, 0x10, 0xa0, 0x15, 0x1a4, 0x41, 0x2, 0x100, 0x4e, 0x12, 0x20, 0x4, 0xc0, 0x113, 0x19, 0x1, 0x8, 0x34, 0x140, 0x188, 0xa8]
  let zz : Array ℕ := #[0x14, 0x2, 0x81, 0x100, 0x1, 0x108, 0x124, 0x8, 0x40, 0x22, 0x101, 0x30, 0x160, 0x10, 0x90, 0x80, 0x8, 0x1c, 0x2, 0x88, 0x40, 0x20, 0xc0, 0x4, 0x3]
  let bit : Array ℕ → ℕ → ℕ → ℤ := fun arr t i =>
    if (arr[t]?.getD 0).testBit i then 1 else 0
  let E : (Fin 7 × Fin 9 × Fin 9) ≃ Fin 567 :=
    ((Equiv.refl (Fin 7)).prodCongr
      (finProdFinEquiv : (Fin 9 × Fin 9) ≃ Fin 81)).trans
      (finProdFinEquiv : (Fin 7 × Fin 81) ≃ Fin 567)
  let e : (Fin 7 ⊕ (Fin 9 ⊕ Fin 9)) ≃ Fin 25 :=
    (Equiv.sumCongr (Equiv.refl (Fin 7))
      (finSumFinEquiv : (Fin 9 ⊕ Fin 9) ≃ Fin 18)).trans
      (finSumFinEquiv : (Fin 7 ⊕ Fin 18) ≃ Fin 25)
  let F : (Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))) ≃ Fin 625 :=
    ((Equiv.refl (Fin 25)).prodCongr e).trans
      (finProdFinEquiv : (Fin 25 × Fin 25) ≃ Fin 625)
  let tangent : Matrix (Fin 7 × Fin 9 × Fin 9)
      (Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))) ℤ :=
    fun (i,j,k) (t,s) =>
      match s with
      | .inl ii => if ii=i then bit yy t.val j.val * bit zz t.val k.val else 0
      | .inr (.inl jj) => if jj=j then bit xx t.val i.val * bit zz t.val k.val else 0
      | .inr (.inr kk) => if kk=k then bit xx t.val i.val * bit yy t.val j.val else 0
  let A : Matrix (Fin 567) (Fin 625) ℤ := fun i j =>
    tangent (E.symm i) (F.symm j)
  ∀ row : Fin 567, (81 ≤ row.val ∧ row.val < 162) → ∃ v : Fin 625 → ℤ,
    (A.map (Int.castRingHom (ZMod 2))).mulVec (fun j => (v j : ZMod 2)) =
      fun i => if i = row then 1 else 0

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro h1 h2
  let xx : Array ℕ := #[0x28, 0x5, 0x48, 0x19, 0x43, 0x21, 0x4, 0x2a, 0x11, 0x8, 0x10, 0x12, 0x15, 0x2, 0x30, 0x50, 0x40, 0x44, 0x60, 0x20, 0x1c, 0x14, 0x22, 0x42, 0x1]
  let yy : Array ℕ := #[0xc4, 0x3, 0x80, 0x24, 0x54, 0x10, 0xa0, 0x15, 0x1a4, 0x41, 0x2, 0x100, 0x4e, 0x12, 0x20, 0x4, 0xc0, 0x113, 0x19, 0x1, 0x8, 0x34, 0x140, 0x188, 0xa8]
  let zz : Array ℕ := #[0x14, 0x2, 0x81, 0x100, 0x1, 0x108, 0x124, 0x8, 0x40, 0x22, 0x101, 0x30, 0x160, 0x10, 0x90, 0x80, 0x8, 0x1c, 0x2, 0x88, 0x40, 0x20, 0xc0, 0x4, 0x3]
  let bit : Array ℕ → ℕ → ℕ → ℤ := fun arr t i =>
    if (arr[t]?.getD 0).testBit i then 1 else 0
  let E : (Fin 7 × Fin 9 × Fin 9) ≃ Fin 567 :=
    ((Equiv.refl (Fin 7)).prodCongr
      (finProdFinEquiv : (Fin 9 × Fin 9) ≃ Fin 81)).trans
      (finProdFinEquiv : (Fin 7 × Fin 81) ≃ Fin 567)
  let e : (Fin 7 ⊕ (Fin 9 ⊕ Fin 9)) ≃ Fin 25 :=
    (Equiv.sumCongr (Equiv.refl (Fin 7))
      (finSumFinEquiv : (Fin 9 ⊕ Fin 9) ≃ Fin 18)).trans
      (finSumFinEquiv : (Fin 7 ⊕ Fin 18) ≃ Fin 25)
  let F : (Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))) ≃ Fin 625 :=
    ((Equiv.refl (Fin 25)).prodCongr e).trans
      (finProdFinEquiv : (Fin 25 × Fin 25) ≃ Fin 625)
  let tangent : Matrix (Fin 7 × Fin 9 × Fin 9)
      (Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))) ℤ :=
    fun (i,j,k) (t,s) =>
      match s with
      | .inl ii => if ii=i then bit yy t.val j.val * bit zz t.val k.val else 0
      | .inr (.inl jj) => if jj=j then bit xx t.val i.val * bit zz t.val k.val else 0
      | .inr (.inr kk) => if kk=k then bit xx t.val i.val * bit yy t.val j.val else 0
  let A : Matrix (Fin 567) (Fin 625) ℤ := fun i j =>
    tangent (E.symm i) (F.symm j)
  let P : Fin 567 → Prop := fun row =>
    ∃ v : Fin 625 → ℤ,
      (A.map (Int.castRingHom (ZMod 2))).mulVec
        (fun j => (v j : ZMod 2)) =
        fun i => if i = row then 1 else 0
  have h1' : ∀ row : Fin 567, row.val < 81 → P row := by
    exact h1
  have h2' : ∀ row : Fin 567, (81 ≤ row.val ∧ row.val < 162) → P row := by
    exact h2
  change ∀ row : Fin 567, (row.val < 162) → P row
  intro row hr
  by_cases h : row.val < 81
  · exact h1' row h
  · exact h2' row ⟨by omega, hr⟩

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1
