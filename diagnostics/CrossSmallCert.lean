import CrossAllFin
import Mathlib

/-!
# Explicit 2- and 3-coordinate integer cross certificates

The signed inverse matrices are extracted from independent exact integer
elimination. Every entry of A*B=I is proved with a kernel reduction;
no floating-point argument or new axiom is used.
-/

namespace OMA.CrossSmall

private def bitAt (arr : Array ℕ) (i j : ℕ) : ℤ :=
  if (arr[i]?.getD 0).testBit j then 1 else 0

private def signedAt (pos neg : Array ℕ) (i j : ℕ) : ℤ :=
  bitAt pos i j - bitAt neg i j

private def prodFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A × B ≃ Fin (a*b) :=
  (f.prodCongr g).trans finProdFinEquiv

private def sumFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A ⊕ B ≃ Fin (a+b) :=
  (Equiv.sumCongr f g).trans finSumFinEquiv

private abbrev Rows (n : ℕ) := Fin n × Fin 2 × Fin 2
private abbrev Cols (n : ℕ) := Fin n × (Fin 2 ⊕ Fin 2)

private def rowEquiv (n : ℕ) : Rows n ≃ Fin (n*4) :=
  prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))

private def colEquiv (n : ℕ) : Cols n ≃ Fin (n*4) :=
  prodFin (Equiv.refl _) (sumFin (Equiv.refl _) (Equiv.refl _))

private def tangent {n : ℕ}
    (x1 x2 : Fin n → Fin n → ℤ) (y z : Fin n → Fin 2 → ℤ) :
    Matrix (Rows n) (Cols n) ℤ
  | (i,j,k),(t,.inl jj) => if jj=j then x2 t i * z t k else 0
  | (i,j,k),(t,.inr kk) => if kk=k then x1 t i * y t j else 0

private def packedMatrix (n : ℕ)
    (x1 x2 : Fin n → Fin n → ℤ) (y z : Fin n → Fin 2 → ℤ) :
    Matrix (Fin (n*4)) (Fin (n*4)) ℤ :=
  fun i j => tangent x1 x2 y z ((rowEquiv n).symm i) ((colEquiv n).symm j)

/-- A concrete integer right inverse of the cross tangent matrix
supplies a complex cross-block witness. -/
private theorem crossOfInverse (n : ℕ)
    (x1 x2 : Fin n → Fin n → ℤ) (y z : Fin n → Fin 2 → ℤ)
    (B : Matrix (Fin (n*4)) (Fin (n*4)) ℤ)
    (h : packedMatrix n x1 x2 y z * B = 1) :
    OMA.CrossAll.Cross (Fin n) := by
  have ontoPacked :
      Function.Surjective
        ((packedMatrix n x1 x2 y z).map (Int.castRingHom ℂ)).mulVec := by
    intro target
    refine ⟨(B.map (Int.castRingHom ℂ)).mulVec target, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h]
    simp
  have ontoTangent :
      Function.Surjective
        ((tangent x1 x2 y z).map (Int.castRingHom ℂ)).mulVec := by
    intro T
    obtain ⟨v,hv⟩ := ontoPacked (fun i => T ((rowEquiv n).symm i))
    refine ⟨fun j => v ((colEquiv n) j), ?_⟩
    funext i
    have hs := congrFun hv ((rowEquiv n) i)
    change (∑ j : Fin (n*4),
        ((packedMatrix n x1 x2 y z ((rowEquiv n) i) j : ℤ) : ℂ) * v j) =
      T ((rowEquiv n).symm ((rowEquiv n) i)) at hs
    change (∑ j : Cols n, ((tangent x1 x2 y z i j : ℤ) : ℂ) *
      v ((colEquiv n) j)) = T i
    have he := (colEquiv n).sum_comp
      (fun j : Fin (n*4) =>
        ((tangent x1 x2 y z i ((colEquiv n).symm j) : ℤ) : ℂ) * v j)
    simp only [Equiv.symm_apply_apply] at he
    rw [he]
    simpa only [packedMatrix, Equiv.symm_apply_apply] using hs
  refine ⟨fun t i => (x1 t i : ℂ), fun t i => (x2 t i : ℂ),
    fun t j => (y t j : ℂ), fun t k => (z t k : ℂ), ?_⟩
  intro T
  obtain ⟨b,hb⟩ := ontoTangent (fun (i,j,k) => T i j k)
  refine ⟨fun t j => b (t,.inl j), fun t k => b (t,.inr k), ?_⟩
  intro i j k
  refine (congrFun hb (i,j,k)).symm.trans ?_
  change (∑ q : Cols n, ((tangent x1 x2 y z (i,j,k) q : ℤ) : ℂ) * b q) = _
  simp [tangent, Fintype.sum_prod_type, Fintype.sum_sum_type,
    apply_ite, Finset.sum_ite_eq', mul_comm, mul_assoc, add_assoc]
  apply Finset.sum_congr rfl
  intro t _
  ring

private def x1Two (t i : Fin 2) : ℤ := bitAt #[0x1, 0x1] t.val i.val
private def x2Two (t i : Fin 2) : ℤ := bitAt #[0x2, 0x2] t.val i.val
private def yTwo (t : Fin 2) (j : Fin 2) : ℤ :=
  bitAt #[0x1, 0x2] t.val j.val
private def zTwo (t : Fin 2) (k : Fin 2) : ℤ :=
  bitAt #[0x1, 0x2] t.val k.val

private def inverseTwo : Matrix (Fin 8) (Fin 8) ℤ :=
  fun j i => signedAt
    #[0x10, 0x40, 0x1, 0x2, 0x20, 0x80, 0x4, 0x8]
    #[0, 0, 0, 0, 0, 0, 0, 0] j.val i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem inverseTwo_ok :
    packedMatrix 2 x1Two x2Two yTwo zTwo * inverseTwo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Explicit 8×8 integral right inverse for Cross(2,2,2). -/
theorem crossTwo : OMA.CrossAll.Cross (Fin 2) :=
  crossOfInverse 2 x1Two x2Two yTwo zTwo inverseTwo inverseTwo_ok

private def x1Three (t i : Fin 3) : ℤ :=
  bitAt #[0x4, 0x2, 0x1] t.val i.val
private def x2Three (t i : Fin 3) : ℤ :=
  bitAt #[0x6, 0x5, 0x3] t.val i.val
private def yThree (t : Fin 3) (j : Fin 2) : ℤ :=
  bitAt #[0x2, 0x1, 0x3] t.val j.val
private def zThree (t : Fin 3) (k : Fin 2) : ℤ :=
  bitAt #[0x2, 0x1, 0x3] t.val k.val

private def inverseThree : Matrix (Fin 12) (Fin 12) ℤ :=
  fun j i => signedAt
    #[0x200, 0x80, 0x409, 0x840, 0x100, 0x106,
      0x18, 0x28, 0x42, 0x40, 0x9, 0x8]
    #[0x0, 0x40, 0x106, 0x80, 0x0, 0x9,
      0x42, 0x242, 0x8, 0x0, 0x142, 0x40]
    j.val i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem inverseThree_ok :
    packedMatrix 3 x1Three x2Three yThree zThree * inverseThree = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Explicit 12×12 integral right inverse for Cross(3,2,3). -/
theorem crossThree : OMA.CrossAll.Cross (Fin 3) :=
  crossOfInverse 3 x1Three x2Three yThree zThree inverseThree inverseThree_ok

/-- Unconditional Cross(a,2,a) for every natural a≥2. -/
theorem crossAll (a : ℕ) (ha : 2 ≤ a) :
    OMA.CrossAll.Cross (Fin a) :=
  OMA.CrossAll.cross_all_of_two_three crossTwo crossThree a ha

#print axioms OMA.CrossSmall.crossAll

end OMA.CrossSmall
