import Mathlib

/-!
# Direct-sum closure for tensor cross-block tangent witnesses

A Cross witness needs only variations in the two length-2 axes; every
first-axis coordinate is indexed by the same set as the summand positions.
This file proves a general gluing lemma *without assuming* any new axiom.
Two explicit finite witnesses (sizes 2 and 3) will later yield all a >= 2.
-/

namespace OMA.CrossAll

/-- Tensor cross-block spanning with one point per first-axis index. -/
def Cross (I : Type*) [Fintype I] : Prop :=
  ∃ x1 x2 : I → I → ℂ,
  ∃ y z : I → Fin 2 → ℂ,
    ∀ T : I → Fin 2 → Fin 2 → ℂ,
      ∃ v w : I → Fin 2 → ℂ,
        ∀ i j k, T i j k = ∑ t,
          (x2 t i * (v t j * z t k) +
           x1 t i * (y t j * w t k))

private def blockX {A B : Type*}
    (u : A → A → ℂ) (v : B → B → ℂ) :
    (A ⊕ B) → (A ⊕ B) → ℂ
  | .inl t, .inl i => u t i
  | .inr t, .inr i => v t i
  | _, _ => 0

/-- Direct sums of two cross-block witnesses are cross-block witnesses. -/
theorem cross_sum {A B : Type*} [Fintype A] [Fintype B]
    (hA : Cross A) (hB : Cross B) : Cross (A ⊕ B) := by
  obtain ⟨xa1, xa2, ya, za, hwa⟩ := hA
  obtain ⟨xb1, xb2, yb, zb, hwb⟩ := hB
  refine ⟨blockX xa1 xb1, blockX xa2 xb2,
    Sum.elim ya yb, Sum.elim za zb, ?_⟩
  intro T
  obtain ⟨va, wa, hva⟩ := hwa (fun i j k => T (.inl i) j k)
  obtain ⟨vb, wb, hvb⟩ := hwb (fun i j k => T (.inr i) j k)
  refine ⟨Sum.elim va vb, Sum.elim wa wb, ?_⟩
  intro i j k
  cases i with
  | inl i =>
      simpa [blockX, Fintype.sum_sum_type] using hva i j k
  | inr i =>
      simpa [blockX, Fintype.sum_sum_type] using hvb i j k

/-- Cross witnesses are preserved by a reindexing equivalence. -/
theorem cross_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (h : Cross A) : Cross B := by
  obtain ⟨x1, x2, y, z, hx⟩ := h
  refine ⟨(fun t i => x1 (e.symm t) (e.symm i)),
    (fun t i => x2 (e.symm t) (e.symm i)),
    (fun t j => y (e.symm t) j), (fun t k => z (e.symm t) k), ?_⟩
  intro T
  obtain ⟨v, w, hvw⟩ := hx (fun i j k => T (e i) j k)
  refine ⟨(fun t j => v (e.symm t) j),
    (fun t k => w (e.symm t) k), ?_⟩
  intro i j k
  let f : A → ℂ := fun t =>
    x2 t (e.symm i) * (v t j * z t k) +
    x1 t (e.symm i) * (y t j * w t k)
  calc
    T i j k = ∑ t : A, f t := by
      simpa [f] using hvw (e.symm i) j k
    _ = ∑ t : B, f (e.symm t) := (e.symm.sum_comp f).symm
    _ = _ := rfl

/-- Finite coordinate sums preserve cross-block spanning. -/
theorem cross_fin_add (a b : ℕ)
    (ha : Cross (Fin a)) (hb : Cross (Fin b)) :
    Cross (Fin (a+b)) :=
  cross_equiv (finSumFinEquiv : (Fin a ⊕ Fin b) ≃ Fin (a+b))
    (cross_sum ha hb)

/-- Once the two- and three-coordinate constructions are established,
Cross(a,2,a) holds for every a≥2. This is a conditional deduction
rather than an assumption that those finite certificates exist. -/
theorem cross_all_of_two_three
    (h2 : Cross (Fin 2)) (h3 : Cross (Fin 3)) :
    ∀ a : ℕ, 2 ≤ a → Cross (Fin a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h2n : n = 2
      · subst n
        exact h2
      by_cases h3n : n = 3
      · subst n
        exact h3
      have hn4 : 4 ≤ n := by omega
      have hlt : n-2 < n := by omega
      have hs : 2 ≤ n-2 := by omega
      have heq : n = (n-2)+2 := by omega
      rw [heq]
      exact cross_fin_add (n-2) 2 (ih (n-2) hlt hs) h2

#print axioms OMA.CrossAll.cross_all_of_two_three

end OMA.CrossAll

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
    apply_ite, Finset.sum_ite_eq', mul_comm, mul_assoc]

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
