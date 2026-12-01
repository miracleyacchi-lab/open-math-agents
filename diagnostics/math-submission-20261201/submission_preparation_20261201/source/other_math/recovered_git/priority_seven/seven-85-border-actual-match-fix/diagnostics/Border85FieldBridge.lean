import Mathlib

namespace OMA.GrowthFieldLift

theorem complex_surjective_of_mod_prime_right_inverse
    (p : ℕ) [Fact (Nat.Prime p)]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J I ℤ)
    (h : A.map (Int.castRingHom (ZMod p)) *
      B.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have hc : ((C.det : ℤ) : ZMod p) = 1 := by
    change (Int.castRingHom (ZMod p)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply,
      show C = A * B from rfl, Matrix.map_mul, h, Matrix.det_one]
  have hn : C.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hc
    exact zero_ne_one hc
  have hu : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hn
  have onto : Function.Surjective
      (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro target
  obtain ⟨v, hv⟩ := onto target
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec v, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hv





/-- A finite-field surjection already supplies a right inverse.
Choose integer representatives of the entries; the determinant argument
then transfers surjectivity to the complex numbers without computing or
kernel-checking a huge dense inverse. -/
theorem complex_of_mod_surj
    (p : ℕ) [Fact (Nat.Prime p)]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ)
    (hs : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  letI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  let BI : Matrix J I ℤ := fun j i => ((B j i).val : ℤ)
  have hcast : BI.map (Int.castRingHom (ZMod p)) = B := by
    ext j i
    change (((B j i).val : ℤ) : ZMod p) = B j i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact complex_surjective_of_mod_prime_right_inverse p A BI (by rw [hcast]; exact hB)

private lemma ceiling_between {n d q : ℕ}
    (hd : 0 < d) (hlo : d*q < n) (hhi : n ≤ d*(q+1)) :
    n ⌈/⌉ d = q+1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hhi) ?_
  by_contra! h
  exact (not_le_of_gt hlo) ((ceilDiv_le_iff_le_mul hd).mp (show n ⌈/⌉ d ≤ q by omega))

theorem even_midrange (t : ℕ) (ht : t < 9) :
    7*(10+2*t)*(10+2*t) ⌈/⌉ (7+(10+2*t)+(10+2*t)-2) = 28+7*t := by
  rw [show 7+(10+2*t)+(10+2*t)-2=25+4*t by omega]
  convert ceiling_between (n:=7*(10+2*t)*(10+2*t)) (d:=25+4*t) (q:=27+7*t)
    (by omega) (by nlinarith) (by nlinarith) using 1 <;> omega

theorem even_tail (t : ℕ) :
    7*(28+2*t)*(28+2*t) ⌈/⌉ (7+(28+2*t)+(28+2*t)-2) = 90+7*t := by
  rw [show 7+(28+2*t)+(28+2*t)-2=61+4*t by omega]
  convert ceiling_between (n:=7*(28+2*t)*(28+2*t)) (d:=61+4*t) (q:=89+7*t)
    (by omega) (by nlinarith) (by nlinarith) using 1 <;> omega

theorem odd_tail (t : ℕ) :
    7*(85+2*t)*(85+2*t) ⌈/⌉ (7+(85+2*t)+(85+2*t)-2) = 289+7*t := by
  rw [show 7+(85+2*t)+(85+2*t)-2=175+4*t by omega]
  convert ceiling_between (n:=7*(85+2*t)*(85+2*t)) (d:=175+4*t) (q:=288+7*t)
    (by omega) (by nlinarith) (by nlinarith) using 1 <;> omega

#print axioms complex_of_mod_surj
#print axioms even_midrange
#print axioms even_tail
#print axioms odd_tail
end OMA.GrowthFieldLift

namespace OMA.BorderLinearBridge

/-- Exact mathematical predicate appearing privately in the upstream reduction. -/
def Border (a d h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ, ∃ Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ,
  ∃ x : Fin base → Fin a → ℂ, ∃ y z : Fin base → Fin d → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin d) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V W : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ v w : Fin base → Fin h → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k =
        (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

private abbrev Rows (a d h : ℕ) :=
  Fin a × ((Fin h × (Fin h ⊕ Fin d)) ⊕ (Fin d × Fin h))
private abbrev Cols (a d h base extra : ℕ) :=
  (Fin extra × (Fin a ⊕ ((Fin h ⊕ Fin d) ⊕ (Fin h ⊕ Fin d)))) ⊕
    (Fin base × (Fin h ⊕ Fin h))

private def jk {a d h : ℕ} (r : Rows a d h) :
    (Fin h ⊕ Fin d) × (Fin h ⊕ Fin d) :=
  match r.2 with
  | .inl (j,k) => (.inl j,k)
  | .inr (j,k) => (.inr j,.inl k)

/-- Exact border Jacobian; only available derivatives are used. -/
def tangent {a d h base extra : ℕ}
    (X : Fin extra → Fin a → ℂ)
    (Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ)
    (x : Fin base → Fin a → ℂ)
    (y z : Fin base → Fin d → ℂ) :
    Matrix (Rows a d h) (Cols a d h base extra) ℂ :=
  fun row col =>
    let i := row.1
    let j := (jk row).1
    let k := (jk row).2
    match col with
    | .inl (t,.inl ii) => if ii=i then Y t j * Z t k else 0
    | .inl (t,.inr (.inl jj)) => if jj=j then X t i * Z t k else 0
    | .inl (t,.inr (.inr kk)) => if kk=k then X t i * Y t j else 0
    | .inr (t,.inl jj) =>
        match row.2 with
        | .inl (jnew,.inr kold) => if jj=jnew then x t i * z t kold else 0
        | _ => 0
    | .inr (t,.inr kk) =>
        match row.2 with
        | .inr (jold,knew) => if kk=knew then x t i * y t jold else 0
        | _ => 0

/-- Tangent spanning proves the exact Border existential, with no
unproved lemma or weaker substitute for the original Border statement. -/
theorem border_of_surj {a d h base extra : ℕ}
    (X : Fin extra → Fin a → ℂ)
    (Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ)
    (x : Fin base → Fin a → ℂ)
    (y z : Fin base → Fin d → ℂ)
    (hs : Function.Surjective (tangent X Y Z x y z).mulVec) :
    Border a d h base extra := by
  classical
  refine ⟨X,Y,Z,x,y,z,?_⟩
  intro T
  let data : Rows a d h → ℂ
    | (i,.inl (j,k)) => T i (.inl j) k
    | (i,.inr (j,k)) => T i (.inr j) (.inl k)
  obtain ⟨b,hb⟩ := hs data
  refine ⟨fun t i => b (.inl (t,.inl i)),
    fun t j => b (.inl (t,.inr (.inl j))),
    fun t k => b (.inl (t,.inr (.inr k))),
    fun t j => b (.inr (t,.inl j)),
    fun t k => b (.inr (t,.inr k)), ?_⟩
  intro i j k hboundary
  rcases j with j | j
  · have he := congrFun hb (i,.inl (j,k))
    change (∑ c : Cols a d h base extra,
      tangent X Y Z x y z (i,.inl (j,k)) c * b c) = T i (.inl j) k at he
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at he
    cases k with
    | inl k =>
        simpa [tangent, jk, apply_ite, Finset.sum_ite_eq',
          mul_comm, mul_left_comm, mul_assoc, add_assoc] using he.symm
    | inr k =>
        simpa [tangent, jk, apply_ite, Finset.sum_ite_eq',
          mul_comm, mul_left_comm, mul_assoc, add_assoc] using he.symm
  · rcases k with k | k
    · have he := congrFun hb (i,.inr (j,k))
      change (∑ c : Cols a d h base extra,
        tangent X Y Z x y z (i,.inr (j,k)) c * b c) =
          T i (.inr j) (.inl k) at he
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at he
      simpa [tangent, jk, apply_ite, Finset.sum_ite_eq',
        mul_comm, mul_left_comm, mul_assoc, add_assoc] using he.symm
    · simp at hboundary

#print axioms OMA.BorderLinearBridge.border_of_surj

end OMA.BorderLinearBridge

namespace OMA.BorderLinearBridge

/-- Exactly the same boundary Jacobian as `tangent`, now over the integers. -/
def tangentInt {a d h base extra : ℕ}
    (X : Fin extra → Fin a → ℤ)
    (Y Z : Fin extra → (Fin h ⊕ Fin d) → ℤ)
    (x : Fin base → Fin a → ℤ)
    (y z : Fin base → Fin d → ℤ) :
    Matrix (Rows a d h) (Cols a d h base extra) ℤ :=
  fun row col =>
    let i := row.1
    let j := (jk row).1
    let k := (jk row).2
    match col with
    | .inl (t,.inl ii) => if ii=i then Y t j * Z t k else 0
    | .inl (t,.inr (.inl jj)) => if jj=j then X t i * Z t k else 0
    | .inl (t,.inr (.inr kk)) => if kk=k then X t i * Y t j else 0
    | .inr (t,.inl jj) =>
        match row.2 with
        | .inl (jnew,.inr kold) => if jj=jnew then x t i * z t kold else 0
        | _ => 0
    | .inr (t,.inr kk) =>
        match row.2 with
        | .inr (jold,knew) => if kk=knew then x t i * y t jold else 0
        | _ => 0

/-- Integer border Jacobians with arbitrary factors commute with casting
to the complex numbers. This is symbolic, not an enumerated certificate. -/
theorem tangent_cast {a d h base extra : ℕ}
    (X : Fin extra → Fin a → ℤ)
    (Y Z : Fin extra → (Fin h ⊕ Fin d) → ℤ)
    (x : Fin base → Fin a → ℤ)
    (y z : Fin base → Fin d → ℤ) :
    tangent (fun t i => (X t i : ℂ))
      (fun t j => (Y t j : ℂ)) (fun t k => (Z t k : ℂ))
      (fun t i => (x t i : ℂ))
      (fun t j => (y t j : ℂ)) (fun t k => (z t k : ℂ)) =
      (tangentInt X Y Z x y z).map (Int.castRingHom ℂ) := by
  classical
  ext r c
  rcases r with ⟨i, s⟩
  rcases s with ⟨j,k⟩ | ⟨j,k⟩
  · rcases k with k | k <;>
      rcases c with ⟨t,ii | jj | kk⟩ | ⟨t,jj | kk⟩ <;>
      simp [tangent, tangentInt, jk] <;>
      split_ifs <;> simp_all
  · rcases c with ⟨t,ii | jj | kk⟩ | ⟨t,jj | kk⟩ <;>
      simp [tangent, tangentInt, jk] <;>
      split_ifs <;> simp_all

#print axioms OMA.BorderLinearBridge.tangent_cast
end OMA.BorderLinearBridge
