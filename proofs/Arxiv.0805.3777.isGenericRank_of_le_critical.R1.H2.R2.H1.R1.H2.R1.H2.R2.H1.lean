import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2
import Mathlib

section
namespace ResearchVerification.Friedland.GroupedCollisionGlue
open scoped BigOperators
variable {K I J C R : Type*} [Field K]
variable [Fintype I] [Fintype J] [Fintype C]
def eval3 (F : I × J × C → K) (x : I → K) (y : J → K) (z : C → K) : K :=
  ∑ q : I × J × C, F q * x q.1 * y q.2.1 * z q.2.2
theorem eval3_eq_of_first_product_eq
    {F G : I × J × C → K} {x x' : I → K}
    (h : ∀ q, F q * x q.1 = G q * x' q.1)
    (y : J → K) (z : C → K) :
    eval3 F x y z = eval3 G x' y z := by
  unfold eval3
  apply Finset.sum_congr rfl
  intro q _
  rw [h q]
theorem eval3_sub_first (F : I × J × C → K)
    (x x' : I → K) (y : J → K) (z : C → K) :
    eval3 F (fun i => x i - x' i) y z = eval3 F x y z - eval3 F x' y z := by
  unfold eval3
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring
def cut (block : I → ℕ) (b : ℕ) (F : I × J × C → K) : I × J × C → K :=
  fun q => if block q.1 = b then F q else 0
def Conormal (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (F : I × J × C → K) : Prop :=
  (∀ t (u : I → K), eval3 F u (Y t) (Z t) = 0) ∧
  (∀ t (v : J → K), eval3 F (X t) v (Z t) = 0) ∧
  (∀ t (w : C → K), eval3 F (X t) (Y t) w = 0)
def LocalDetector (block : I → ℕ) (owner : R → ℕ)
    (X : R → I → K) (Y : R → J → K) (Z : R → C → K) (b : ℕ) : Prop :=
  ∀ F : I × J × C → K,
    (∀ q, block q.1 ≠ b → F q = 0) →
    (∀ t (u : I → K), eval3 F u (Y t) (Z t) = 0) →
    (∀ t, owner t = b →
      (∀ v : J → K, eval3 F (X t) v (Z t) = 0) ∧
      (∀ w : C → K, eval3 F (X t) (Y t) w = 0)) →
    (∀ s t, owner s = b + 1 → owner t = b + 1 →
      (∀ i, block i = b + 1 → X s i = X t i) →
      eval3 F (fun i => X s i - X t i) (Y t) (Z s) = 0) →
    F = 0
theorem conormal_zero_of_detectors
    (block : I → ℕ) (owner : R → ℕ)
    (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (hsupport : ∀ t i, block i ≠ owner t → block i + 1 ≠ owner t → X t i = 0)
    (hdet : ∀ b, LocalDetector block owner X Y Z b)
    (F : I × J × C → K) (hF : Conormal X Y Z F) :
    F = 0 := by
  rcases hF with ⟨hr, hy, hz⟩
  have hprefix : ∀ b : ℕ, ∀ q : I × J × C, block q.1 < b → F q = 0 := by
    intro b
    induction b with
    | zero =>
      intro q hq
      omega
    | succ b ih =>
      have ownProduct (t : R) (ht : owner t = b) (q : I × J × C) :
          cut block b F q * X t q.1 = F q * X t q.1 := by
        by_cases hb : block q.1 = b
        · simp [cut, hb]
        · by_cases hp : block q.1 + 1 = owner t
          · have hlt : block q.1 < b := by omega
            simp [cut, hb, ih q hlt]
          · have hx : X t q.1 = 0 :=
                hsupport t q.1 (by omega) hp
            simp [cut, hb, hx]
      have hrad (t : R) (u : I → K) :
          eval3 (cut block b F) u (Y t) (Z t) = 0 := by
        calc
          eval3 (cut block b F) u (Y t) (Z t) =
              eval3 F (fun i => if block i = b then u i else 0) (Y t) (Z t) := by
            apply eval3_eq_of_first_product_eq
            intro q
            by_cases hb : block q.1 = b <;> simp [cut, hb]
          _ = 0 := hr t _
      have hown (t : R) (ht : owner t = b) :
          (∀ v : J → K, eval3 (cut block b F) (X t) v (Z t) = 0) ∧
          (∀ w : C → K, eval3 (cut block b F) (X t) (Y t) w = 0) := by
        constructor
        · intro v
          exact (eval3_eq_of_first_product_eq (ownProduct t ht) v (Z t)).trans (hy t v)
        · intro w
          exact (eval3_eq_of_first_product_eq (ownProduct t ht) (Y t) w).trans (hz t w)
      have hcross (s t : R) (hs : owner s = b + 1) (ht : owner t = b + 1)
          (he : ∀ i, block i = b + 1 → X s i = X t i) :
          eval3 (cut block b F) (fun i => X s i - X t i) (Y t) (Z s) = 0 := by
        have hprod (q : I × J × C) :
            cut block b F q * (X s q.1 - X t q.1) =
              F q * (X s q.1 - X t q.1) := by
          by_cases hb : block q.1 = b
          · simp [cut, hb]
          · by_cases hb' : block q.1 = b + 1
            · simp [cut, hb, he q.1 hb']
            · have hx : X s q.1 = 0 :=
                  hsupport s q.1 (by omega) (by omega)
              have hx' : X t q.1 = 0 :=
                  hsupport t q.1 (by omega) (by omega)
              simp [cut, hb, hx, hx']
        calc
          eval3 (cut block b F) (fun i => X s i - X t i) (Y t) (Z s) =
              eval3 F (fun i => X s i - X t i) (Y t) (Z s) :=
            eval3_eq_of_first_product_eq hprod (Y t) (Z s)
          _ = eval3 F (X s) (Y t) (Z s) - eval3 F (X t) (Y t) (Z s) :=
            eval3_sub_first F (X s) (X t) (Y t) (Z s)
          _ = 0 := by rw [hy s (Y t), hz t (Z s), sub_self]
      have hbzero : cut block b F = 0 :=
        hdet b (cut block b F) (by intro q hq; simp [cut, hq]) hrad hown hcross
      intro q hq
      by_cases hl : block q.1 < b
      · exact ih q hl
      · have he : block q.1 = b := by omega
        simpa [cut, he] using congrFun hbzero q
  funext q
  exact hprefix (block q.1 + 1) q (by omega)
theorem weighted_eval_zero {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V]
    (w : Q → K) (idx : Q → V)
    (h : ∀ j : V, (∑ q : Q, if idx q = j then w q else 0) = 0)
    (x : V → K) : (∑ q : Q, w q * x (idx q)) = 0 := by
  classical
  calc
    (∑ q : Q, w q * x (idx q)) =
        ∑ q : Q, ∑ j : V, (if idx q = j then w q else 0) * x j := by
      apply Finset.sum_congr rfl
      intro q _
      simp [ite_mul]
    _ = ∑ j : V, ∑ q : Q, (if idx q = j then w q else 0) * x j :=
      Finset.sum_comm
    _ = ∑ j : V, (∑ q : Q, if idx q = j then w q else 0) * x j := by
      simp only [Finset.sum_mul]
    _ = 0 := by simp [h]
variable [Fintype R] [DecidableEq I] [DecidableEq J] [DecidableEq C]
def tangent (X : R → I → K) (Y : R → J → K) (Z : R → C → K) :
    Matrix (I × J × C) (R × (I ⊕ (J ⊕ C))) K :=
  fun q (t, d) =>
    match d with
    | .inl i => if i = q.1 then Y t q.2.1 * Z t q.2.2 else 0
    | .inr (.inl j) => if j = q.2.1 then X t q.1 * Z t q.2.2 else 0
    | .inr (.inr k) => if k = q.2.2 then X t q.1 * Y t q.2.1 else 0
theorem matrix_action (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (w : R × (I ⊕ (J ⊕ C)) → K) (i : I) (j : J) (k : C) :
    (tangent X Y Z).mulVec w (i,j,k) =
      ∑ t : R, (w (t,.inl i) * (Y t j * Z t k) +
        X t i * (w (t,.inr (.inl j)) * Z t k) +
        X t i * (Y t j * w (t,.inr (.inr k)))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro t _
  simp only [tangent, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem spans_of_conormal_zero (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (hzero : ∀ F : I × J × C → K, Conormal X Y Z F → F = 0) :
    ∀ T : I → J → C → K, ∃ u : R → I → K, ∃ v : R → J → K,
      ∃ w : R → C → K, ∀ i j k,
        T i j k = ∑ t : R, (u t i * (Y t j * Z t k) +
          X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  classical
  let M := tangent X Y Z
  have hind : LinearIndependent K M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hcol (s : R × (I ⊕ (J ⊕ C))) :
        (∑ p : I × J × C, f p * M p s) = 0 := by
      simpa [Matrix.row] using congrFun hf s
    have hr (t : R) (u : I → K) : eval3 f u (Y t) (Z t) = 0 := by
      let w : I × J × C → K := fun p => f p * Y t p.2.1 * Z t p.2.2
      have hh (i : I) : (∑ p : I × J × C, if p.1 = i then w p else 0) = 0 := by
        simpa [M, tangent, w, mul_ite, mul_assoc, eq_comm] using hcol (t,.inl i)
      calc
        eval3 f u (Y t) (Z t) = ∑ p : I × J × C, w p * u p.1 := by
          unfold eval3
          apply Finset.sum_congr rfl
          intro p _
          dsimp [w]
          ring
        _ = 0 := weighted_eval_zero w Prod.fst hh u
    have hy (t : R) (v : J → K) : eval3 f (X t) v (Z t) = 0 := by
      let w : I × J × C → K := fun p => f p * X t p.1 * Z t p.2.2
      have hh (j : J) : (∑ p : I × J × C, if p.2.1 = j then w p else 0) = 0 := by
        simpa [M, tangent, w, mul_ite, mul_assoc, eq_comm] using hcol (t,.inr (.inl j))
      calc
        eval3 f (X t) v (Z t) = ∑ p : I × J × C, w p * v p.2.1 := by
          unfold eval3
          apply Finset.sum_congr rfl
          intro p _
          dsimp [w]
          ring
        _ = 0 := weighted_eval_zero w (fun p => p.2.1) hh v
    have hz (t : R) (w : C → K) : eval3 f (X t) (Y t) w = 0 := by
      let v : I × J × C → K := fun p => f p * X t p.1 * Y t p.2.1
      have hh (k : C) : (∑ p : I × J × C, if p.2.2 = k then v p else 0) = 0 := by
        simpa [M, tangent, v, mul_ite, mul_assoc, eq_comm] using hcol (t,.inr (.inr k))
      exact weighted_eval_zero v (fun p => p.2.2) hh w
    exact congrFun (hzero f ⟨hr,hy,hz⟩) q
  have hdim : Module.finrank K (LinearMap.range M.mulVecLin) =
      Module.finrank K (I × J × C → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  have hsurj : Function.Surjective M.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  intro T
  obtain ⟨w, hw⟩ := hsurj (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => w (t,.inl i), fun t j => w (t,.inr (.inl j)),
    fun t k => w (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hw (i,j,k)).symm.trans (matrix_action X Y Z w i j k)
theorem spans_of_detectors (block : I → ℕ) (owner : R → ℕ)
    (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (hsupport : ∀ t i, block i ≠ owner t → block i + 1 ≠ owner t → X t i = 0)
    (hdet : ∀ b, LocalDetector block owner X Y Z b) :
    ∀ T : I → J → C → K, ∃ u : R → I → K, ∃ v : R → J → K,
      ∃ w : R → C → K, ∀ i j k,
        T i j k = ∑ t : R, (u t i * (Y t j * Z t k) +
          X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  apply spans_of_conormal_zero
  exact conormal_zero_of_detectors block owner X Y Z hsupport hdet
theorem modular_right_inverse_lift {Q D : Type*} [Fintype Q] [DecidableEq Q] [Fintype D]
    (p : ℕ) [Fact p.Prime]
    (A : Matrix Q D ℤ) (B : Matrix D Q ℤ)
    (h : A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C₀ := A * B
  have hp : ((C₀.det : ℤ) : ZMod p) = 1 := by
    change (Int.castRingHom (ZMod p)) C₀.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C₀ = A * B from rfl,
      Matrix.map_mul, h, Matrix.det_one]
  have hn : C₀.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hp
    exact zero_ne_one hp
  have hu : IsUnit (C₀.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C₀.det : ℂ) ≠ 0
    exact_mod_cast hn
  have hs : Function.Surjective (C₀.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx
end ResearchVerification.Friedland.GroupedCollisionGlue
end
section
namespace ResearchVerification.Friedland.CommonBorderGlue
open MvPolynomial
open scoped BigOperators
variable {I J U V P : Type} [Fintype I] [Fintype J]
  [Fintype U] [Fintype V]
theorem surjectivity_polynomial [DecidableEq I]
    (M : Matrix I U (MvPolynomial P ℂ)) (x₀ : P → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P ℂ, Q ≠ 0 ∧ ∀ x : P → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial P ℂ)
  have specialize (x : P → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial P ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz
theorem common_specialization [DecidableEq I] [DecidableEq J]
    (A : Matrix I U (MvPolynomial P ℂ)) (B : Matrix J V (MvPolynomial P ℂ))
    (ha : ∃ x : P → ℂ, Function.Surjective (A.map (eval x)).mulVec)
    (hb : ∃ x : P → ℂ, Function.Surjective (B.map (eval x)).mulVec) :
    ∃ x : P → ℂ, Function.Surjective (A.map (eval x)).mulVec ∧
      Function.Surjective (B.map (eval x)).mulVec := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨Q, hQ, hqa⟩ := surjectivity_polynomial A x hx
  obtain ⟨S, hS, hsb⟩ := surjectivity_polynomial B y hy
  have h : ∃ z : P → ℂ, eval z Q ≠ 0 ∧ eval z S ≠ 0 := by
    by_contra! hn
    apply (mul_ne_zero hQ hS)
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    by_cases hz : eval z Q = 0
    · exact mul_eq_zero.mpr (Or.inl hz)
    · exact mul_eq_zero.mpr (Or.inr (hn z hz))
  obtain ⟨z, hz, hz'⟩ := h
  exact ⟨z, hqa z hz, hsb z hz'⟩
section Linear
variable {K : Type*} [Field K]
omit [Fintype I] [Fintype J] in
theorem surjective_of_base_and_border
    (M : Matrix (I ⊕ J) (U ⊕ V) K)
    (hzero : ∀ j u, M (.inr j) (.inl u) = 0)
    (hbase : Function.Surjective (M.submatrix Sum.inl Sum.inl).mulVec)
    (hborder : Function.Surjective (M.submatrix Sum.inr id).mulVec) :
    Function.Surjective M.mulVec := by
  intro T
  obtain ⟨v, hv⟩ := hborder (fun j => T (.inr j))
  obtain ⟨u, hu⟩ := hbase (fun i => T (.inl i) - M.mulVec v (.inl i))
  let w : U ⊕ V → K := Sum.elim u (fun _ => 0)
  have hi (i : I) : M.mulVec w (.inl i) = T (.inl i) - M.mulVec v (.inl i) := by
    have h := congrFun hu i
    simpa [Matrix.mulVec, dotProduct, w, Fintype.sum_sum_type, Matrix.submatrix_apply] using h
  have hj (j : J) : M.mulVec w (.inr j) = 0 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w, hzero]
  refine ⟨v + w, ?_⟩
  funext q
  have hadd : M.mulVec (v+w) q = M.mulVec v q + M.mulVec w q := by
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  rw [hadd]
  rcases q with i | j
  · rw [hi]
    ring
  · have h := congrFun hv j
    have h' : M.mulVec v (.inr j) = T (.inr j) := by
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using h
    rw [hj, h', add_zero]
end Linear
theorem polynomial_border_glue [DecidableEq I] [DecidableEq J]
    (M : Matrix (I ⊕ J) (U ⊕ V) (MvPolynomial P ℂ))
    (hzero : ∀ j u, M (.inr j) (.inl u) = 0)
    (hbase : ∃ x : P → ℂ,
      Function.Surjective ((M.submatrix Sum.inl Sum.inl).map (eval x)).mulVec)
    (hborder : ∃ x : P → ℂ,
      Function.Surjective ((M.submatrix Sum.inr id).map (eval x)).mulVec) :
    ∃ x : P → ℂ, Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨x, hx, hy⟩ := common_specialization
    (M.submatrix Sum.inl Sum.inl) (M.submatrix Sum.inr id) hbase hborder
  refine ⟨x, surjective_of_base_and_border (M.map (eval x)) ?_ ?_ ?_⟩
  · intro j u
    simp [Matrix.map_apply, hzero]
  · exact hx
  · exact hy
end ResearchVerification.Friedland.CommonBorderGlue
end
section
namespace ResearchVerification.Friedland.TensorBorderGlue
open MvPolynomial
open scoped BigOperators
section Matrix
variable {Q D A B U : Type} [Fintype D] [Fintype U]
  {K : Type*} [Field K] [DecidableEq D]
theorem mulVec_column_extension (M : Matrix Q D K) (c : U → D) (v : U → K) (q : Q) :
    M.mulVec (fun d => ∑ u : U, if c u=d then v u else 0) q =
      ∑ u : U, M q (c u)*v u := by
  classical
  unfold Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [mul_ite]
theorem glue_covered (M : Matrix Q D K) (rowA : A → Q) (rowB : B → Q)
    (colA : U → D)
    (hcover : ∀ q, (∃ i, rowA i=q) ∨ (∃ j, rowB j=q))
    (hzero : ∀ j u, M (rowB j) (colA u)=0)
    (ha : Function.Surjective (M.submatrix rowA colA).mulVec)
    (hb : Function.Surjective (M.submatrix rowB id).mulVec) :
    Function.Surjective M.mulVec := by
  intro T
  obtain ⟨v,hv⟩ := hb (fun j => T (rowB j))
  obtain ⟨u,hu⟩ := ha (fun i => T (rowA i)-M.mulVec v (rowA i))
  let w : D → K := fun d => ∑ j : U, if colA j=d then u j else 0
  refine ⟨v+w,?_⟩
  funext q
  have hadd : M.mulVec (v+w) q = M.mulVec v q+M.mulVec w q := by
    simp [Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
  rw [hadd]
  rcases hcover q with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · have H := congrFun hu i
    have H' : M.mulVec w (rowA i) = T (rowA i)-M.mulVec v (rowA i) := by
      change M.mulVec (fun d => ∑ j : U, if colA j=d then u j else 0) (rowA i)=_
      rw [mulVec_column_extension]
      exact H
    rw [H']
    ring
  · have H : M.mulVec v (rowB j) = T (rowB j) := congrFun hv j
    have hw : M.mulVec w (rowB j) = ∑ k : U, M (rowB j) (colA k)*u k :=
      mulVec_column_extension M colA u (rowB j)
    rw [H,hw]
    simp [hzero]
end Matrix
variable {A B H R S : Type}
  [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]
abbrev Axis (B H : Type) := B ⊕ H
abbrev Pt (R S : Type) := R ⊕ S
abbrev OldCol (A B R : Type) := R × (A ⊕ (B ⊕ B))
abbrev FullCol (A B H R S : Type) :=
  Pt R S × (A ⊕ (Axis B H ⊕ Axis B H))
abbrev BaseRow (A B : Type) := A × B × B
abbrev BorderRow (A B H : Type) := A × ((H × Axis B H) ⊕ (B × H))
abbrev FullRow (A B H : Type) := A × Axis B H × Axis B H
abbrev Param (A B H R S : Type) :=
  OldCol A B R ⊕ (S × (A ⊕ (Axis B H ⊕ Axis B H)))
def oldRow (q : BaseRow A B) : FullRow A B H :=
  (q.1,.inl q.2.1,.inl q.2.2)
def newRow (q : BorderRow A B H) : FullRow A B H :=
  match q.2 with
  | .inl (h,k) => (q.1,.inr h,k)
  | .inr (j,h) => (q.1,.inl j,.inr h)
def oldCol (q : OldCol A B R) : FullCol A B H R S :=
  (.inl q.1,match q.2 with
  | .inl i => .inl i
  | .inr (.inl j) => .inr (.inl (.inl j))
  | .inr (.inr k) => .inr (.inr (.inl k)))
noncomputable def xp (t : Pt R S) (i : A) : MvPolynomial (Param A B H R S) ℂ :=
  match t with
  | .inl r => X (.inl (r,.inl i))
  | .inr s => X (.inr (s,.inl i))
noncomputable def yp (t : Pt R S) (j : Axis B H) : MvPolynomial (Param A B H R S) ℂ :=
  match t,j with
  | .inl r,.inl b => X (.inl (r,.inr (.inl b)))
  | .inl _,.inr _ => 0
  | .inr s,j => X (.inr (s,.inr (.inl j)))
noncomputable def zp (t : Pt R S) (k : Axis B H) : MvPolynomial (Param A B H R S) ℂ :=
  match t,k with
  | .inl r,.inl b => X (.inl (r,.inr (.inr b)))
  | .inl _,.inr _ => 0
  | .inr s,k => X (.inr (s,.inr (.inr k)))
noncomputable def fullMatrix : Matrix (FullRow A B H) (FullCol A B H R S)
    (MvPolynomial (Param A B H R S) ℂ) :=
  fun q (t,d) => match d with
    | .inl i => if i=q.1 then yp t q.2.1*zp t q.2.2 else 0
    | .inr (.inl j) => if j=q.2.1 then xp t q.1*zp t q.2.2 else 0
    | .inr (.inr k) => if k=q.2.2 then xp t q.1*yp t q.2.1 else 0
omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq A] [DecidableEq B] [DecidableEq H] in
theorem row_cover (q : FullRow A B H) :
    (∃ i : BaseRow A B, oldRow i=q) ∨ (∃ j : BorderRow A B H, newRow j=q) := by
  obtain ⟨i,j,k⟩ := q
  rcases j with j | j
  · rcases k with k | k
    · exact Or.inl ⟨(i,j,k),rfl⟩
    · exact Or.inr ⟨(i,.inr (j,k)),rfl⟩
  · exact Or.inr ⟨(i,.inl (j,k)),rfl⟩
omit [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S] in
theorem old_column_zero (q : BorderRow A B H) (c : OldCol A B R) :
    (fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) (newRow q) (oldCol c)=0 := by
  rcases q with ⟨i,⟨j,k⟩|⟨j,k⟩⟩ <;>
    rcases c with ⟨t,a|b|c⟩ <;>
    simp [fullMatrix,newRow,oldCol,xp,yp,zp]
def BaseWitness : Prop :=
  ∃ x : Param A B H R S → ℂ,
    Function.Surjective (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).submatrix
      oldRow oldCol).map (eval x)).mulVec
def BorderWitness : Prop :=
  ∃ x : Param A B H R S → ℂ,
    Function.Surjective (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).submatrix
      newRow id).map (eval x)).mulVec
theorem grow (hb : BaseWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S))
    (hr : BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) :
    ∃ x : Param A B H R S → ℂ,
      Function.Surjective ((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).map (eval x)).mulVec := by
  classical
  let M := fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)
  obtain ⟨x,hx,hy⟩ := CommonBorderGlue.common_specialization
    (M.submatrix oldRow oldCol) (M.submatrix newRow id) hb hr
  refine ⟨x,glue_covered (M.map (eval x)) oldRow newRow oldCol row_cover ?_ hx hy⟩
  intro j u
  simp [M,Matrix.map_apply,old_column_zero]
omit [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S] in
theorem evaluate_full (x : Param A B H R S → ℂ) :
    (fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).map (eval x) =
      GroupedCollisionGlue.tangent
        (fun t i => eval x (xp t i)) (fun t j => eval x (yp t j))
        (fun t k => eval x (zp t k)) := by
  ext ⟨i,j,k⟩ ⟨t,d⟩
  rcases d with i'|j'|k'
  · by_cases h : i'=i <;> simp [fullMatrix,GroupedCollisionGlue.tangent,Matrix.map_apply,h]
  · by_cases h : j'=j <;> simp [fullMatrix,GroupedCollisionGlue.tangent,Matrix.map_apply,h]
  · by_cases h : k'=k <;> simp [fullMatrix,GroupedCollisionGlue.tangent,Matrix.map_apply,h]
end ResearchVerification.Friedland.TensorBorderGlue
end
section
namespace ResearchVerification.Friedland.CompactElimination1009
open Matrix
open scoped BigOperators
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime1009 : Nat.Prime 1009 := by
  decide +kernel
abbrev Table (n : ℕ) := Vector (Vector ℤ n) n
def entry {n : ℕ} (A : Table n) (i j : Fin n) : ℤ :=
  A[i.val][j.val]
def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Table n :=
  Vector.ofFn (fun i => Vector.ofFn (A i))
def asMod {n : ℕ} (A : Table n) : Matrix (Fin n) (Fin n) (ZMod 1009) :=
  fun i j => entry A i j
theorem asMod_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    asMod (ofMatrix A) = A.map (Int.castRingHom (ZMod 1009)) := by
  ext i j
  simp [asMod,ofMatrix,entry,Matrix.map_apply]
def swapRows {n : ℕ} (A : Table n) (k p : Fin n) : Table n :=
  Vector.ofFn (fun i => A[(Equiv.swap k p i).val])
theorem swap_entry {n : ℕ} (A : Table n) (k p i j : Fin n) :
    entry (swapRows A k p) i j=entry A (Equiv.swap k p i) j := by
  simp [swapRows,entry]
def clearBelow {n : ℕ} (A : Table n) (k : Fin n) : Table n :=
  Vector.ofFn fun i =>
    if k < i ∧ entry A i k % 1009 ≠ 0 then
      Vector.ofFn fun j =>
        (entry A k k*entry A i j-entry A i k*entry A k j)%1009
    else A[i.val]
theorem clear_entry {n : ℕ} (A : Table n) (k i j : Fin n) :
    entry (clearBelow A k) i j =
      if k < i ∧ entry A i k % 1009 ≠ 0 then
        (entry A k k*entry A i j-entry A i k*entry A k j)%1009
      else entry A i j := by
  have hrow : (clearBelow A k)[i.val] =
      (if k < i ∧ entry A i k % 1009 ≠ 0 then
        Vector.ofFn (fun j : Fin n =>
          (entry A k k*entry A i j-entry A i k*entry A k j)%1009)
      else A[i.val]) := by
    unfold clearBelow
    rw [Vector.getElem_ofFn]
  by_cases h : k < i ∧ entry A i k % 1009 ≠ 0
  · rw [if_pos h] at hrow
    rw [if_pos h]
    have H := congrArg (fun row : Vector ℤ n => row[j.val]) hrow
    simpa only [entry,Vector.getElem_ofFn] using H
  · rw [if_neg h] at hrow
    rw [if_neg h]
    exact congrArg (fun row : Vector ℤ n => row[j.val]) hrow
def step {n : ℕ} (A : Table n) (kp : Fin n × Fin n) : Table n :=
  clearBelow (swapRows A kp.1 kp.2) kp.1
def replay {n : ℕ} (A : Table n) : List (Fin n × Fin n) → Table n
  | [] => A
  | kp::rest => replay (step A kp) rest
theorem swap_kernel {n : ℕ} (A : Table n) (k p : Fin n)
    (v : Fin n → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (swapRows A k p)).mulVec v=0 := by
  funext i
  have H := congrFun hv (Equiv.swap k p i)
  simpa only [Matrix.mulVec,dotProduct,asMod,swap_entry,Pi.zero_apply] using H
theorem clear_kernel {n : ℕ} (A : Table n) (k : Fin n)
    (v : Fin n → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (clearBelow A k)).mulVec v=0 := by
  funext i
  by_cases h : k < i ∧ entry A i k % 1009 ≠ 0
  · have hi : (∑ j,(entry A i j : ZMod 1009)*v j)=0 := congrFun hv i
    have hk : (∑ j,(entry A k j : ZMod 1009)*v j)=0 := congrFun hv k
    change (∑ j,(entry (clearBelow A k) i j : ZMod 1009)*v j)=0
    have hcast (z : ℤ) : ((z % 1009 : ℤ) : ZMod 1009) = (z : ZMod 1009) :=
      ZMod.intCast_mod z 1009
    simp only [clear_entry,if_pos h]
    simp_rw [hcast,Int.cast_sub,Int.cast_mul]
    calc
      _ = (entry A k k : ZMod 1009)*(∑ j,(entry A i j : ZMod 1009)*v j) -
          (entry A i k : ZMod 1009)*(∑ j,(entry A k j : ZMod 1009)*v j) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hi,hk,mul_zero,mul_zero,sub_zero]
  · have hi := congrFun hv i
    simpa only [Matrix.mulVec,dotProduct,asMod,clear_entry,if_neg h] using hi
theorem replay_kernel {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n))
    (v : Fin n → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (replay A trace)).mulVec v=0 := by
  induction trace generalizing A with
  | nil => exact hv
  | cons kp rest ih =>
    exact ih (step A kp) (clear_kernel _ _ v (swap_kernel A kp.1 kp.2 v hv))
def upperOK {n : ℕ} (A : Table n) : Bool :=
  (List.finRange n).all fun i =>
    decide ((entry A i i : ZMod 1009) ≠ 0) &&
      (List.finRange n).all fun j =>
        if j < i then decide ((entry A i j : ZMod 1009)=0) else true
def check {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n)) : Bool :=
  upperOK (replay A trace)
theorem upper_sound {n : ℕ} (A : Table n) (h : upperOK A=true) :
    (asMod A).IsUpperTriangular ∧ ∀ i,(asMod A) i i ≠ 0 := by
  have hh (i : Fin n) :=
    List.all_eq_true.mp h i (List.mem_finRange i)
  constructor
  · intro i j hij
    change j < i at hij
    have H := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hh i)).2 j
      (List.mem_finRange j)
    simpa [asMod,hij] using H
  · intro i
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hh i)).1
theorem check_unit {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n))
    (h : check A trace=true) : IsUnit (asMod A) := by
  let : Fact (Nat.Prime 1009) := ⟨prime1009⟩
  obtain ⟨htri,hdiag⟩ := upper_sound (replay A trace) h
  have hu : IsUnit (asMod (replay A trace)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  have hk (v : Fin n → ZMod 1009) (hv : (asMod A).mulVec v=0) : v=0 := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    rw [replay_kernel A trace v hv,Matrix.mulVec_zero]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (asMod A).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  ext v
  simp only [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
  exact ⟨hk v,fun h => by rw [h,Matrix.mulVec_zero]⟩
theorem complex_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (trace : List (Fin n × Fin n)) (h : check (ofMatrix A) trace=true) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  let : Fact (Nat.Prime 1009) := ⟨prime1009⟩
  have hu := check_unit (ofMatrix A) trace h
  rw [asMod_ofMatrix] at hu
  have hdet : (A.map (Int.castRingHom (ZMod 1009))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hA : A.det ≠ 0 := by
    intro he
    apply hdet
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,he,map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change (A.det : ℂ) ≠ 0
  exact_mod_cast hA
theorem selected_surjective {n : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (A : Matrix (Fin n) U ℤ) (c : Fin n → U)
    (trace : List (Fin n × Fin n))
    (h : check (ofMatrix (A.submatrix id c)) trace=true) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    (complex_unit (A.submatrix id c) trace h)
  intro T
  obtain ⟨v,hv⟩ := hs T
  refine ⟨fun u => ∑ j : Fin n,if c j=u then v j else 0,?_⟩
  funext i
  rw [TensorBorderGlue.mulVec_column_extension]
  exact congrFun hv i
end ResearchVerification.Friedland.CompactElimination1009
end
section
namespace ResearchVerification.Friedland.SquareH2.RectangularReplay1009
open Matrix
open scoped BigOperators
abbrev Table (r c : ℕ) := Vector (Vector ℤ c) r
def entry {r c : ℕ} (A : Table r c) (i : Fin r) (j : Fin c) : ℤ :=
  A[i.val][j.val]
def ofMatrix {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) : Table r c :=
  Vector.ofFn (fun i => Vector.ofFn (A i))
def asMod {r c : ℕ} (A : Table r c) : Matrix (Fin r) (Fin c) (ZMod 1009) :=
  fun i j => entry A i j
theorem asMod_ofMatrix {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) :
    asMod (ofMatrix A)=A.map (Int.castRingHom (ZMod 1009)) := by
  ext i j
  simp [asMod,ofMatrix,entry,Matrix.map_apply]
def clearBelow {r c : ℕ} (A : Table r c) (k : Fin r) (p : Fin c) : Table r c :=
  Vector.ofFn fun i =>
    if k < i ∧ entry A i p % 1009 ≠ 0 then
      Vector.ofFn fun j =>
        (entry A k p*entry A i j-entry A i p*entry A k j)%1009
    else A[i.val]
theorem clear_entry {r c : ℕ} (A : Table r c) (k i : Fin r) (p j : Fin c) :
    entry (clearBelow A k p) i j =
      if k < i ∧ entry A i p % 1009 ≠ 0 then
        (entry A k p*entry A i j-entry A i p*entry A k j)%1009
      else entry A i j := by
  have hrow : (clearBelow A k p)[i.val]=
      (if k < i ∧ entry A i p % 1009 ≠ 0 then
        Vector.ofFn (fun j : Fin c =>
          (entry A k p*entry A i j-entry A i p*entry A k j)%1009)
      else A[i.val]) := by
    unfold clearBelow
    rw [Vector.getElem_ofFn]
  by_cases h : k < i ∧ entry A i p % 1009 ≠ 0
  · rw [if_pos h] at hrow
    rw [if_pos h]
    have H := congrArg (fun row : Vector ℤ c => row[j.val]) hrow
    simpa only [entry,Vector.getElem_ofFn] using H
  · rw [if_neg h] at hrow
    rw [if_neg h]
    exact congrArg (fun row : Vector ℤ c => row[j.val]) hrow
def replay {r c : ℕ} (A : Table r c) : List (Fin r × Fin c) → Table r c
  | [] => A
  | kp::rest => replay (clearBelow A kp.1 kp.2) rest
theorem clear_kernel {r c : ℕ} (A : Table r c) (k : Fin r) (p : Fin c)
    (v : Fin c → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (clearBelow A k p)).mulVec v=0 := by
  funext i
  by_cases h : k < i ∧ entry A i p % 1009 ≠ 0
  · have hi : (∑ j,(entry A i j : ZMod 1009)*v j)=0 := congrFun hv i
    have hk : (∑ j,(entry A k j : ZMod 1009)*v j)=0 := congrFun hv k
    change (∑ j,(entry (clearBelow A k p) i j : ZMod 1009)*v j)=0
    have hcast (z : ℤ) : ((z % 1009 : ℤ) : ZMod 1009)=(z : ZMod 1009) :=
      ZMod.intCast_mod z 1009
    simp only [clear_entry,if_pos h]
    simp_rw [hcast,Int.cast_sub,Int.cast_mul]
    calc
      _ = (entry A k p : ZMod 1009)*(∑ j,(entry A i j : ZMod 1009)*v j) -
          (entry A i p : ZMod 1009)*(∑ j,(entry A k j : ZMod 1009)*v j) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hi,hk,mul_zero,mul_zero,sub_zero]
  · have hi := congrFun hv i
    simpa only [Matrix.mulVec,dotProduct,asMod,clear_entry,if_neg h] using hi
theorem replay_kernel {r c : ℕ} (A : Table r c) (trace : List (Fin r × Fin c))
    (v : Fin c → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (replay A trace)).mulVec v=0 := by
  induction trace generalizing A with
  | nil => exact hv
  | cons kp rest ih =>
    exact ih _ (clear_kernel A kp.1 kp.2 v hv)
end ResearchVerification.Friedland.SquareH2.RectangularReplay1009
end
section
namespace ResearchVerification.Friedland.TensorBorderDuality
open TensorBorderGlue GroupedCollisionGlue
open MvPolynomial
open scoped BigOperators
section Conormal
variable {K I J C R : Type*} [Field K]
  [Fintype I] [Fintype J] [Fintype C] [DecidableEq I] [DecidableEq J] [DecidableEq C]
theorem conormal_of_columns (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (f : I × J × C → K)
    (hcol : ∀ s : R × (I ⊕ (J ⊕ C)),
      (∑ p : I × J × C, f p * tangent X Y Z p s)=0) :
    Conormal X Y Z f := by
  classical
  have hr (t : R) (u : I → K) : eval3 f u (Y t) (Z t) = 0 := by
    let w : I × J × C → K := fun p => f p * Y t p.2.1 * Z t p.2.2
    have hh (i : I) : (∑ p : I × J × C, if p.1 = i then w p else 0) = 0 := by
      simpa [tangent, w, mul_ite, mul_assoc, eq_comm] using hcol (t,.inl i)
    calc
      eval3 f u (Y t) (Z t) = ∑ p : I × J × C, w p * u p.1 := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro p _
        dsimp [w]
        ring
      _ = 0 := weighted_eval_zero w Prod.fst hh u
  have hy (t : R) (v : J → K) : eval3 f (X t) v (Z t) = 0 := by
    let w : I × J × C → K := fun p => f p * X t p.1 * Z t p.2.2
    have hh (j : J) : (∑ p : I × J × C, if p.2.1 = j then w p else 0) = 0 := by
      simpa [tangent, w, mul_ite, mul_assoc, eq_comm] using hcol (t,.inr (.inl j))
    calc
      eval3 f (X t) v (Z t) = ∑ p : I × J × C, w p * v p.2.1 := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro p _
        dsimp [w]
        ring
      _ = 0 := weighted_eval_zero w (fun p => p.2.1) hh v
  have hz (t : R) (w : C → K) : eval3 f (X t) (Y t) w = 0 := by
    let v : I × J × C → K := fun p => f p * X t p.1 * Y t p.2.1
    have hh (k : C) : (∑ p : I × J × C, if p.2.2 = k then v p else 0) = 0 := by
      simpa [tangent, v, mul_ite, mul_assoc, eq_comm] using hcol (t,.inr (.inr k))
    exact weighted_eval_zero v (fun p => p.2.2) hh w
  exact ⟨hr,hy,hz⟩
end Conormal
variable {A B H R S : Type} [Fintype A] [Fintype B] [Fintype H]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]
  [Fintype R] [Fintype S]
def extendBorder {K : Type*} [Zero K] (f : BorderRow A B H → K) :
    FullRow A B H → K
  | (i,.inr h,k) => f (i,.inl (h,k))
  | (i,.inl j,.inr h) => f (i,.inr (j,h))
  | (_,.inl _,.inl _) => 0
omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq A] [DecidableEq B] [DecidableEq H] in
theorem extend_on_border {K : Type*} [Zero K]
    (f : BorderRow A B H → K) (q : BorderRow A B H) :
    extendBorder f (newRow q)=f q := by
  rcases q with ⟨i,⟨j,k⟩|⟨j,k⟩⟩ <;> rfl
omit [DecidableEq A] [DecidableEq B] [DecidableEq H] in
theorem sum_extension {K : Type*} [Semiring K]
    (f : BorderRow A B H → K) (w : FullRow A B H → K) :
    (∑ q : FullRow A B H, extendBorder f q*w q) =
      ∑ q : BorderRow A B H, f q*w (newRow q) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,extendBorder,newRow,zero_mul,
    Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _
theorem border_surjective_of_conormal_zero
    (X : Pt R S → A → ℂ) (Y Z : Pt R S → Axis B H → ℂ)
    (hzero : ∀ F : FullRow A B H → ℂ,
      (∀ i j k, F (i,.inl j,.inl k)=0) → Conormal X Y Z F → F=0) :
    Function.Surjective ((tangent X Y Z).submatrix newRow id).mulVec := by
  classical
  let M := (tangent X Y Z).submatrix newRow id
  have hind : LinearIndependent ℂ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hcol (s : FullCol A B H R S) :
        (∑ p : BorderRow A B H, f p*M p s)=0 := by
      simpa [Matrix.row] using congrFun hf s
    let F := extendBorder f
    have hfull (s : FullCol A B H R S) :
        (∑ p : FullRow A B H, F p*tangent X Y Z p s)=0 := by
      rw [show F=extendBorder f from rfl,sum_extension]
      exact hcol s
    have hF : F=0 := hzero F (by intro i j k; rfl)
      (conormal_of_columns X Y Z F hfull)
    have H := congrFun hF (newRow q)
    simpa [F,extend_on_border] using H
  have hdim : Module.finrank ℂ (LinearMap.range M.mulVecLin) =
      Module.finrank ℂ (BorderRow A B H → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
theorem border_witness_of_conormal_zero
    (X : Pt R S → A → ℂ) (Y Z : Pt R S → Axis B H → ℂ)
    (hy : ∀ r h, Y (.inl r) (.inr h)=0)
    (hz : ∀ r h, Z (.inl r) (.inr h)=0)
    (hzero : ∀ F : FullRow A B H → ℂ,
      (∀ i j k, F (i,.inl j,.inl k)=0) → Conormal X Y Z F → F=0) :
    BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S) := by
  let x : Param A B H R S → ℂ := fun p => match p with
    | .inl (r,.inl i) => X (.inl r) i
    | .inl (r,.inr (.inl j)) => Y (.inl r) (.inl j)
    | .inl (r,.inr (.inr k)) => Z (.inl r) (.inl k)
    | .inr (s,.inl i) => X (.inr s) i
    | .inr (s,.inr (.inl j)) => Y (.inr s) j
    | .inr (s,.inr (.inr k)) => Z (.inr s) k
  have hX : (fun t i => eval x (xp t i))=X := by
    funext t i
    cases t <;> simp [xp,x]
  have hY : (fun t j => eval x (yp t j))=Y := by
    funext t j
    cases t <;> cases j <;> simp [yp,x,hy]
  have hZ : (fun t k => eval x (zp t k))=Z := by
    funext t k
    cases t <;> cases k <;> simp [zp,x,hz]
  refine ⟨x,?_⟩
  have hM := evaluate_full x
  rw [hX,hY,hZ] at hM
  change Function.Surjective
    (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).map (eval x)).submatrix newRow id).mulVec
  rw [hM]
  exact border_surjective_of_conormal_zero X Y Z hzero
end ResearchVerification.Friedland.TensorBorderDuality
end
section
namespace ResearchVerification.Friedland.BoundedGrid.Grid
open MvPolynomial
lemma nonvanishing {V : Type*} (P : MvPolynomial V ℂ) (D : ℕ)
    (hP : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ v : V → Fin (D+1), eval (fun i => ((v i).val : ℂ)) P ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩ := exists_fin_rename P
  apply hP
  suffices hQ : Q=0 by rw [hQ,map_zero]
  let castGrid : Fin (D+1) ↪ ℂ := ⟨fun j => (j.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S : Finset ℂ := Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq := (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i : Fin n) : ∃ j : Fin (D+1), castGrid j=x i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v := Function.extend f u (fun _ => (0 : Fin (D+1)))
    have he : (fun i => ((v i).val : ℂ)) ∘ f=x := by
      funext i
      change ((Function.extend f u (fun _ => (0 : Fin (D+1))) (f i)).val : ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v
lemma degree_det {I V : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial V ℂ))
    (d : ℕ) (hd : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ d*Fintype.card I := by
  classical
  have ci (z : ℤ) : ((z : MvPolynomial V ℂ)).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])
lemma quadratic_matrix {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (x₀ : V → ℂ) (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v : V → Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val : ℂ)))).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have hs (x : V → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det=1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det≠0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd : L.det.totalDegree ≤ 2*Fintype.card I := by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩ := nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x : V → ℂ := fun i => ((v i).val : ℂ)
  have hdet : (M.map (eval x)*B).det≠0 := hs x ▸ hv
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩
end ResearchVerification.Friedland.BoundedGrid.Grid
namespace ResearchVerification.Friedland.BoundedGrid
theorem bounded_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1), ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
      ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1), ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t : J) : ((MvPolynomial.X s : MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm : ∀ i j, (M i j).totalDegree ≤ 2 := by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩ := h
  have hs : Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,hu⟩ := hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard : Fintype.card I = a*b*c := by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩ := Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s : J) : Fin (2*(a*b*c)+1) := Fin.cast (congrArg (fun n => 2*n+1) hcard) (g₀ s)
  have hg : Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val : ℂ)))).mulVec := hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)
end ResearchVerification.Friedland.BoundedGrid
end
section
namespace ResearchVerification.Friedland.ThreeSliceAllWidths
open scoped BigOperators
open GroupedCollisionGlue
private def Y (i : Fin 3) (b : Fin 2) : ℂ :=
  if i = 2 ∨ i.val = b.val then 1 else 0
private def shear (t : ℂ) (j i : Fin 3) : ℂ :=
  (if j = i then 1 else 0) + t
private def slice (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (i : Fin 3) (b c : Fin 2) : ℂ :=
  ∑ j, F j b c * shear t j i
private lemma slice_formula (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (i : Fin 3) (b c : Fin 2) :
    slice F t i b c = F i b c + t * (∑ j, F j b c) := by
  simp only [slice, shear, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_mul]
  ring
private lemma slice_sum (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (b c : Fin 2) :
    (∑ i, slice F t i b c) = (1 + 3*t) * (∑ i, F i b c) := by
  simp only [slice_formula, Fin.sum_univ_three]
  ring
private lemma slice_change (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t s : ℂ) (i : Fin 3) (b c : Fin 2) :
    (1 + 3*t) * slice F s i b c =
      (1 + 3*t) * slice F t i b c + (s-t) * (∑ j, slice F t j b c) := by
  rw [slice_sum, slice_formula, slice_formula]
  ring
private lemma slice_zero (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (ht : 1+3*t ≠ 0) (b c : Fin 2)
    (h : ∀ i, slice F t i b c = 0) : ∀ i, F i b c = 0 := by
  have hsum : (∑ i, slice F t i b c) = 0 := by simp [h]
  rw [slice_sum] at hsum
  have hF := (mul_eq_zero.mp hsum).resolve_left ht
  intro i
  simpa [slice_formula, hF] using h i
private theorem six_zero (A B a b c d e f : ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A+B ≠ 0) (hD : 2*A+3*B ≠ 0)
    (h0 : B*(c+e) = 0) (h1 : (A+B)*a-B*e = 0)
    (h2 : (A+B)*d+B*f = 0) (h3 : B*(b-f) = 0)
    (h4 : (A+B)*(e+f)+B*(c+d) = 0)
    (h5 : -(A+B)*(e+f)+B*(a+b) = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have hc : c+e=0 := (mul_eq_zero.mp h0).resolve_left hB
  have hb : b-f=0 := (mul_eq_zero.mp h3).resolve_left hB
  have heq : A*((A+B)*e+(A+2*B)*f)=0 := by
    linear_combination (A+B)*h4 - B*h2 - B*(A+B)*hc
  have hfq : A*((A+2*B)*e+(A+B)*f)=0 := by
    linear_combination -(A+B)*h5 + B*h1 + B*(A+B)*hb
  have heq' := (mul_eq_zero.mp heq).resolve_left hA
  have hfq' := (mul_eq_zero.mp hfq).resolve_left hA
  have heprod : (B*(2*A+3*B))*e=0 := by
    linear_combination (A+2*B)*hfq' - (A+B)*heq'
  have hfprod : (B*(2*A+3*B))*f=0 := by
    linear_combination (A+2*B)*heq' - (A+B)*hfq'
  have he : e=0 := (mul_eq_zero.mp heprod).resolve_left (mul_ne_zero hB hD)
  have hf : f=0 := (mul_eq_zero.mp hfprod).resolve_left (mul_ne_zero hB hD)
  have ha : (A+B)*a=0 := by simpa [he] using h1
  have hd : (A+B)*d=0 := by simpa [hf] using h2
  exact ⟨(mul_eq_zero.mp ha).resolve_left hAB, by simpa [hf] using hb,
    by simpa [he] using hc, (mul_eq_zero.mp hd).resolve_left hAB, he, hf⟩
private theorem cross_zero (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t s : ℂ) (ht : 1+3*t ≠ 0) (hB : s-t ≠ 0)
    (hAB : (1+3*t)+(s-t) ≠ 0) (hD : 2*(1+3*t)+3*(s-t) ≠ 0)
    (hrow : ∀ i c, (∑ b, slice F t i b c * Y i b) = 0)
    (hcol : ∀ i b, (∑ c, slice F s i b c * Y i c) = 0) :
    ∀ i b c, F i b c = 0 := by
  let G := slice F t
  let A := 1+3*t
  let B := s-t
  have r0 (c : Fin 2) : G 0 0 c = 0 := by
    simpa [G, Fin.sum_univ_two, Y] using hrow 0 c
  have r1 (c : Fin 2) : G 1 1 c = 0 := by
    simpa [G, Fin.sum_univ_two, Y] using hrow 1 c
  have r2 (c : Fin 2) : G 2 1 c = -G 2 0 c := by
    have hh : G 2 0 c + G 2 1 c = 0 := by
      simpa [G, Fin.sum_univ_two, Y] using hrow 2 c
    linear_combination hh
  have hc (i : Fin 3) (b : Fin 2) :
      (∑ c, (A*G i b c + B*(∑ j, G j b c)) * Y i c) = 0 := by
    simp only [A, B, G, ← slice_change, mul_assoc, ← Finset.mul_sum, hcol, mul_zero]
  have h00 := hc 0 0
  have h01 := hc 0 1
  have h10 := hc 1 0
  have h11 := hc 1 1
  have h20 := hc 2 0
  have h21 := hc 2 1
  simp [Fin.sum_univ_two, Fin.sum_univ_three, Y, r0, r1, r2] at h00 h01 h10 h11 h20 h21
  obtain ⟨ha,hb,hc',hd,he,hf⟩ :=
    six_zero A B (G 0 1 0) (G 0 1 1) (G 1 0 0) (G 1 0 1)
      (G 2 0 0) (G 2 0 1) ht hB hAB hD
      (mul_eq_zero.mpr h00) (by linear_combination h01)
      (by linear_combination h10) (by simpa only [sub_eq_add_neg] using
        (mul_eq_zero.mpr h11 : B * (G 0 1 1 + -G 2 0 1) = 0))
      (by linear_combination h20) (by linear_combination h21)
  have hG : ∀ i b c, G i b c = 0 := by
    intro i b c
    fin_cases i <;> fin_cases b <;> fin_cases c <;> simp_all
  intro i b c
  exact slice_zero F t ht b c (fun j => hG j b c) i
private theorem diagonal_zero (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (ht : 1+3*t ≠ 0)
    (hrad : ∀ i l, (∑ b, ∑ c, F i b c * Y l b * Y l c) = 0)
    (hrow : ∀ i c, (∑ b, slice F t i b c * Y i b) = 0) :
    ∀ i b c, F i b c = 0 := by
  have h00 (i : Fin 3) : F i 0 0 = 0 := by
    simpa [Fin.sum_univ_two, Y] using hrad i 0
  have h11 (i : Fin 3) : F i 1 1 = 0 := by
    simpa [Fin.sum_univ_two, Y] using hrad i 1
  have h10 (i : Fin 3) : F i 1 0 = -F i 0 1 := by
    have hh := hrad i 2
    simp [Fin.sum_univ_two, Y, h00, h11] at hh
    linear_combination hh
  have g00 (i : Fin 3) : slice F t i 0 0 = 0 := by simp [slice, h00]
  have g10 (i : Fin 3) : slice F t i 1 0 = -slice F t i 0 1 := by
    simp only [slice, h10, neg_mul, Finset.sum_neg_distrib]
  have hs : ∀ i, slice F t i 0 1 = 0 := by
    intro i
    fin_cases i
    · simpa [Fin.sum_univ_two, Y] using hrow 0 1
    · have hh := hrow 1 0
      simpa [Fin.sum_univ_two, Y, g10] using hh
    · have hh := hrow 2 0
      simpa [Fin.sum_univ_two, Y, g00, g10] using hh
  have h01 := slice_zero F t ht 0 1 hs
  intro i b c
  fin_cases b <;> fin_cases c <;> simp_all
private def unit (n : ℕ) (i j : Fin n) : ℂ := if j=i then 1 else 0
private def pad {g : ℕ} (h : Fin g) (v : Fin 2 → ℂ) (j : Fin g × Fin 2) : ℂ :=
  if j.1=h then v j.2 else 0
private lemma sum_pad {g : ℕ} (h : Fin g) (v : Fin 2 → ℂ)
    (f : Fin g × Fin 2 → ℂ) :
    (∑ j, f j * pad h v j) = ∑ b, f (h,b) * v b := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ j : Fin g, ∑ b : Fin 2, f (j,b) * pad h v (j,b)) =
        ∑ j : Fin g, if j=h then ∑ b : Fin 2, f (j,b)*v b else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j=h <;> simp [pad, hj]
    _ = _ := by simp
private lemma eval_blocks {g : ℕ}
    (F : Fin 3 × (Fin g × Fin 2) × (Fin g × Fin 2) → ℂ)
    (x : Fin 3 → ℂ) (h j : Fin g) (y z : Fin 2 → ℂ) :
    eval3 F x (pad h y) (pad j z) =
      ∑ i : Fin 3, ∑ b : Fin 2, ∑ c : Fin 2, F (i,(h,b),(j,c))*x i*y b*z c := by
  unfold eval3
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  calc
    (∑ u : Fin g × Fin 2, ∑ v : Fin g × Fin 2,
      F (i,u,v)*x i*pad h y u*pad j z v) =
        ∑ u : Fin g × Fin 2, ∑ c : Fin 2, F (i,u,(j,c))*x i*pad h y u*z c := by
      apply Finset.sum_congr rfl
      intro u _
      exact sum_pad j z (fun v => F (i,u,v)*x i*pad h y u)
    _ = ∑ c : Fin 2, ∑ u : Fin g × Fin 2, F (i,u,(j,c))*x i*pad h y u*z c := Finset.sum_comm
    _ = ∑ c : Fin 2, ∑ b : Fin 2, F (i,(h,b),(j,c))*x i*y b*z c := by
      apply Finset.sum_congr rfl
      intro c _
      calc
        (∑ u : Fin g × Fin 2, F (i,u,(j,c))*x i*pad h y u*z c) =
            ∑ u : Fin g × Fin 2, (F (i,u,(j,c))*x i*z c)*pad h y u := by
          apply Finset.sum_congr rfl
          intro u _
          ring
        _ = ∑ b : Fin 2, (F (i,(h,b),(j,c))*x i*z c)*y b :=
          sum_pad h y (fun u => F (i,u,(j,c))*x i*z c)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = _ := Finset.sum_comm
private def Xnat {g : ℕ} (t : Fin g × Fin 3) (i : Fin 3) : ℕ :=
  (if i=t.2 then 1 else 0) + t.1.val
private def Ynat {g : ℕ} (t : Fin g × Fin 3) (j : Fin g × Fin 2) : ℕ :=
  if j.1=t.1 then (if t.2=2 ∨ t.2.val=j.2.val then 1 else 0) else 0
private def X {g : ℕ} (t : Fin g × Fin 3) (i : Fin 3) : ℂ := Xnat t i
private def Z {g : ℕ} (t : Fin g × Fin 3) (j : Fin g × Fin 2) : ℂ := Ynat t j
private lemma X_shear {g : ℕ} (t : Fin g × Fin 3) (i : Fin 3) :
    X t i = shear (t.1.val : ℂ) i t.2 := by
  simp [X, Xnat, shear, Nat.cast_add, Nat.cast_ite]
private lemma Z_pad {g : ℕ} (t : Fin g × Fin 3) (j : Fin g × Fin 2) :
    Z t j = pad t.1 (Y t.2) j := by
  simp [Z, Ynat, pad, Y, Nat.cast_ite]
private lemma product_conormal_zero (g : ℕ)
    (F : Fin 3 × (Fin g × Fin 2) × (Fin g × Fin 2) → ℂ)
    (hF : Conormal (X (g:=g)) Z Z F) : F=0 := by
  rcases hF with ⟨hr,hy,hz⟩
  funext q
  obtain ⟨i,⟨h,b⟩,⟨j,c⟩⟩ := q
  let f : Fin 3 → Fin 2 → Fin 2 → ℂ := fun l b c => F (l,(h,b),(j,c))
  have row (l : Fin 3) (d : Fin 2) :
      (∑ b, slice f (h.val : ℂ) l b d * Y l b) = 0 := by
    have H := hz (h,l) (pad j (unit 2 d))
    have hx : X (h,l) = fun i => shear (h.val : ℂ) i l := funext (X_shear (h,l))
    have hy' : Z (h,l) = pad h (Y l) := funext (Z_pad (h,l))
    rw [hx,hy',eval_blocks] at H
    simp only [unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at H
    rw [Finset.sum_comm] at H
    simpa only [slice, Finset.sum_mul, f] using H
  have col (l : Fin 3) (d : Fin 2) :
      (∑ c, slice f (j.val : ℂ) l d c * Y l c) = 0 := by
    have H := hy (j,l) (pad h (unit 2 d))
    have hx : X (j,l) = fun i => shear (j.val : ℂ) i l := funext (X_shear (j,l))
    have hz' : Z (j,l) = pad j (Y l) := funext (Z_pad (j,l))
    rw [hx,hz',eval_blocks] at H
    fin_cases d <;>
      (simp [unit, slice, f, Fin.sum_univ_two, Fin.sum_univ_three] at H ⊢
       linear_combination H)
  have ht : 1+3*(h.val : ℂ) ≠ 0 := by
    exact_mod_cast (show (1+3*h.val : ℕ) ≠ 0 by omega)
  by_cases he : h=j
  · have rad (l k : Fin 3) : (∑ b, ∑ c, f l b c * Y k b * Y k c) = 0 := by
      have H := hr (h,k) (unit 3 l)
      have hy' : Z (h,k) = pad h (Y k) := funext (Z_pad (h,k))
      rw [hy',eval_blocks] at H
      simp only [unit, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_ite_irrel] at H
      simpa [f, he] using H
    exact diagonal_zero f (h.val : ℂ) ht rad row i b c
  · have hB : (j.val : ℂ)-(h.val : ℂ) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro hh
      apply he
      apply Fin.ext
      exact_mod_cast hh.symm
    have hAB : (1+3*(h.val : ℂ))+((j.val : ℂ)-(h.val : ℂ)) ≠ 0 := by
      have hn : (1+2*(h.val : ℂ)+(j.val : ℂ)) ≠ 0 := by
        exact_mod_cast (show (1+2*h.val+j.val : ℕ) ≠ 0 by omega)
      convert hn using 1
      ring
    have hD : 2*(1+3*(h.val : ℂ))+3*((j.val : ℂ)-(h.val : ℂ)) ≠ 0 := by
      have hn : (2+3*(h.val : ℂ)+3*(j.val : ℂ)) ≠ 0 := by
        exact_mod_cast (show (2+3*h.val+3*j.val : ℕ) ≠ 0 by omega)
      convert hn using 1
      ring
    exact cross_zero f (h.val : ℂ) (j.val : ℂ) ht hB hAB hD row col i b c
theorem spans_product (g : ℕ) :
    ∀ T : Fin 3 → (Fin g × Fin 2) → (Fin g × Fin 2) → ℂ,
      ∃ u : (Fin g × Fin 3) → Fin 3 → ℂ,
      ∃ v : (Fin g × Fin 3) → (Fin g × Fin 2) → ℂ,
      ∃ w : (Fin g × Fin 3) → (Fin g × Fin 2) → ℂ,
        ∀ i j k, T i j k = ∑ t : Fin g × Fin 3,
          (u t i*(Z t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Z t j*w t k)) := by
  exact spans_of_conormal_zero X Z Z (product_conormal_zero g)
theorem bounded_even (g : ℕ) (hg : 0<g) :
    let m := 2*g
    let r := 3*g
    let D := 2*(3*m*m)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y z : Fin r → Fin m → Fin D,
      ∀ T : Fin 3 → Fin m → Fin m → ℂ,
      ∃ u : Fin r → Fin 3 → ℂ, ∃ v w : Fin r → Fin m → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ))+
          ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ))+
          ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  dsimp only
  let D := 2*(3*(2*g)*(2*g))+1
  let e : Fin (2*g) ≃ Fin g × Fin 2 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let f : Fin (3*g) ≃ Fin g × Fin 3 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  have hD : g<D := by
    dsimp [D]
    nlinarith [Nat.one_le_iff_ne_zero.mpr (by omega : g ≠ 0)]
  have hx (t : Fin g × Fin 3) (i : Fin 3) : Xnat t i < D := by
    have hh := t.1.isLt
    unfold Xnat
    split <;> omega
  have hy (t : Fin g × Fin 3) (j : Fin g × Fin 2) : Ynat t j < D := by
    unfold Ynat
    split
    · split <;> omega
    · exact lt_of_le_of_lt (Nat.zero_le g) hD
  refine ⟨fun t i => ⟨Xnat (f t) i, hx (f t) i⟩,
    fun t j => ⟨Ynat (f t) (e j), hy (f t) (e j)⟩,
    fun t k => ⟨Ynat (f t) (e k), hy (f t) (e k)⟩, ?_⟩
  intro T
  obtain ⟨u,v,w,H⟩ := spans_product g (fun i j k => T i (e.symm j) (e.symm k))
  refine ⟨fun t i => u (f t) i, fun t j => v (f t) (e j),
    fun t k => w (f t) (e k), ?_⟩
  intro i j k
  have h := H i (e j) (e k)
  simp only [Equiv.symm_apply_apply] at h
  exact h.trans (f.sum_comp (fun t => u t i*(Z t (e j)*Z t (e k))+
    X t i*(v t (e j)*Z t (e k))+X t i*(Z t (e j)*w t (e k)))).symm
private lemma rank_even (g : ℕ) (hg : 0<g) :
    (3*(2*g)*(2*g)) ⌈/⌉ (3+2*g+2*g-2) = 3*g := by
  have hden : 3+2*g+2*g-2 = 4*g+1 := by omega
  rw [hden]
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul (by omega : 0<4*g+1)).mpr
    nlinarith
  · by_contra! h
    have hh : (3*(2*g)*(2*g)) ⌈/⌉ (4*g+1) ≤ 3*g-1 := by omega
    have hm := (ceilDiv_le_iff_le_mul (by omega : 0<4*g+1)).mp hh
    have he : 3*g-1+1=3*g := by omega
    nlinarith
theorem official_three (m : ℕ) (hm : 3 ≤ m)
    (hexc : ∀ p : ℕ, (3,m,m) ≠ (3,2*p+1,2*p+1)) :
    let r := 3*m*m ⌈/⌉ (3+m+m-2)
    let D := 2*(3*m*m)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y z : Fin r → Fin m → Fin D,
      ∀ T : Fin 3 → Fin m → Fin m → ℂ,
      ∃ u : Fin r → Fin 3 → ℂ, ∃ v w : Fin r → Fin m → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ))+
          ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ))+
          ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  have he : m=2*(m/2) := by
    by_contra hh
    have hodd : m=2*(m/2)+1 := by omega
    exact hexc (m/2) (by rw [← hodd])
  let g := m/2
  have hmg : m=2*g := he
  have hg : 0<g := by omega
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m=2*h := ⟨g,hmg⟩
  have hh : 0<h := by omega
  dsimp only
  rw [rank_even h hh]
  exact bounded_even h hh
end ResearchVerification.Friedland.ThreeSliceAllWidths
end
section
namespace ResearchVerification.Friedland.SquareWidthAnchors
open scoped Nat BigOperators
def expected (a m : ℕ) : ℕ := a*m*m ⌈/⌉ (a+m+m-2)
theorem expected_step_le (a m : ℕ) (ha : 2 ≤ a) (hm : 0 < m) :
    expected a (m+2) ≤ expected a m + a := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  let r := expected (b+2) m
  have hd : b+2*m > 0 := by omega
  have hd' : b+2*m+4 > 0 := by omega
  have hden : b+2+m+m-2 = b+2*m := by omega
  have hden' : b+2+(m+2)+(m+2)-2 = b+2*m+4 := by omega
  have h : (b+2)*m*m ≤ r*(b+2*m) := by
    dsimp [r, expected]
    rw [hden]
    simpa only [Nat.mul_comm] using
      (ceilDiv_le_iff_le_mul hd).mp (le_refl ((b+2)*m*m ⌈/⌉ (b+2*m)))
  unfold expected at ⊢
  rw [hden']
  change (b+2)*(m+2)*(m+2) ⌈/⌉ (b+2*m+4) ≤ r+(b+2)
  apply (ceilDiv_le_iff_le_mul hd').mpr
  have hc : (b+2)*(m+2)*(m+2)*(b+2*m) ≤
      (r+(b+2))*(b+2*m+4)*(b+2*m) := by
    calc
      _ ≤ (b+2)*(m+2)*(m+2)*(b+2*m)+(b+2)*b*b := Nat.le_add_right _ _
      _ = ((b+2)*m*m+(b+2)*(b+2*m))*(b+2*m+4) := by ring
      _ ≤ (r*(b+2*m)+(b+2)*(b+2*m))*(b+2*m+4) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)
      _ = _ := by ring
  by_contra! hbad
  have hbad' : (r+(b+2))*(b+2*m+4) < (b+2)*(m+2)*(m+2) := by
    simpa only [Nat.mul_comm] using hbad
  exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_right hbad' hd)
theorem ceil_of_small_correction (N L C D : ℕ) (hD : 0 < D) (hC : 0 < C)
    (hCD : C ≤ D) (hEq : 4*N = L*D+C) :
    N ⌈/⌉ D = L/4+1 := by
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hD).mpr
    have hgap : L+1 ≤ 4*(L/4+1) := by omega
    have h1 : 4*N ≤ 4*((L/4+1)*D) := by
      calc
        _ = L*D+C := hEq
        _ ≤ L*D+D := Nat.add_le_add_left hCD _
        _ = (L+1)*D := by ring
        _ ≤ (4*(L/4+1))*D := Nat.mul_le_mul_right D hgap
        _ = _ := by ring
    rw [Nat.mul_comm D (L/4+1)]
    omega
  · by_contra! hn
    have hr : N ⌈/⌉ D ≤ L/4 := by omega
    have hN := (ceilDiv_le_iff_le_mul hD).mp hr
    rw [Nat.mul_comm D (L/4)] at hN
    have hgap : 4*(L/4) ≤ L := by omega
    have h1 : 4*N ≤ L*D := by
      calc
        _ ≤ 4*(L/4*D) := Nat.mul_le_mul_left 4 hN
        _ = (4*(L/4))*D := by ring
        _ ≤ L*D := Nat.mul_le_mul_right D hgap
    omega
theorem expected_tail_formula (b k : ℕ) (hb : 0 < b)
    (h : (b+2)*b*b ≤ b+2*(b+2+k)) :
    expected (b+2) (b+2+k) = ((b+2)*(b+4+2*k))/4+1 := by
  unfold expected
  have hd : b+2+(b+2+k)+(b+2+k)-2 = b+2*(b+2+k) := by omega
  rw [hd]
  apply ceil_of_small_correction _ _ ((b+2)*b*b) _
  · omega
  · positivity
  · exact h
  · ring
theorem expected_step_eq_of_tail (a m : ℕ) (ha : 3 ≤ a) (hm : a ≤ m)
    (h : a*(a-2)*(a-2) ≤ a-2+2*m) :
    expected a (m+2) = expected a m + a := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = b+2+k := ⟨m-(b+2), by omega⟩
  have hb : 0 < b := by omega
  have hc : (b+2)*b*b ≤ b+2*(b+2+k) := by
    simpa only [Nat.add_sub_cancel] using h
  have hc' : (b+2)*b*b ≤ b+2*(b+2+(k+2)) := by omega
  have hw : b+2+k+2 = b+2+(k+2) := by omega
  rw [hw, expected_tail_formula b (k+2) hb hc', expected_tail_formula b k hb hc]
  rw [show (b+2)*(b+4+2*(k+2)) = (b+2)*(b+4+2*k)+4*(b+2) by ring]
  omega
theorem expected_border_budget (a m : ℕ) (ha : 2 ≤ a) (hm : a ≤ m) :
    a*(2*m-a+2) ≤ 4*expected a m := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = b+2+k := ⟨m-(b+2), by omega⟩
  let D := b+2*(b+2+k)
  let r := expected (b+2) (b+2+k)
  have hD : 0<D := by
    dsimp [D]
    omega
  have hd : b+2+(b+2+k)+(b+2+k)-2 = D := by
    dsimp [D]
    omega
  have hn : (b+2)*(b+2+k)*(b+2+k) ≤ D*r := by
    dsimp [r, expected]
    rw [hd]
    exact (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have hmul : ((b+2)*(b+4+2*k))*D ≤ (4*r)*D := by
    calc
      _ ≤ ((b+2)*(b+4+2*k))*D + (b+2)*b*b := Nat.le_add_right _ _
      _ = 4*((b+2)*(b+2+k)*(b+2+k)) := by
        dsimp [D]
        ring
      _ ≤ 4*(D*r) := Nat.mul_le_mul_left 4 hn
      _ = _ := by ring
  have h : 2*(b+2+k)-(b+2)+2 = b+4+2*k := by omega
  rw [h]
  change (b+2)*(b+4+2*k) ≤ 4*r
  by_contra! hbad
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hbad hD)
def Anchor (a m : ℕ) : Prop :=
  a ≤ m ∧ (m < a+2 ∨ expected a m < expected a (m-2)+a)
theorem anchor_bounded (a m : ℕ) (ha : 3 ≤ a) (hs : Anchor a m) :
    m ≤ a+a*(a-2)*(a-2)+1 := by
  by_contra! hn
  have hp : a ≤ m-2 := by omega
  have hc : a*(a-2)*(a-2) ≤ a-2+2*(m-2) := by omega
  have he := expected_step_eq_of_tail a (m-2) ha hp hc
  have hw : m-2+2=m := by omega
  rw [hw] at he
  rcases hs.2 with h | h <;> omega
theorem all_widths_of_anchors (a : ℕ) (ha : 3 ≤ a) (P : ℕ → Prop)
    (hseed : ∀ m, Anchor a m → m ≤ a+a*(a-2)*(a-2)+1 → P m)
    (hstep : ∀ m, a ≤ m → expected a (m+2) = expected a m+a → P m → P (m+2)) :
    ∀ m, a ≤ m → P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ham
    by_cases hs : Anchor a m
    · exact hseed m hs (anchor_bounded a m ha hs)
    · have hm : a+2 ≤ m := by
        by_contra! hh
        exact hs ⟨ham, Or.inl hh⟩
      have hp : a ≤ m-2 := by omega
      have hw : m-2+2=m := by omega
      have hle := expected_step_le a (m-2) (by omega) (by omega)
      rw [hw] at hle
      have hge : expected a (m-2)+a ≤ expected a m := by
        by_contra! hh
        exact hs ⟨ham, Or.inr hh⟩
      have he : expected a (m-2+2) = expected a (m-2)+a := by
        rw [hw]
        exact le_antisymm hle hge
      have H := hstep (m-2) hp he (ih (m-2) (by omega) hp)
      rwa [hw] at H
def BoundedSquare (a m : ℕ) : Prop :=
  let r := expected a m
  let D := 2*(a*m*m)+1
  ∃ x : Fin r → Fin a → Fin D,
  ∃ y : Fin r → Fin m → Fin D,
  ∃ z : Fin r → Fin m → Fin D,
    ∀ T : Fin a → Fin m → Fin m → ℂ,
      ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin m → ℂ,
      ∃ w : Fin r → Fin m → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))
theorem literal_h2_of_finite_anchors
    (hseed : ∀ a m, 4 ≤ a → a ≠ 5 → a ≠ 6 → a ≠ 7 →
      Anchor a m → m ≤ a+a*(a-2)*(a-2)+1 → BoundedSquare a m)
    (hstep : ∀ a m, 4 ≤ a → a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≤ m →
      expected a (m+2) = expected a m+a → BoundedSquare a m → BoundedSquare a (m+2)) :
    ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
      (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
      a ≠ 5 → a ≠ 6 → a ≠ 7 → BoundedSquare a m := by
  intro a m ha ham _ hexc h5 h6 h7
  by_cases he : a=3
  · subst a
    exact ThreeSliceAllWidths.official_three m ham hexc
  · have h4 : 4 ≤ a := by omega
    exact all_widths_of_anchors a ha (BoundedSquare a) (fun n => hseed a n h4 h5 h6 h7)
      (fun n => hstep a n h4 h5 h6 h7) m ham
end ResearchVerification.Friedland.SquareWidthAnchors
end
section
namespace ResearchVerification.Friedland.GenericSquareGrowth
open GroupedCollisionGlue TensorBorderGlue
open scoped BigOperators
open MvPolynomial
variable {A B R : Type} [Fintype R]
def Spans (A B R : Type) [Fintype R] : Prop :=
  ∃ X : R → A → ℂ, ∃ Y Z : R → B → ℂ,
    ∀ T : A → B → B → ℂ,
      ∃ u : R → A → ℂ, ∃ v w : R → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(Y t j*Z t k)+
          X t i*(v t j*Z t k)+X t i*(Y t j*w t k))
theorem reindex {A' B' R' : Type} [Fintype R']
    (ea : A' ≃ A) (eb : B' ≃ B) (er : R' ≃ R)
    (hs : Spans A B R) : Spans A' B' R' := by
  obtain ⟨X,Y,Z,h⟩ := hs
  refine ⟨fun t i => X (er t) (ea i), fun t j => Y (er t) (eb j),
    fun t k => Z (er t) (eb k), ?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩ := h (fun i j k => T (ea.symm i) (eb.symm j) (eb.symm k))
  refine ⟨fun t i => u (er t) (ea i), fun t j => v (er t) (eb j),
    fun t k => w (er t) (eb k), ?_⟩
  intro i j k
  have H := ht (ea i) (eb j) (eb k)
  simp only [Equiv.symm_apply_apply] at H
  exact H.trans (er.sum_comp (fun t => u t (ea i)*(Y t (eb j)*Z t (eb k))+
    X t (ea i)*(v t (eb j)*Z t (eb k))+X t (ea i)*(Y t (eb j)*w t (eb k)))).symm
section Matrix
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
theorem spans_of_matrix (X : R → A → ℂ) (Y Z : R → B → ℂ)
    (hs : Function.Surjective (tangent X Y Z).mulVec) : Spans A B R := by
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨w,hw⟩ := hs (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => w (t,.inl i), fun t j => w (t,.inr (.inl j)),
    fun t k => w (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hw (i,j,k)).symm.trans (matrix_action X Y Z w i j k)
theorem base_of_spans {H S : Type} [Fintype H] [DecidableEq H] [Fintype S]
    (hs : Spans A B R) : BaseWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S) := by
  obtain ⟨X,Y,Z,h⟩ := hs
  let x : Param A B H R S → ℂ := fun p => match p with
    | .inl (t,.inl i) => X t i
    | .inl (t,.inr (.inl j)) => Y t j
    | .inl (t,.inr (.inr k)) => Z t k
    | .inr _ => 0
  have hm : ((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).submatrix
      oldRow oldCol).map (eval x) = tangent X Y Z := by
    ext ⟨i,j,k⟩ ⟨t,d⟩
    rcases d with i'|j'|k'
    · by_cases he : i'=i <;>
        simp [Matrix.map_apply,Matrix.submatrix_apply,fullMatrix,oldRow,oldCol,
          tangent,yp,zp,x,he]
    · by_cases he : j'=j <;>
        simp [Matrix.map_apply,Matrix.submatrix_apply,fullMatrix,oldRow,oldCol,
          tangent,xp,zp,x,he]
    · by_cases he : k'=k <;>
        simp [Matrix.map_apply,Matrix.submatrix_apply,fullMatrix,oldRow,oldCol,
          tangent,xp,yp,x,he]
  refine ⟨x,?_⟩
  rw [hm]
  intro T
  obtain ⟨u,v,w,hu⟩ := h (fun i j k => T (i,j,k))
  let q : OldCol A B R → ℂ := fun (t,d) => d.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨q,?_⟩
  funext p
  obtain ⟨i,j,k⟩ := p
  rw [matrix_action]
  exact (hu i j k).symm
theorem grow_spans {H S : Type} [Fintype H] [DecidableEq H] [Fintype S]
    (hb : Spans A B R)
    (hr : BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) :
    Spans A (Axis B H) (Pt R S) := by
  obtain ⟨x,hx⟩ := TensorBorderGlue.grow (base_of_spans hb) hr
  rw [evaluate_full] at hx
  exact spans_of_matrix _ _ _ hx
end Matrix
theorem spans_of_bounded (a m : ℕ) (hs : SquareWidthAnchors.BoundedSquare a m) :
    Spans (Fin a) (Fin m) (Fin (SquareWidthAnchors.expected a m)) := by
  obtain ⟨x,y,z,h⟩ := hs
  exact ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val,h⟩
theorem bounded_of_spans (a m : ℕ)
    (hs : Spans (Fin a) (Fin m) (Fin (SquareWidthAnchors.expected a m))) :
    SquareWidthAnchors.BoundedSquare a m :=
  BoundedGrid.bounded_of_witness hs
end ResearchVerification.Friedland.GenericSquareGrowth
end
section
namespace ResearchVerification.Friedland.SquareH2.ModularKernelLift
open Matrix GroupedCollisionGlue
open scoped BigOperators
theorem surjective {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (A : Matrix D Q ℤ)
    (hk : ∀ v : Q → ZMod 1009,
      (A.map (Int.castRingHom (ZMod 1009))).mulVec v=0 → v=0) :
    Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let M : Matrix Q D (ZMod 1009) := A.transpose.map (Int.castRingHom (ZMod 1009))
  have hind : LinearIndependent (ZMod 1009) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hh : (A.map (Int.castRingHom (ZMod 1009))).mulVec f=0 := by
      funext d
      simpa [M,Matrix.row,Matrix.mulVec,dotProduct,Matrix.map_apply,
        Matrix.transpose_apply,mul_comm] using congrFun hf d
    exact congrFun (hk f hh) q
  have hdim : Module.finrank (ZMod 1009) (LinearMap.range M.mulVecLin) =
      Module.finrank (ZMod 1009) (Q → ZMod 1009) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  have hs : Function.Surjective M.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  choose v hv using fun q : Q => hs (fun i => if i=q then 1 else 0)
  let B : Matrix D Q ℤ := fun d q => (v q d).val
  have hB (d : D) (q : Q) : (B.map (Int.castRingHom (ZMod 1009))) d q=v q d := by
    change (((v q d).val : ℤ) : ZMod 1009)=v q d
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  apply modular_right_inverse_lift 1009 A.transpose B
  ext i j
  simp only [Matrix.mul_apply,hB]
  have H := congrFun (hv j) i
  simpa [M,Matrix.mulVec,dotProduct,Matrix.one_apply] using H
theorem transport {Q D I J : Type} [Fintype D] [Fintype J]
    (M : Matrix I J ℂ) (A : Matrix D Q ℤ)
    (e : Q ≃ I) (c : D ≃ J)
    (he : ∀ i j,M (e i) (c j)=(A j i:ℂ))
    (hs : Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec) :
    Function.Surjective M.mulVec := by
  intro T
  obtain ⟨v,hv⟩ := hs (fun q => T (e q))
  refine ⟨fun j => v (c.symm j),?_⟩
  funext i
  obtain ⟨q,rfl⟩ := e.surjective i
  change (∑ j,M (e q) j*v (c.symm j))=T (e q)
  rw [← c.sum_comp (fun j => M (e q) j*v (c.symm j))]
  simp only [Equiv.symm_apply_apply,he]
  exact congrFun hv q
end ResearchVerification.Friedland.SquareH2.ModularKernelLift
end
section
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFiniteKernel
open Matrix
open scoped BigOperators
abbrev F := ZMod 1009
abbrev Coord (h b c p w : ℕ) :=
  Fin c ⊕ ((Fin h × Fin b) ⊕ (Fin p × Fin w))
def headCol {h b c p w : ℕ} (i : Fin h) (j : Fin (b+c)) : Coord h b c p w :=
  match (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j with
  | .inl k => .inr (.inl (i,k))
  | .inr k => .inl k
theorem headCol_injective {h b c p w : ℕ} (i : Fin h) :
    Function.Injective (headCol (b:=b) (c:=c) (p:=p) (w:=w) i) := by
  intro j k H
  let e : Fin b ⊕ Fin c ≃ Fin (b+c) := finSumFinEquiv
  apply e.symm.injective
  change (match e.symm j with
    | .inl u => (Sum.inr (Sum.inl (i,u)) : Coord h b c p w)
    | .inr u => Sum.inl u) =
    (match e.symm k with
    | .inl u => Sum.inr (Sum.inl (i,u))
    | .inr u => Sum.inl u) at H
  cases hj : e.symm j <;> cases hk : e.symm k <;> simp_all
theorem restricted_row_zero {K Q D U : Type} [Field K] [Fintype Q] [DecidableEq Q]
    [Fintype U] (A : Matrix D Q K) (e : U → Q) (he : Function.Injective e)
    (d : D) (v : Q → K) (hv : A.mulVec v d=0)
    (hs : ∀ q,q ∉ Set.range e → A d q*v q=0) :
    ∑ j,A d (e j)*v (e j)=0 := by
  classical
  let w : Q → K := fun q => ∑ j : U,if e j=q then v (e j) else 0
  have hprod (q : Q) : A d q*w q=A d q*v q := by
    by_cases hq : q ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hq
      simp [w,he.eq_iff]
    · have hw : w q=0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact if_neg (fun hj => hq ⟨j,hj⟩)
      rw [hw,mul_zero,hs q hq]
  calc
    _ = A.mulVec w d := (TensorBorderGlue.mulVec_column_extension A e
      (fun j => v (e j)) d).symm
    _ = A.mulVec v d := by
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_congr rfl (fun q _ => hprod q)
    _ = 0 := hv
variable {h b c p w l s t : ℕ} {D : Type}
def coreMatrix (A : Matrix D (Coord h b c p w) ℤ) (rows : Fin s → D) :
    Matrix (Fin s) (Fin c) ℤ := fun i j => A (rows i) (.inl j)
def localMatrix (A : Matrix D (Coord h b c p w) ℤ) (rows : Fin h → Fin l → D)
    (i : Fin h) : Matrix (Fin l) (Fin (b+c)) ℤ :=
  fun u j => A (rows i u) (headCol i j)
def crossMatrix (A : Matrix D (Coord h b c p w) ℤ) (rows : Fin p → Fin t → D)
    (i : Fin p) : Matrix (Fin t) (Fin w) ℤ :=
  fun u j => A (rows i u) (.inr (.inr (i,j)))
def modM {I J : Type} (A : Matrix I J ℤ) : Matrix I J F :=
  A.map (Int.castRingHom F)
def localVec (v : Fin c → F) (z : Fin b → F) : Fin (b+c) → F :=
  fun j => Sum.elim z v ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j)
theorem global_zero (A : Matrix D (Coord h b c p w) ℤ)
    (cr : Fin s → D) (lr : Fin h → Fin l → D) (xr : Fin p → Fin t → D)
    (hcr : ∀ i q,modM A (cr i) (.inr q)=0)
    (hlb : ∀ i u j k,j≠i → modM A (lr i u) (.inr (.inl (j,k)))=0)
    (hlx : ∀ i u j k,modM A (lr i u) (.inr (.inr (j,k)))=0)
    (hxx : ∀ i u j k,j≠i → modM A (xr i u) (.inr (.inr (j,k)))=0)
    (hlocal : ∀ (v : Fin c → F) (z : Fin h → Fin b → F),
      (modM (coreMatrix A cr)).mulVec v=0 →
      (∀ i,(modM (localMatrix A lr i)).mulVec (localVec v (z i))=0) →
      v=0 ∧ ∀ i,z i=0)
    (hcross : ∀ i (v : Fin w → F),(modM (crossMatrix A xr i)).mulVec v=0 → v=0)
    (f : Coord h b c p w → F) (hf : (modM A).mulVec f=0) : f=0 := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let v : Fin c → F := fun j => f (.inl j)
  let z : Fin h → Fin b → F := fun i j => f (.inr (.inl (i,j)))
  have hc : (modM (coreMatrix A cr)).mulVec v=0 := by
    funext u
    apply restricted_row_zero (modM A) Sum.inl Sum.inl_injective (cr u) f
      (congrFun hf (cr u))
    intro j hj
    cases j with
    | inl j => exact False.elim (hj ⟨j,rfl⟩)
    | inr j => rw [hcr u j,zero_mul]
  have hl (i : Fin h) : (modM (localMatrix A lr i)).mulVec (localVec v (z i))=0 := by
    funext u
    have H := restricted_row_zero (modM A) (headCol i) (headCol_injective i)
      (lr i u) f (congrFun hf (lr i u)) (by
        intro j hj
        cases j with
        | inl k =>
          exact False.elim (hj ⟨finSumFinEquiv (.inr k),by simp [headCol]⟩)
        | inr j =>
          rcases j with ⟨j,k⟩|⟨j,k⟩
          · by_cases e : j=i
            · subst j
              exact False.elim (hj ⟨finSumFinEquiv (.inl k),by simp [headCol]⟩)
            · rw [hlb i u j k e,zero_mul]
          · rw [hlx i u j k,zero_mul])
    have he (j : Fin (b+c)) : f (headCol i j)=localVec v (z i) j := by
      unfold headCol localVec
      rcases hcase : (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j with u|u <;>
        simp [v,z]
    simpa only [he,Matrix.mulVec,dotProduct,Pi.zero_apply,modM,localMatrix,Matrix.map_apply] using H
  obtain ⟨hv,hz⟩ := hlocal v z hc hl
  have hx (i : Fin p) : (fun j : Fin w => f (.inr (.inr (i,j))))=0 := by
    apply hcross i
    funext u
    apply restricted_row_zero (modM A) (fun j : Fin w => .inr (.inr (i,j)))
      (by intro j k H; simpa using H) (xr i u) f (congrFun hf (xr i u))
    intro j hj
    cases j with
    | inl j =>
      have H := congrFun hv j
      change f (.inl j)=0 at H
      rw [H,mul_zero]
    | inr j =>
      rcases j with ⟨j,k⟩|⟨j,k⟩
      · have H := congrFun (hz j) k
        change f (.inr (.inl (j,k)))=0 at H
        rw [H,mul_zero]
      · by_cases e : j=i
        · subst j
          exact False.elim (hj ⟨k,rfl⟩)
        · rw [hxx i u j k e,zero_mul]
  funext j
  rcases j with j|⟨j,k⟩|⟨j,k⟩
  · exact congrFun hv j
  · exact congrFun (hz j) k
  · exact congrFun (hx j) k
theorem split_row (M : Matrix (Fin l) (Fin (b+c)) F)
    (v : Fin c → F) (z : Fin b → F) (i : Fin l) :
    M.mulVec (localVec v z) i=
      (∑ j : Fin b,M i (finSumFinEquiv (.inl j))*z j)+
      (∑ j : Fin c,M i (finSumFinEquiv (.inr j))*v j) := by
  let e : Fin b ⊕ Fin c ≃ Fin (b+c) := finSumFinEquiv
  unfold Matrix.mulVec dotProduct
  rw [← e.sum_comp (fun j => M i j*localVec v z j)]
  simp [Fintype.sum_sum_type,localVec,e]
abbrev Tab (l b c : ℕ) := RectangularReplay1009.Table l (b+c)
def reduced (A : Matrix (Fin l) (Fin (b+c)) ℤ)
    (tr : List (Fin l × Fin (b+c))) : Tab l b c :=
  RectangularReplay1009.replay (RectangularReplay1009.ofMatrix A) tr
def borderMinor (E : Tab l b c) (rb : Fin b → Fin l) : Matrix (Fin b) (Fin b) ℤ :=
  fun i j => RectangularReplay1009.entry E (rb i) (finSumFinEquiv (.inl j))
def residual (E : Tab l b c) (rr : Fin t → Fin l) : Matrix (Fin t) (Fin c) ℤ :=
  fun i j => RectangularReplay1009.entry E (rr i) (finSumFinEquiv (.inr j))
def stackMinor (C : Matrix (Fin s) (Fin c) ℤ) (E : Fin h → Tab l b c)
    (rr : Fin t → Fin l) (choose : Fin c → Fin s ⊕ (Fin h × Fin t)) :
    Matrix (Fin c) (Fin c) ℤ :=
  fun i j => match choose i with
    | .inl u => C u j
    | .inr (u,v) => residual (E u) rr v j
theorem check_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (tr : List (Fin n × Fin n))
    (hc : CompactElimination1009.check (CompactElimination1009.ofMatrix A) tr=true) :
    IsUnit (modM A) := by
  have H := CompactElimination1009.check_unit (CompactElimination1009.ofMatrix A) tr hc
  rw [CompactElimination1009.asMod_ofMatrix] at H
  exact H
theorem local_zero (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ)
    (tr : Fin h → List (Fin l × Fin (b+c)))
    (rb : Fin b → Fin l) (rr : Fin t → Fin l)
    (choose : Fin c → Fin s ⊕ (Fin h × Fin t))
    (hz : ∀ i u j,RectangularReplay1009.entry (reduced (A i) (tr i)) (rr u)
      (finSumFinEquiv (.inl j)) % 1009=0)
    (hb : ∀ i,IsUnit (modM (borderMinor (reduced (A i) (tr i)) rb)))
    (hs : IsUnit (modM (stackMinor C (fun i => reduced (A i) (tr i)) rr choose)))
    (v : Fin c → F) (z : Fin h → Fin b → F)
    (hc : (modM C).mulVec v=0)
    (ha : ∀ i,(modM (A i)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let E := fun i => reduced (A i) (tr i)
  have he (i : Fin h) : (RectangularReplay1009.asMod (E i)).mulVec (localVec v (z i))=0 := by
    apply RectangularReplay1009.replay_kernel
    rw [RectangularReplay1009.asMod_ofMatrix]
    exact ha i
  have hres (i : Fin h) (u : Fin t) : (modM (residual (E i) rr)).mulVec v u=0 := by
    have H := congrFun (he i) (rr u)
    rw [split_row] at H
    have H0 : (∑ j : Fin b,RectangularReplay1009.asMod (E i) (rr u)
        (finSumFinEquiv (.inl j))*z i j)=0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hh := hz i u j
      have hval : RectangularReplay1009.asMod (E i) (rr u)
          (finSumFinEquiv (.inl j))=0 := by
        let x : ℤ := RectangularReplay1009.entry (E i) (rr u)
          (finSumFinEquiv (.inl j))
        change (x : F)=0
        have hx : x % 1009=0 := hh
        have hm : ((x % 1009 : ℤ) : ZMod 1009)=(x : ZMod 1009) :=
          ZMod.intCast_mod x 1009
        rw [← hm,hx,Int.cast_zero]
      rw [hval,zero_mul]
    rw [H0,zero_add] at H
    exact H
  have hstack : (modM (stackMinor C E rr choose)).mulVec v=0 := by
    funext i
    cases H : choose i with
    | inl u =>
      simpa [modM,stackMinor,Matrix.mulVec,dotProduct,H] using congrFun hc u
    | inr u =>
      rcases u with ⟨j,k⟩
      simpa [modM,stackMinor,Matrix.mulVec,dotProduct,H] using hres j k
  have hv : v=0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hs
    rw [hstack,Matrix.mulVec_zero]
  refine ⟨hv,?_⟩
  intro i
  apply Matrix.mulVec_injective_iff_isUnit.mpr (hb i)
  rw [Matrix.mulVec_zero]
  funext j
  have H := congrFun (he i) (rb j)
  rw [split_row,hv] at H
  simpa [modM,borderMinor,Matrix.mulVec,dotProduct,RectangularReplay1009.asMod,E] using H
end ResearchVerification.Friedland.SquareH2.HeadCoreFiniteKernel
end
section
namespace ResearchVerification.Friedland.SquareH2.HeadCoreJointLift
open Matrix
open HeadCoreFiniteKernel (modM)
open scoped BigOperators
variable {h b c l s : ℕ}
def localVec {K : Type} (v : Fin c → K) (z : Fin b → K) : Fin (b+c) → K :=
  fun j => Sum.elim z v ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j)
def joint {K : Type} [Zero K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K) :
    Matrix (Fin s ⊕ (Fin h × Fin l)) (Fin c ⊕ (Fin h × Fin b)) K :=
  fun u j => match u,j with
    | .inl u, .inl j => C u j
    | .inl _, .inr _ => 0
    | .inr (i,u), .inl j => A i u (finSumFinEquiv (.inr j))
    | .inr (i,u), .inr (j,k) =>
        if i=j then A i u (finSumFinEquiv (.inl k)) else 0
theorem joint_map {K L : Type} [Semiring K] [Semiring L]
    (f : K →+* L) (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K) :
    (joint C A).map f=joint (C.map f) (fun i => (A i).map f) := by
  ext u j
  rcases u with u|⟨i,u⟩ <;> rcases j with j|⟨v,k⟩
  · rfl
  · simp [joint,Matrix.map_apply]
  · rfl
  · by_cases H : i=v <;> simp [joint,Matrix.map_apply,H]
theorem core_apply {K : Type} [Field K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K)
    (f : Fin c ⊕ (Fin h × Fin b) → K) (u : Fin s) :
    (joint C A).mulVec f (.inl u)=C.mulVec (fun j => f (.inl j)) u := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,joint]
theorem local_apply {K : Type} [Field K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K)
    (f : Fin c ⊕ (Fin h × Fin b) → K) (i : Fin h) (u : Fin l) :
    (joint C A).mulVec f (.inr (i,u))=
      (A i).mulVec (localVec (fun j => f (.inl j))
        (fun k => f (.inr (i,k)))) u := by
  classical
  let e : Fin b ⊕ Fin c ≃ Fin (b+c) := finSumFinEquiv
  unfold Matrix.mulVec dotProduct
  rw [← e.sum_comp (fun j => A i u j*
    localVec (fun j => f (.inl j)) (fun k => f (.inr (i,k))) j)]
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,joint,localVec,e,
    ite_mul,add_comm]
theorem kernel {K : Type} [Field K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K)
    (H : ∀ (v : Fin c → K) (z : Fin h → Fin b → K),C.mulVec v=0 →
      (∀ i,(A i).mulVec (localVec v (z i))=0) → v=0 ∧ ∀ i,z i=0)
    (f : Fin c ⊕ (Fin h × Fin b) → K) (hf : (joint C A).mulVec f=0) : f=0 := by
  let v : Fin c → K := fun j => f (.inl j)
  let z : Fin h → Fin b → K := fun i j => f (.inr (i,j))
  have hc : C.mulVec v=0 := by
    funext u
    rw [← core_apply C A f u]
    exact congrFun hf (.inl u)
  have ha (i : Fin h) : (A i).mulVec (localVec v (z i))=0 := by
    funext u
    rw [← local_apply C A f i u]
    exact congrFun hf (.inr (i,u))
  obtain ⟨hv,hz⟩ := H v z hc ha
  funext j
  rcases j with j|⟨i,j⟩
  · exact congrFun hv j
  · exact congrFun (hz i) j
theorem complex_kernel {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (A : Matrix D Q ℤ)
    (H : ∀ v : Q → ZMod 1009,(modM A).mulVec v=0 → v=0)
    (v : Q → ℂ) (hv : (A.map (Int.castRingHom ℂ)).mulVec v=0) : v=0 := by
  classical
  have hs := ModularKernelLift.surjective A H
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hleft : B.transpose*(A.map (Int.castRingHom ℂ))=1 := by
    have hh := congrArg Matrix.transpose hB
    have ht : (A.transpose.map (Int.castRingHom ℂ)).transpose=
        A.map (Int.castRingHom ℂ) := by
      ext i j
      rfl
    rw [Matrix.transpose_mul] at hh
    change B.transpose * (A.transpose.map (Int.castRingHom ℂ)).transpose = (1 : Matrix Q Q ℂ).transpose at hh
    rw [ht,Matrix.transpose_one] at hh
    exact hh
  have hh := congrArg B.transpose.mulVec hv
  rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact hh
theorem complex_local_zero (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ)
    (H : ∀ (v : Fin c → ZMod 1009) (z : Fin h → Fin b → ZMod 1009),
      (modM C).mulVec v=0 →
      (∀ i,(modM (A i)).mulVec (HeadCoreFiniteKernel.localVec v (z i))=0) →
      v=0 ∧ ∀ i,z i=0)
    (v : Fin c → ℂ) (z : Fin h → Fin b → ℂ)
    (hc : (C.map (Int.castRingHom ℂ)).mulVec v=0)
    (ha : ∀ i,((A i).map (Int.castRingHom ℂ)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let J := joint C A
  have hJ (f : Fin c ⊕ (Fin h × Fin b) → ZMod 1009) (hf : (modM J).mulVec f=0) :
      f=0 := by
    apply kernel (modM C) (fun i => modM (A i)) H f
    change (J.map (Int.castRingHom (ZMod 1009))).mulVec f=0 at hf
    rw [show J=joint C A from rfl,joint_map] at hf
    exact hf
  let f : Fin c ⊕ (Fin h × Fin b) → ℂ := Sum.elim v (fun p => z p.1 p.2)
  have hf : (J.map (Int.castRingHom ℂ)).mulVec f=0 := by
    rw [show J=joint C A from rfl,joint_map]
    funext u
    rcases u with u|⟨i,u⟩
    · rw [core_apply]
      exact congrFun hc u
    · rw [local_apply]
      exact congrFun (ha i) u
  have hz := complex_kernel J hJ f hf
  exact ⟨by funext j; exact congrFun hz (.inl j),
    fun i => by funext j; exact congrFun hz (.inr (i,j))⟩
end ResearchVerification.Friedland.SquareH2.HeadCoreJointLift
end
section
namespace ResearchVerification.Friedland.SquareH2.HeadCoreSupport
open GroupedCollisionGlue
open scoped BigOperators
section General
variable {K I B R H : Type*} [Field K] [Fintype I] [Fintype B]
def inside (block : B → Option H) (b : Option H) (j : B) : Prop :=
  block j = none ∨ block j = b
def covered (block : B → Option H) (j k : B) : Prop :=
  block j = none ∨ block k = none ∨ block j = block k
def crossRegion (block : B → Option H) (b c : H) (j k : B) : Prop :=
  block j = some b ∧ block k = some c
noncomputable def cut (P : B → B → Prop) (F : I × B × B → K) :
    I × B × B → K := by
  classical
  exact fun q => if P q.2.1 q.2.2 then F q else 0
noncomputable def restrict (P : B → Prop) (v : B → K) : B → K := by
  classical
  exact fun j => if P j then v j else 0
def Supported (block : B → Option H) (owner : R → Option H)
    (V : R → B → K) : Prop :=
  ∀ t j, ¬ inside block (owner t) j → V t j = 0
def LocalTest (_block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K) (b : Option H)
    (G : I × B × B → K) : Prop :=
  ∀ t, owner t=b ∨ owner t=none →
    (∀ u : I → K, eval3 G u (Y t) (Z t)=0) ∧
    (∀ v : B → K, eval3 G (X t) v (Z t)=0) ∧
    (∀ w : B → K, eval3 G (X t) (Y t) w=0)
def CrossTest (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K) (b c : H)
    (G : I × B × B → K) : Prop :=
  (∀ t, owner t=some c → ∀ v : B → K, eval3 G (X t) v (Z t)=0) ∧
  (∀ t, owner t=some b → ∀ w : B → K, eval3 G (X t) (Y t) w=0)
omit [Fintype B] in
theorem supported_local (block : B → Option H) (owner : R → Option H)
    (V : R → B → K) (hv : Supported block owner V)
    (t : R) (b : Option H) (ht : owner t=b ∨ owner t=none)
    (j : B) (hj : ¬ inside block b j) : V t j=0 := by
  apply hv t j
  rcases ht with ht|ht
  · simpa only [ht] using hj
  · intro hi
    apply hj
    rw [ht] at hi
    exact Or.inl (hi.elim id id)
theorem local_of_conormal (block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (F : I × B × B → K) (hF : Conormal X Y Z F)
    (b : Option H) :
    LocalTest block owner X Y Z b
      (cut (fun j k => inside block b j ∧ inside block b k) F) := by
  classical
  intro t ht
  have hY := supported_local block owner Y hy t b ht
  have hZ := supported_local block owner Z hz t b ht
  refine ⟨?_,?_,?_⟩
  · intro u
    calc
      _ = eval3 F u (Y t) (Z t) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : inside block b q.2.1 <;>
          by_cases hk : inside block b q.2.2
        · simp [cut,hj,hk]
        · simp [cut,hj,hk,hZ _ hk]
        · simp [cut,hj,hk,hY _ hj]
        · simp [cut,hj,hk,hY _ hj]
      _ = 0 := hF.1 t u
  · intro v
    calc
      _ = eval3 F (X t) (restrict (inside block b) v) (Z t) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : inside block b q.2.1 <;>
          by_cases hk : inside block b q.2.2
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk,hZ _ hk]
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk]
      _ = 0 := hF.2.1 t _
  · intro w
    calc
      _ = eval3 F (X t) (Y t) (restrict (inside block b) w) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : inside block b q.2.1 <;>
          by_cases hk : inside block b q.2.2
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk,hY _ hj]
        · simp [cut,restrict,hj,hk]
      _ = 0 := hF.2.2 t _
theorem cross_of_conormal (block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (F : I × B × B → K) (hF : Conormal X Y Z F)
    (h0 : ∀ q : I × B × B, covered block q.2.1 q.2.2 → F q=0)
    (b c : H) : CrossTest owner X Y Z b c (cut (crossRegion block b c) F) := by
  classical
  constructor
  · intro t ht v
    calc
      _ = eval3 F (X t) (restrict (fun j => block j=some b) v) (Z t) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : block q.2.1=some b
        · by_cases hk : block q.2.2=some c
          · simp [cut,crossRegion,restrict,hj,hk]
          · by_cases hc : block q.2.2=none
            · have hq := h0 q (Or.inr (Or.inl hc))
              simp [cut,crossRegion,restrict,hj,hk,hq]
            · have hq := hz t q.2.2 (by simp [inside,ht,hc,hk])
              simp [cut,crossRegion,restrict,hj,hk,hq]
        · simp [cut,crossRegion,restrict,hj]
      _ = 0 := hF.2.1 t _
  · intro t ht w
    calc
      _ = eval3 F (X t) (Y t) (restrict (fun k => block k=some c) w) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hk : block q.2.2=some c
        · by_cases hj : block q.2.1=some b
          · simp [cut,crossRegion,restrict,hj,hk]
          · by_cases hc : block q.2.1=none
            · have hq := h0 q (Or.inl hc)
              simp [cut,crossRegion,restrict,hj,hk,hq]
            · have hq := hy t q.2.1 (by simp [inside,ht,hc,hj])
              simp [cut,crossRegion,restrict,hj,hk,hq]
        · simp [cut,crossRegion,restrict,hk]
      _ = 0 := hF.2.2 t _
theorem conormal_zero (block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (hlocal : ∀ F : I × B × B → K,
      (∀ b : Option H, LocalTest block owner X Y Z b
        (cut (fun j k => inside block b j ∧ inside block b k) F)) →
      ∀ q : I × B × B, covered block q.2.1 q.2.2 → F q=0)
    (hcross : ∀ b c : H, b≠c → ∀ F : I × B × B → K,
      (∀ q : I × B × B, ¬ crossRegion block b c q.2.1 q.2.2 → F q=0) →
      CrossTest owner X Y Z b c F → F=0)
    (F : I × B × B → K) (hF : Conormal X Y Z F) : F=0 := by
  classical
  have h0 := hlocal F (local_of_conormal block owner X Y Z hy hz F hF)
  funext q
  by_cases hc : covered block q.2.1 q.2.2
  · exact h0 q hc
  · cases hj : block q.2.1 with
    | none => exact False.elim (hc (Or.inl hj))
    | some b =>
      cases hk : block q.2.2 with
      | none => exact False.elim (hc (Or.inr (Or.inl hk)))
      | some c =>
        have hbc : b≠c := by
          intro he
          subst c
          exact hc (Or.inr (Or.inr (hj.trans hk.symm)))
        have hG := hcross b c hbc (cut (crossRegion block b c) F)
          (by intro v hv; simp [cut,hv])
          (cross_of_conormal block owner X Y Z hy hz F hF h0 b c)
        simpa [cut,crossRegion,hj,hk] using congrFun hG q
end General
variable {I B R : Type} {H : Type*} [Fintype I] [Fintype B]
variable [Fintype R] [DecidableEq I] [DecidableEq B]
theorem spans (block : B → Option H) (owner : R → Option H)
    (X : R → I → ℂ) (Y Z : R → B → ℂ)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (hlocal : ∀ F : I × B × B → ℂ,
      (∀ b : Option H, LocalTest block owner X Y Z b
        (cut (fun j k => inside block b j ∧ inside block b k) F)) →
      ∀ q : I × B × B, covered block q.2.1 q.2.2 → F q=0)
    (hcross : ∀ b c : H, b≠c → ∀ F : I × B × B → ℂ,
      (∀ q : I × B × B, ¬ crossRegion block b c q.2.1 q.2.2 → F q=0) →
      CrossTest owner X Y Z b c F → F=0) :
    GenericSquareGrowth.Spans I B R := by
  exact ⟨X,Y,Z,spans_of_conormal_zero X Y Z
    (conormal_zero block owner X Y Z hy hz hlocal hcross)⟩
end ResearchVerification.Friedland.SquareH2.HeadCoreSupport
end
section
namespace ResearchVerification.Friedland.SquareH2.UniversalTwoHeadCross
theorem cross_kernel_zero {I K : Type*} [Field K]
    (σ : I ≃ I) (s : I → K) (hs : ∀ i, s i ≠ s (σ i))
    (F : I → Fin 2 → Fin 2 → K)
    (hY : ∀ i v, F i 0 v + s i * F i 1 v = 0)
    (hZ : ∀ i u, F i u 0 + s i * F i u 1 +
      (F (σ i) u 0 + s i * F (σ i) u 1) = 0) :
    F = 0 := by
  have h0 (i : I) (v : Fin 2) : F i 0 v = -(s i * F i 1 v) := by
    linear_combination hY i v
  let P (i : I) (t : K) := F i 1 0 + t * F i 1 1
  have hpair (i : I) : P i (s i) = 0 ∧ P (σ i) (s i) = 0 := by
    have H1 : P i (s i) + P (σ i) (s i) = 0 := hZ i 1
    have H0 := hZ i 0
    rw [h0 i 0, h0 i 1, h0 (σ i) 0, h0 (σ i) 1] at H0
    have H2 : (s (σ i) - s i) * P i (s i) = 0 := by
      dsimp [P] at H1 ⊢
      linear_combination H0 + s (σ i) * H1
    have HP := (mul_eq_zero.mp H2).resolve_left (sub_ne_zero.mpr (hs i).symm)
    have H3 := hZ i 1
    change P i (s i) + P (σ i) (s i) = 0 at H3
    rw [HP, zero_add] at H3
    exact ⟨HP,H3⟩
  have hz1 (i : I) : F i 1 1 = 0 := by
    let j := σ.symm i
    have hj : σ j = i := σ.apply_symm_apply i
    have H1 := (hpair i).1
    have H2 := (hpair j).2
    rw [hj] at H2
    have hne' := hs j
    rw [hj] at hne'
    have hne : s i - s j ≠ 0 := sub_ne_zero.mpr hne'.symm
    have hmul : (s i - s j) * F i 1 1 = 0 := by
      dsimp [P] at H1 H2
      linear_combination H1 - H2
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hz0 (i : I) : F i 1 0 = 0 := by
    have H := (hpair i).1
    dsimp [P] at H
    simpa only [hz1 i, mul_zero, add_zero] using H
  funext i u v
  fin_cases u <;> fin_cases v
  · change F i 0 0 = 0
    rw [h0 i 0, hz0 i, mul_zero, neg_zero]
  · change F i 0 1 = 0
    rw [h0 i 1, hz1 i, mul_zero, neg_zero]
  · exact hz0 i
  · exact hz1 i
def nextIndex (n : ℕ) (i : Fin (n+2)) : Fin (n+2) :=
  if h : i.val+1<n+2 then ⟨i.val+1,h⟩ else 0
def prevIndex (n : ℕ) (i : Fin (n+2)) : Fin (n+2) :=
  if i.val=0 then ⟨n+1,by omega⟩ else ⟨i.val-1,by omega⟩
def cycle (n : ℕ) : Fin (n+2) ≃ Fin (n+2) where
  toFun := nextIndex n
  invFun := prevIndex n
  left_inv := by
    intro i
    apply Fin.ext
    unfold nextIndex prevIndex
    split <;> rename_i hi
    · change (if i.val+1=0 then n+1 else i.val+1-1)=i.val
      rw [if_neg (by omega : i.val+1≠0)]
      simp
    · simp only [Fin.val_zero,if_true,Fin.val_mk]
      omega
  right_inv := by
    intro i
    apply Fin.ext
    unfold prevIndex nextIndex
    split <;> rename_i hi
    · change (if h : n+1+1<n+2 then (⟨n+1+1,h⟩ : Fin (n+2)) else 0).val = i.val
      rw [dif_neg (by omega : ¬n+1+1<n+2)]
      simp [hi]
    · change (if h : i.val-1+1<n+2 then (⟨i.val-1+1,h⟩ : Fin (n+2)) else 0).val = i.val
      rw [dif_pos (by omega : i.val-1+1<n+2)]
      change i.val-1+1=i.val
      omega
theorem cycle_ne (n : ℕ) (i : Fin (n+2)) : i≠cycle n i := by
  intro h
  have H := congrArg Fin.val h
  change i.val=(nextIndex n i).val at H
  unfold nextIndex at H
  split at H
  · change i.val=i.val+1 at H
    omega
  · change i.val=0 at H
    omega
theorem complex_cycle_kernel (n : ℕ) (F : Fin (n+2) → Fin 2 → Fin 2 → ℂ)
    (hY : ∀ i v, F i 0 v + (i.val:ℂ) * F i 1 v = 0)
    (hZ : ∀ i u, F i u 0 + (i.val:ℂ) * F i u 1 +
      (F (cycle n i) u 0 + (i.val:ℂ) * F (cycle n i) u 1) = 0) :
    F = 0 := by
  apply cross_kernel_zero (cycle n) (fun i => (i.val:ℂ)) _ F hY hZ
  intro i h
  apply cycle_ne n i
  apply Fin.ext
  exact Nat.cast_injective h
end ResearchVerification.Friedland.SquareH2.UniversalTwoHeadCross
end
section
namespace ResearchVerification.Friedland.SquareH2.FieldPolynomialTransfer
open Matrix MvPolynomial
open scoped BigOperators
section Specialization
variable {F : Type} [Field F]
theorem injectivity_polynomial {I U P : Type} [Fintype I] [Fintype U]
    (M : Matrix I U (MvPolynomial P F)) (x₀ : P → F)
    (h₀ : Function.Injective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P F, Q ≠ 0 ∧ ∀ x : P → F,
      eval x Q ≠ 0 → Function.Injective (M.map (eval x)).mulVec := by
  classical
  let A := M.map (eval x₀)
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₀)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',B]
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  let D := B.map (MvPolynomial.C : F →+* MvPolynomial P F)*M
  have hEval (x : P → F) : eval x D.det=(B*M.map (eval x)).det := by
    have hconst : (B.map (MvPolynomial.C : F →+* MvPolynomial P F)).map
        (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show D=_ from rfl,
      Matrix.map_mul,hconst]
  have hvalue : eval x₀ D.det=1 := by rw [hEval,← show A=M.map (eval x₀) from rfl,hBA,Matrix.det_one]
  refine ⟨D.det,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [hEval] at hx
    have hi : Function.Injective (B*M.map (eval x)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro v w h
    apply hi
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]
theorem common_injective {K P : Type} [Fintype K] [Infinite F]
    (I U : K → Type) [∀ k,Fintype (I k)] [∀ k,Fintype (U k)]
    (M : ∀ k,Matrix (I k) (U k) (MvPolynomial P F))
    (h : ∀ k,∃ x : P → F,Function.Injective ((M k).map (eval x)).mulVec) :
    ∃ x : P → F,∀ k,Function.Injective ((M k).map (eval x)).mulVec := by
  classical
  choose x hx using h
  choose Q hQ hgood using fun k => injectivity_polynomial (M k) (x k) (hx k)
  have hprod : (∏ k,Q k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k)
  have he : ∃ v : P → F,eval v (∏ k,Q k) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [hn v,map_zero]
  obtain ⟨v,hv⟩ := he
  have H : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  exact ⟨v,fun k => hgood k v
    (Finset.prod_ne_zero_iff.mp H k (Finset.mem_univ k))⟩
theorem injective_map {L I U : Type} [Field L] [Fintype I] [Fintype U]
    (f : F →+* L) (A : Matrix I U F)
    (h : Function.Injective A.mulVec) :
    Function.Injective (A.map f).mulVec := by
  classical
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',B]
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  have hleft : B.map f * A.map f=1 := by
    rw [← Matrix.map_mul,hBA]
    ext i j
    by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,h]
  intro v w he
  have H := congrArg (B.map f).mulVec he
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.one_mulVec] at H
  exact H
noncomputable def weighted {I U : Type} (A : Matrix I U F)
    (e : I → U → ℕ) : Matrix I U (MvPolynomial Unit F) :=
  fun i j => C (A i j) * X () ^ e i j
theorem weighted_eval {I U : Type} (A : Matrix I U F)
    (e : I → U → ℕ) (t : F) :
    (weighted A e).map (eval (fun _ : Unit => t)) =
      (Matrix.of (fun i j => A i j * t ^ e i j)) := by
  ext i j
  simp [weighted,Matrix.map_apply]
theorem nonzero_parameter {I U : Type} [Fintype I] [Fintype U] [Infinite F]
    (A : Matrix I U F) (e : I → U → ℕ)
    (h : Function.Injective
      (Matrix.of (fun i j => A i j * (0:F)^e i j)).mulVec) :
    ∃ t : F, t≠0 ∧ Function.Injective
      (Matrix.of (fun i j => A i j * t^e i j)).mulVec := by
  have h0 : Function.Injective
      ((weighted A e).map (eval (fun _ : Unit => (0:F)))).mulVec := by
    rw [weighted_eval]
    exact h
  obtain ⟨Q,hQ,hgood⟩ := injectivity_polynomial (weighted A e) (fun _ => 0) h0
  have hn : Q*X () ≠ 0 := mul_ne_zero hQ (X_ne_zero ())
  have hex : ∃ v : Unit → F,eval v (Q*X ()) ≠ 0 := by
    by_contra! H
    apply hn
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  rw [map_mul,eval_X] at hv
  have hc : v=(fun _ => v ()) := by funext i; cases i; rfl
  refine ⟨v (), (mul_ne_zero_iff.mp hv).2,?_⟩
  have hi := hgood v (mul_ne_zero_iff.mp hv).1
  rw [hc,weighted_eval] at hi
  exact hi
end Specialization
section Transfer
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I]
noncomputable def liftParams (M : Matrix I J (MvPolynomial P ℤ)) :
    Matrix I J (MvPolynomial (P ⊕ (J × I)) ℤ) :=
  fun i j => rename Sum.inl (M i j)
noncomputable def rightParams :
    Matrix J I (MvPolynomial (P ⊕ (J × I)) ℤ) :=
  fun j i => X (.inr (j,i))
noncomputable def universalProduct (M : Matrix I J (MvPolynomial P ℤ)) :
    Matrix I I (MvPolynomial (P ⊕ (J × I)) ℤ) :=
  liftParams M * rightParams
noncomputable def universalDet (M : Matrix I J (MvPolynomial P ℤ)) :
    MvPolynomial (P ⊕ (J × I)) ℤ :=
  Matrix.det (universalProduct M)
theorem eval_universalDet {K : Type} [Field K]
    (M : Matrix I J (MvPolynomial P ℤ))
    (v : P ⊕ (J × I) → K) :
    eval₂Hom (Int.castRingHom K) v (universalDet M) =
      (M.map (eval₂Hom (Int.castRingHom K) (v ∘ Sum.inl)) *
        (Matrix.of (fun j i => v (.inr (j,i))))).det := by
  classical
  let E := eval₂Hom (Int.castRingHom K) v
  have hL : (liftParams M).map E =
      M.map (eval₂Hom (Int.castRingHom K) (v ∘ Sum.inl)) := by
    ext i j
    change eval₂Hom (Int.castRingHom K) v (rename Sum.inl (M i j)) =
      eval₂Hom (Int.castRingHom K) (v ∘ Sum.inl) (M i j)
    rw [eval₂Hom_rename]
  have hR : (rightParams (I:=I) (J:=J) (P:=P)).map E =
      (Matrix.of (fun j i => v (.inr (j,i)))) := by
    ext j i
    simp [rightParams,E,Matrix.map_apply]
  change E (Matrix.det (universalProduct M))=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  have hprod : (universalProduct M).map E = (liftParams M).map E *
      (rightParams (I:=I) (J:=J) (P:=P)).map E := by
    unfold universalProduct
    exact Matrix.map_mul
  rw [hprod,hL,hR]
theorem transfer_surjective {K : Type} [Field K]
    (M : Matrix I J (MvPolynomial P ℤ))
    (x : P → K)
    (h : Function.Surjective (M.map (eval₂Hom (Int.castRingHom K) x)).mulVec) :
    ∃ z : P → ℂ,
      Function.Surjective (M.map (eval₂Hom (Int.castRingHom ℂ) z)).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  let v : P ⊕ (J × I) → K := Sum.elim x (fun q => B q.1 q.2)
  have hvL : v ∘ Sum.inl=x := rfl
  have hvR : (Matrix.of (fun j i => v (.inr (j,i))))=B := rfl
  have hvalue : eval₂Hom (Int.castRingHom K) v (universalDet M)=1 := by
    rw [eval_universalDet,hvL,hvR,hB,Matrix.det_one]
  have hZ : universalDet M≠0 := by
    intro hz
    rw [hz,map_zero] at hvalue
    exact zero_ne_one hvalue
  let D : MvPolynomial (P ⊕ (J × I)) ℂ :=
    MvPolynomial.map (Int.castRingHom ℂ) (universalDet M)
  have hD : D≠0 := by
    intro hz
    apply hZ
    apply MvPolynomial.map_injective (Int.castRingHom ℂ)
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)
    rw [map_zero]
    exact hz
  have hex : ∃ w : P ⊕ (J × I) → ℂ, eval w D≠0 := by
    by_contra! hh
    apply hD
    apply MvPolynomial.funext
    intro w
    rw [hh w,map_zero]
  obtain ⟨w,hw⟩ := hex
  have hE : eval₂Hom (Int.castRingHom ℂ) w (universalDet M)≠0 := by
    change eval₂ (Int.castRingHom ℂ) w (universalDet M)≠0
    rw [eval₂_eq_eval_map]
    exact hw
  rw [eval_universalDet] at hE
  let A := M.map (eval₂Hom (Int.castRingHom ℂ) (w ∘ Sum.inl))
  let B' : Matrix J I ℂ := fun j i => w (.inr (j,i))
  have hs : Function.Surjective (A*B').mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hE))
  refine ⟨w ∘ Sum.inl,?_⟩
  intro y
  obtain ⟨u,hu⟩ := hs y
  exact ⟨B'.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩
end Transfer
section Tangent
abbrev Cells (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev Params (a b c r : ℕ) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
noncomputable def tangentZ (a b c r : ℕ) :
    Matrix (Cells a b c) (Params a b c r) (MvPolynomial (Params a b c r) ℤ) :=
  fun (i,j,k) (t,s) => match s with
    | .inl v => if v=i then X (t,.inr (.inl j))*X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then X (t,.inl i)*X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then X (t,.inl i)*X (t,.inr (.inl j)) else 0
theorem tangent_action {K : Type} [Field K] {a b c r : ℕ}
    (p q : Params a b c r → K) (i : Fin a) (j : Fin b) (k : Fin c) :
    ((tangentZ a b c r).map (eval₂Hom (Int.castRingHom K) p)).mulVec q (i,j,k) =
      ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
        p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
        p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
  change (∑ s : Params a b c r,
    eval₂Hom (Int.castRingHom K) p (tangentZ a b c r (i,j,k) s)*q s)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangentZ,apply_ite,ite_mul,Finset.sum_ite_eq']
  ring
theorem bounded_of_field_witness {K : Type} [Field K] {a b c r : ℕ}
    (x : Params a b c r → K)
    (h : Function.Surjective
      ((tangentZ a b c r).map (eval₂Hom (Int.castRingHom K) x)).mulVec) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1),
    ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
    ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1),
      ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  obtain ⟨p,hp⟩ := transfer_surjective (tangentZ a b c r) x h
  apply BoundedGrid.bounded_of_witness
  refine ⟨fun t i => p (t,.inl i),fun t j => p (t,.inr (.inl j)),
    fun t k => p (t,.inr (.inr k)),?_⟩
  intro T
  obtain ⟨q,hq⟩ := hp (fun (i,j,k) => T i j k)
  refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)),?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (tangent_action p q i j k)
end Tangent
end ResearchVerification.Friedland.SquareH2.FieldPolynomialTransfer
end
section
namespace ResearchVerification.Friedland.SquareH2.LiteralParameterGlue
open Matrix GroupedCollisionGlue MvPolynomial
open scoped BigOperators
abbrev Axis (q h : ℕ) := (Fin q × Fin 2) ⊕ Fin h
abbrev Point (q a k : ℕ) := (Fin q × Fin a) ⊕ Fin k
abbrev Row (a q h : ℕ) := Fin a × Axis q h × Axis q h
abbrev Col (a q h k : ℕ) := Point q a k × (Fin a ⊕ (Axis q h ⊕ Axis q h))
abbrev LA (h : ℕ) := Fin 2 ⊕ Fin h
abbrev CR (a h : ℕ) := Fin a × Fin h × Fin h
abbrev BR (a h : ℕ) := Fin a × ((Fin 2 × LA h) ⊕ (Fin h × Fin 2))
abbrev LR (a h : ℕ) := Fin a × LA h × LA h
abbrev XR (a : ℕ) := Fin a × Fin 2 × Fin 2
abbrev CE (a h k : ℕ) := Fin k × (Fin a ⊕ (Fin h ⊕ Fin h))
abbrev LE (a h k : ℕ) :=
  (Fin a × (Fin a ⊕ (LA h ⊕ LA h))) ⊕ (Fin k × (Fin 2 ⊕ Fin 2))
abbrev XE (a : ℕ) := Fin a × (Fin 2 ⊕ Fin 2)
def nc (a h : ℕ) := a*(h*h)
def nb (a h : ℕ) := a*(2*(2+h)+h*2)
def nl (a h k : ℕ) := a*(a+((2+h)+(2+h)))+k*(2+2)
def ns (a h k : ℕ) := k*(a+(h+h))
def nx (a : ℕ) := a*(2*2)
variable {a q h k : ℕ}
def crCode : CR a h ≃ Fin (nc a h) :=
  ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv
def laCode : LA h ≃ Fin (2+h) := finSumFinEquiv
def brCode : BR a h ≃ Fin (nb a h) :=
  ((Equiv.refl (Fin a)).prodCongr
    (((((Equiv.refl (Fin 2)).prodCongr laCode).trans finProdFinEquiv).sumCongr
      (finProdFinEquiv : Fin h × Fin 2 ≃ Fin (h*2))).trans finSumFinEquiv)).trans
    finProdFinEquiv
def xrCode : XR a ≃ Fin (nx a) :=
  ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv
def ceCode : CE a h k ≃ Fin (ns a h k) :=
  ((Equiv.refl (Fin k)).prodCongr
    (((Equiv.refl (Fin a)).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans
    finProdFinEquiv
def leCode : LE a h k ≃ Fin (nl a h k) :=
  (((((Equiv.refl (Fin a)).prodCongr
    (((Equiv.refl (Fin a)).sumCongr ((laCode.sumCongr laCode).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finProdFinEquiv).sumCongr
    (((Equiv.refl (Fin k)).prodCongr finSumFinEquiv).trans finProdFinEquiv))).trans finSumFinEquiv
def xeCode : XE a ≃ Fin (nx a) :=
  ((Equiv.refl (Fin a)).prodCongr finSumFinEquiv).trans finProdFinEquiv
def localPartition : BR a h ⊕ CR a h ≃ LR a h where
  toFun := fun p => match p with
    | .inl (i,.inl (j,l)) => (i,.inl j,l)
    | .inl (i,.inr (j,l)) => (i,.inr j,.inl l)
    | .inr (i,j,l) => (i,.inr j,.inr l)
  invFun := fun p => match p with
    | (i,.inl j,l) => .inl (i,.inl (j,l))
    | (i,.inr j,.inl l) => .inl (i,.inr (j,l))
    | (i,.inr j,.inr l) => .inr (i,j,l)
  left_inv := by rintro (⟨i,⟨j,l⟩|⟨j,l⟩⟩|⟨i,j,l⟩) <;> rfl
  right_inv := by rintro ⟨i,j,l⟩; rcases j with j|j <;> rcases l with l|l <;> rfl
def localCode : Fin (nb a h+nc a h) ≃ LR a h :=
  (finSumFinEquiv.symm.trans (brCode.symm.sumCongr crCode.symm)).trans localPartition
def axisAt (b : Fin q) : LA h → Axis q h
  | .inl j => .inl (b,j)
  | .inr j => .inr j
theorem axisAt_injective (b : Fin q) : Function.Injective (axisAt (h:=h) b) := by
  intro u v H
  rcases u with u|u <;> rcases v with v|v <;> simp_all [axisAt]
def axisBlock : Axis q h → Option (Fin q)
  | .inl p => some p.1
  | .inr _ => none
def pointOwner : Point q a k → Option (Fin q)
  | .inl p => some p.1
  | .inr _ => none
def coreAt (j : Fin (nc a h)) : Row a q h :=
  let (i,u,v) := crCode.symm j
  (i,.inr u,.inr v)
def borderAt (b : Fin q) (j : Fin (nb a h)) : Row a q h :=
  let (i,u,v) := localPartition (.inl (brCode.symm j))
  (i,axisAt b u,axisAt b v)
def localAt (b : Fin q) (j : Fin (nb a h+nc a h)) : Row a q h :=
  let (i,u,v) := localCode j
  (i,axisAt b u,axisAt b v)
def crossAt (b c : Fin q) (j : Fin (nx a)) : Row a q h :=
  let (i,u,v) := xrCode.symm j
  (i,.inl (b,u),.inl (c,v))
theorem coreAt_inj : Function.Injective (coreAt (a:=a) (q:=q) (h:=h)) := by
  intro i j H
  apply crCode.symm.injective
  rcases hi : crCode.symm i with ⟨x,u,v⟩
  rcases hj : crCode.symm j with ⟨y,w,z⟩
  simp_all [coreAt,Prod.mk.injEq]
theorem localAt_inj (b : Fin q) : Function.Injective (localAt (a:=a) (h:=h) b) := by
  intro i j H
  apply localCode.injective
  rcases hi : localCode i with ⟨x,u,v⟩
  rcases hj : localCode j with ⟨y,w,z⟩
  simpa [localAt,hi,hj,Prod.mk.injEq,(axisAt_injective b).eq_iff] using H
theorem crossAt_inj (b c : Fin q) : Function.Injective (crossAt (a:=a) (h:=h) b c) := by
  intro i j H
  apply xrCode.symm.injective
  rcases hi : xrCode.symm i with ⟨x,u,v⟩
  rcases hj : xrCode.symm j with ⟨y,w,z⟩
  simpa [crossAt,hi,hj,Prod.mk.injEq] using H
theorem localAt_border (b : Fin q) (j : Fin (nb a h)) :
    localAt b (finSumFinEquiv (.inl j))=borderAt b j := by
  simp [localAt,localCode,borderAt]
theorem localAt_core (b : Fin q) (j : Fin (nc a h)) :
    localAt b (finSumFinEquiv (.inr j))=coreAt j := by
  simp [localAt,localCode,localPartition,coreAt,axisAt]
open HeadCoreSupport (inside covered crossRegion)
theorem axis_preimage (b : Fin q) (j : Axis q h)
    (H : inside axisBlock (some b) j) : ∃ u,axisAt b u=j := by
  rcases j with ⟨v,w⟩|v
  · have hv : v=b := by simpa [inside,axisBlock] using H
    subst v
    exact ⟨.inl w,rfl⟩
  · exact ⟨.inr v,rfl⟩
theorem core_range (j : Row a q h) (H : inside axisBlock none j.2.1 ∧
    inside axisBlock none j.2.2) : j ∈ Set.range coreAt := by
  rcases j with ⟨i,j,l⟩
  rcases j with j|j <;> rcases l with l|l
  · simp [inside,axisBlock] at H
  · simp [inside,axisBlock] at H
  · simp [inside,axisBlock] at H
  · exact ⟨crCode (i,j,l),by simp [coreAt]⟩
theorem local_range (b : Fin q) (j : Row a q h)
    (H : inside axisBlock (some b) j.2.1 ∧ inside axisBlock (some b) j.2.2) :
    j ∈ Set.range (localAt b) := by
  obtain ⟨u,hu⟩ := axis_preimage b j.2.1 H.1
  obtain ⟨v,hv⟩ := axis_preimage b j.2.2 H.2
  exact ⟨localCode.symm (j.1,u,v),by simp [localAt,hu,hv]⟩
theorem cross_range (b c : Fin q) (j : Row a q h)
    (H : crossRegion axisBlock b c j.2.1 j.2.2) : j ∈ Set.range (crossAt b c) := by
  rcases j with ⟨i,j,l⟩
  rcases j with ⟨j,u⟩|j <;> rcases l with ⟨l,v⟩|l
  · have hh : j=b ∧ l=c := by simpa [crossRegion,axisBlock] using H
    obtain ⟨rfl,rfl⟩ := hh
    exact ⟨xrCode (i,u,v),by simp [crossAt]⟩
  · simp [crossRegion,axisBlock] at H
  · simp [crossRegion,axisBlock] at H
  · simp [crossRegion,axisBlock] at H
theorem local_inside (b : Fin q) (i : Fin (nb a h+nc a h)) :
    inside axisBlock (some b) (localAt b i).2.1 ∧
      inside axisBlock (some b) (localAt b i).2.2 := by
  rcases H : localCode i with ⟨x,j,l⟩
  rcases j with j|j <;> rcases l with l|l <;> simp [localAt,H,axisAt,inside,axisBlock]
theorem core_inside (i : Fin (nc a h)) : inside axisBlock none (coreAt (q:=q) i).2.1 ∧
    inside axisBlock none (coreAt (q:=q) i).2.2 := by
  rcases H : crCode.symm i with ⟨x,j,l⟩
  simp [coreAt,H,inside,axisBlock]
structure Data (R : Type) (a q h k : ℕ) where
  x : Point q a k → Fin a → R
  y : Point q a k → LA h → R
  z : Point q a k → LA h → R
section Ring
variable {R : Type} [CommRing R]
def X (D : Data R a q h k) : Point q a k → Fin a → R := D.x
def Y (D : Data R a q h k) : Point q a k → Axis q h → R
  | .inl (b,t),.inl (c,j) => if b=c then D.y (.inl (b,t)) (.inl j) else 0
  | .inl (b,t),.inr j => D.y (.inl (b,t)) (.inr j)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => D.y (.inr t) (.inr j)
def Z (D : Data R a q h k) : Point q a k → Axis q h → R
  | .inl (b,t),.inl (c,j) => if b=c then D.z (.inl (b,t)) (.inl j) else 0
  | .inl (b,t),.inr j => D.z (.inl (b,t)) (.inr j)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => D.z (.inr t) (.inr j)
def entry (D : Data R a q h k) (j : Row a q h) (c : Col a q h k) : R :=
  match c with
  | (t,.inl i) => if i=j.1 then Y D t j.2.1*Z D t j.2.2 else 0
  | (t,.inr (.inl u)) => if u=j.2.1 then X D t j.1*Z D t j.2.2 else 0
  | (t,.inr (.inr v)) => if v=j.2.2 then X D t j.1*Y D t j.2.1 else 0
def coreEq (u : CE a h k) : Col a q h k :=
  (Sum.inr u.1,match u.2 with
    | .inl i => .inl i
    | .inr (.inl j) => .inr (.inl (.inr j))
    | .inr (.inr j) => .inr (.inr (.inr j)))
def localEq (b : Fin q) : LE a h k → Col a q h k
  | .inl (t,.inl i) => (.inl (b,t),.inl i)
  | .inl (t,.inr (.inl j)) => (.inl (b,t),.inr (.inl (axisAt b j)))
  | .inl (t,.inr (.inr j)) => (.inl (b,t),.inr (.inr (axisAt b j)))
  | .inr (t,.inl j) => (.inr t,.inr (.inl (.inl (b,j))))
  | .inr (t,.inr j) => (.inr t,.inr (.inr (.inl (b,j))))
def crossEq (b c : Fin q) : XE a → Col a q h k
  | (t,.inl j) => (.inl (b,t),.inr (.inr (.inl (c,j))))
  | (t,.inr j) => (.inl (c,t),.inr (.inl (.inl (b,j))))
def coreMatrix (D : Data R a q h k) : Matrix (Fin (ns a h k)) (Fin (nc a h)) R :=
  fun u j => entry (q:=q) D (coreAt j) (coreEq (ceCode.symm u))
def localMatrix (D : Data R a q h k) (b : Fin q) :
    Matrix (Fin (nl a h k)) (Fin (nb a h+nc a h)) R :=
  fun u j => entry D (localAt b j) (localEq b (leCode.symm u))
def crossMatrix (D : Data R a q h k) (b c : Fin q) : Matrix (Fin (nx a)) (Fin (nx a)) R :=
  fun u j => entry (h:=h) (k:=k) D (crossAt b c j) (crossEq b c (xeCode.symm u))
def jointMatrix (D : Data R a q h k) :=
  HeadCoreJointLift.joint (coreMatrix D) (localMatrix D)
def mapData {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) : Data S a q h k :=
  ⟨fun t i => f (D.x t i),fun t i => f (D.y t i),fun t i => f (D.z t i)⟩
theorem mapY {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (t : Point q a k) (j : Axis q h) :
    Y (mapData f D) t j=f (Y D t j) := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · by_cases H : b=c <;> simp [Y,mapData,H]
  · rfl
  · simp [Y]
  · rfl
theorem mapZ {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (t : Point q a k) (j : Axis q h) :
    Z (mapData f D) t j=f (Z D t j) := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · by_cases H : b=c <;> simp [Z,mapData,H]
  · rfl
  · simp [Z]
  · rfl
theorem mapEntry {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (j : Row a q h) (u : Col a q h k) :
    entry (mapData f D) j u=f (entry D j u) := by
  rcases u with ⟨t,i|i|i⟩
  · by_cases H : i=j.1
    · simp only [entry,if_pos H,map_mul,mapY,mapZ]
    · simp [entry,H]
  · by_cases H : i=j.2.1
    · rw [show entry (mapData f D) j (t,.inr (.inl i)) =
          X (mapData f D) t j.1 * Z (mapData f D) t j.2.2 by simp only [entry,if_pos H],
        mapZ]
      simp only [entry,if_pos H,map_mul,X,mapData]
    · simp [entry,H]
  · by_cases H : i=j.2.2
    · rw [show entry (mapData f D) j (t,.inr (.inr i)) =
          X (mapData f D) t j.1 * Y (mapData f D) t j.2.1 by simp only [entry,if_pos H],
        mapY]
      simp only [entry,if_pos H,map_mul,X,mapData]
    · simp [entry,H]
theorem mapCore {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) : (coreMatrix D).map f=coreMatrix (mapData f D) := by
  ext i j
  exact (mapEntry f D _ _).symm
theorem mapLocal {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (b : Fin q) :
    (localMatrix D b).map f=localMatrix (mapData f D) b := by
  ext i j
  exact (mapEntry f D _ _).symm
theorem mapCross {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (b c : Fin q) :
    (crossMatrix D b c).map f=crossMatrix (mapData f D) b c := by
  ext i j
  exact (mapEntry f D _ _).symm
theorem mapJoint {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) : (jointMatrix D).map f=jointMatrix (mapData f D) := by
  unfold jointMatrix
  rw [HeadCoreJointLift.joint_map,mapCore]
  congr 1
  funext b
  exact mapLocal f D b
end Ring
section Field
variable {K : Type} [Field K]
theorem supportedY (D : Data K a q h k) : HeadCoreSupport.Supported axisBlock pointOwner (Y (a:=a) (q:=q) (h:=h) (k:=k) D) := by
  intro t j H
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j <;>
    simp_all [HeadCoreSupport.inside,axisBlock,pointOwner,Y,Y,eq_comm]
theorem supportedZ (D : Data K a q h k) : HeadCoreSupport.Supported axisBlock pointOwner (Z (a:=a) (q:=q) (h:=h) (k:=k) D) := by
  intro t j H
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j <;>
    simp_all [HeadCoreSupport.inside,axisBlock,pointOwner,Z,Z,eq_comm]
theorem col_zero (D : Data K a q h k) (f : Row a q h → K) (t : Point q a k)
    (arm : Fin a ⊕ (Axis q h ⊕ Axis q h))
    (H : (∀ u,eval3 f u (Y D t) (Z D t)=0) ∧
      (∀ v,eval3 f (X (h:=h) D t) v (Z D t)=0) ∧
      (∀ w,eval3 f (X (h:=h) D t) (Y D t) w=0)) :
    ∑ j : Row a q h,(entry D j (t,arm):K)*f j=0 := by
  classical
  rcases arm with i|u|v
  · have hh := H.1 (fun j => if i=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*(if i=j.1 then 1 else 0)*Y D t j.2.1*Z D t j.2.2 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : i=j.1 <;> simp [entry,he,Y,Z]
        all_goals ring
      _ = 0 := hh
  · have hh := H.2.1 (fun j => if u=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*X (h:=h) D t j.1*(if u=j.2.1 then 1 else 0)*Z D t j.2.2 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : u=j.2.1 <;> simp [entry,he,X,Z]
        all_goals ring
      _ = 0 := hh
  · have hh := H.2.2 (fun j => if v=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*X (h:=h) D t j.1*Y D t j.2.1*(if v=j.2.2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : v=j.2.2 <;> simp [entry,he,X,Y]
        all_goals ring
      _ = 0 := hh
theorem restrict_column {U : Type} [Fintype U] (D : Data K a q h k) (e : U → Row a q h)
    (he : Function.Injective e) (c : Col a q h k) (f : Row a q h → K)
    (H : ∑ j,(entry D j c:K)*f j=0)
    (hs : ∀ j,j ∉ Set.range e → f j=0) : ∑ i,(entry D (e i) c:K)*f (e i)=0 := by
  classical
  let M : Matrix (Col a q h k) (Row a q h) K := fun c j => entry D j c
  exact HeadCoreFiniteKernel.restricted_row_zero M e he c f H
    (fun j hj => by rw [hs j hj,mul_zero])
open HeadCoreSupport (LocalTest CrossTest)
theorem local_from_tests (D : Data K a q h k) (f : Row a q h → K)
    (H : ∀ b : Option (Fin q),LocalTest axisBlock pointOwner
      (X (h:=h) (k:=k) D) (Y D) (Z D) b
      (HeadCoreSupport.cut (fun j l => inside axisBlock b j ∧ inside axisBlock b l) f)) :
    (coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D).mulVec
      (fun j => f (coreAt j))=0 ∧
    ∀ b : Fin q,(localMatrix (a:=a) (h:=h) (k:=k) D b).mulVec
      (HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)))=0 := by
  classical
  constructor
  · funext u
    let g := HeadCoreSupport.cut (fun j l => inside axisBlock none j ∧ inside axisBlock none l) f
    let c := coreEq (q:=q) (ceCode.symm u)
    have ht : pointOwner c.1=none := rfl
    have H0 := col_zero D g c.1 c.2 (H none c.1 (Or.inl ht))
    have Hr := restrict_column D coreAt coreAt_inj c g H0 (by
      intro j hj
      have hn : ¬(inside axisBlock none j.2.1 ∧ inside axisBlock none j.2.2) :=
        fun e => hj (core_range j e)
      simp [g,HeadCoreSupport.cut,hn])
    have he (j : Fin (nc a h)) : g (coreAt j)=f (coreAt j) := by
      simp [g,HeadCoreSupport.cut,core_inside j]
    change (∑ j : Fin (nc a h), (entry D (coreAt j) c : K)*f (coreAt j))=0
    simpa only [he] using Hr
  · intro b
    funext u
    let g := HeadCoreSupport.cut (fun j l => inside axisBlock (some b) j ∧ inside axisBlock (some b) l) f
    let c := localEq b (leCode.symm u)
    have ht : pointOwner c.1=some b ∨ pointOwner c.1=none := by
      rcases hu : leCode.symm u with ⟨t,i|j|l⟩|⟨t,j|l⟩ <;>
        simp [c,hu,localEq,pointOwner]
    have H0 := col_zero D g c.1 c.2 (H (some b) c.1 ht)
    have Hr := restrict_column D (localAt b) (localAt_inj b) c g H0 (by
      intro j hj
      have hn : ¬(inside axisBlock (some b) j.2.1 ∧ inside axisBlock (some b) j.2.2) :=
        fun e => hj (local_range b j e)
      simp [g,HeadCoreSupport.cut,hn])
    have he (j : Fin (nb a h+nc a h)) : g (localAt b j)=
        HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)) j := by
      have Hinside := local_inside b j
      have hg : g (localAt b j)=f (localAt b j) := by simp [g,HeadCoreSupport.cut,Hinside]
      rw [hg]
      obtain ⟨u,rfl⟩ := (finSumFinEquiv : Fin (nb a h) ⊕ Fin (nc a h) ≃ Fin (nb a h+nc a h)).surjective j
      rcases u with u|u
      · rw [localAt_border]
        simp [HeadCoreJointLift.localVec]
      · rw [localAt_core]
        simp [HeadCoreJointLift.localVec]
    change (∑ j : Fin (nb a h+nc a h), (entry D (localAt b j) c : K)*
      HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)) j)=0
    simpa only [he] using Hr
theorem cross_from_test (D : Data K a q h k) (b c : Fin q) (f : Row a q h → K)
    (H : CrossTest pointOwner (X (h:=h) (k:=k) D) (Y D) (Z D) b c f)
    (hs : ∀ j,¬ crossRegion axisBlock b c j.2.1 j.2.2 → f j=0) :
    (crossMatrix (a:=a) (h:=h) (k:=k) D b c).mulVec
      (fun j => f (crossAt b c j))=0 := by
  classical
  funext u
  let d : Col a q h k := crossEq b c (xeCode.symm u)
  have h0 : ∑ j : Row a q h,(entry D j d:K)*f j=0 := by
    rcases hu : xeCode.symm u with ⟨t,j|j⟩
    · have hh := H.2 (.inl (b,t)) rfl (fun l => if (.inl (c,j):Axis q h)=l then 1 else 0)
      unfold eval3 at hh
      calc
        _ = ∑ p : Row a q h,f p*X (h:=h) D (.inl (b,t)) p.1*Y D (.inl (b,t)) p.2.1*
            (if (.inl (c,j):Axis q h)=p.2.2 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases e : (.inl (c,j):Axis q h)=p.2.2 <;>
            simp [d,hu,crossEq,entry,e,X,Y]
          all_goals ring
        _ = 0 := hh
    · have hh := H.1 (.inl (c,t)) rfl (fun l => if (.inl (b,j):Axis q h)=l then 1 else 0)
      unfold eval3 at hh
      calc
        _ = ∑ p : Row a q h,f p*X (h:=h) D (.inl (c,t)) p.1*
            (if (.inl (b,j):Axis q h)=p.2.1 then 1 else 0)*Z D (.inl (c,t)) p.2.2 := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases e : (.inl (b,j):Axis q h)=p.2.1 <;>
            simp [d,hu,crossEq,entry,e,X,Z]
          all_goals ring
        _ = 0 := hh
  have Hr := restrict_column D (crossAt b c) (crossAt_inj b c) d f h0
    (fun j hj => hs j (fun e => hj (cross_range b c j e)))
  change (∑ j : Fin (nx a), (entry D (crossAt b c j) d : K)*f (crossAt b c j))=0
  exact Hr
theorem joint_zero (D : Data K a q h k)
    (H : Function.Injective (jointMatrix D).mulVec)
    (v : Fin (nc a h) → K) (z : Fin q → Fin (nb a h) → K)
    (hc : (coreMatrix D).mulVec v=0)
    (hl : ∀ b,(localMatrix D b).mulVec (HeadCoreJointLift.localVec v (z b))=0) :
    v=0 ∧ ∀ b,z b=0 := by
  let f : Fin (nc a h) ⊕ (Fin q × Fin (nb a h)) → K :=
    Sum.elim v (fun p => z p.1 p.2)
  have hf : (jointMatrix D).mulVec f=0 := by
    funext i
    rcases i with i|⟨b,u⟩
    · change (HeadCoreJointLift.joint (coreMatrix D) (localMatrix D)).mulVec f (.inl i)=0
      rw [HeadCoreJointLift.core_apply]
      exact congrFun hc i
    · change (HeadCoreJointLift.joint (coreMatrix D) (localMatrix D)).mulVec f (.inr (b,u))=0
      rw [HeadCoreJointLift.local_apply]
      exact congrFun (hl b) u
  have hz : f=0 := H (hf.trans (Matrix.mulVec_zero _).symm)
  exact ⟨by funext j; exact congrFun hz (.inl j),
    fun b => by funext j; exact congrFun hz (.inr (b,j))⟩
end Field
section Complex
theorem spans (D : Data ℂ a q h k)
    (Hloc : Function.Injective (jointMatrix D).mulVec)
    (Hcross : ∀ b c : Fin q,b≠c → Function.Injective (crossMatrix D b c).mulVec) :
    GenericSquareGrowth.Spans (Fin a) (Axis q h) (Point q a k) := by
  classical
  apply HeadCoreSupport.spans axisBlock pointOwner (X D) (Y D) (Z D)
    (supportedY D) (supportedZ D)
  · intro f H j hj
    obtain ⟨hc,hl⟩ := local_from_tests D f H
    obtain ⟨hv,hz⟩ := joint_zero D Hloc (fun j => f (coreAt j))
      (fun b j => f (borderAt b j)) hc hl
    rcases j with ⟨i,u,v⟩
    rcases u with ⟨b,u⟩|u <;> rcases v with ⟨c,v⟩|v
    · have he : b=c := by simpa [HeadCoreSupport.covered,axisBlock] using hj
      subst c
      have hh := congrFun (hz b) (brCode (i,.inl (u,.inl v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz b) (brCode (i,.inl (u,.inr v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz c) (brCode (i,.inr (u,v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun hv (crCode (i,u,v))
      simpa [coreAt] using hh
  · intro b c hbc f hsupport H
    have hz := cross_from_test D b c f H hsupport
    have h0 : (fun j => f (crossAt b c j))=0 :=
      Hcross b c hbc (hz.trans (Matrix.mulVec_zero _).symm)
    funext j
    by_cases hj : crossRegion axisBlock b c j.2.1 j.2.2
    · obtain ⟨i,rfl⟩ := cross_range b c j hj
      exact congrFun h0 i
    · exact hsupport j hj
abbrev Param (a q h k : ℕ) := Point q a k × (Fin a ⊕ (LA h ⊕ LA h))
def ofParams {R : Type} (v : Param a q h k → R) : Data R a q h k :=
  ⟨fun t i => v (t,.inl i),fun t j => v (t,.inr (.inl j)),
    fun t j => v (t,.inr (.inr j))⟩
def toParams {R : Type} (D : Data R a q h k) : Param a q h k → R
  | (t,.inl i) => D.x t i
  | (t,.inr (.inl j)) => D.y t j
  | (t,.inr (.inr j)) => D.z t j
theorem of_to {R : Type} (D : Data R a q h k) : ofParams (toParams D)=D := by
  cases D
  rfl
noncomputable def symbolic : Data (MvPolynomial (Param a q h k) ℂ) a q h k :=
  ofParams MvPolynomial.X
theorem eval_symbolic (v : Param a q h k → ℂ) :
    mapData (eval v) symbolic=ofParams v := by
  unfold symbolic ofParams mapData
  simp
def crossData (b c : Fin q) (σ : Fin a ≃ Fin a) (s : Fin a → ℂ) :
    Data ℂ a q h k where
  x := fun t i => match t with
    | .inl (g,t) =>
      if g=b then (if i=t then 1 else 0)
      else if g=c then (if i=t then 1 else 0)+(if i=σ t then 1 else 0) else 0
    | .inr _ => 0
  y := fun t j => match t,j with
    | .inl (g,t),.inl j => if g=b then if j=0 then 1 else s t else 0
    | _,_ => 0
  z := fun t j => match t,j with
    | .inl (g,t),.inl j => if g=c then if j=0 then 1 else s t else 0
    | _,_ => 0
theorem cross_row (D : Data ℂ a q h k) (b c : Fin q) (v : Fin (nx a) → ℂ)
    (u : XE a) (hv : (crossMatrix D b c).mulVec v=0) :
    (∑ j : XR a,entry D (j.1,.inl (b,j.2.1),.inl (c,j.2.2)) (crossEq b c u)*
      v (xrCode j))=0 := by
  have H := congrFun hv (xeCode u)
  change (∑ j : Fin (nx a),entry D (crossAt b c j)
    (crossEq b c (xeCode.symm (xeCode u)))*v j)=0 at H
  rw [Equiv.symm_apply_apply] at H
  rw [← xrCode.sum_comp (fun j => entry D (crossAt b c j) (crossEq b c u)*v j)] at H
  simpa [crossAt] using H
theorem cross_witness (b c : Fin q) (hbc : b≠c)
    (σ : Fin a ≃ Fin a) (s : Fin a → ℂ) (hs : ∀ i,s i≠s (σ i)) :
    ∃ D : Data ℂ a q h k,Function.Injective (crossMatrix D b c).mulVec := by
  classical
  let D : Data ℂ a q h k := crossData b c σ s
  refine ⟨D,?_⟩
  have hz (v : Fin (nx a) → ℂ) (hv : (crossMatrix D b c).mulVec v=0) : v=0 := by
    let F : Fin a → Fin 2 → Fin 2 → ℂ := fun i j l => v (xrCode (i,j,l))
    have hY (i : Fin a) (j : Fin 2) : F i 0 j+s i*F i 1 j=0 := by
      have H := cross_row D b c v (i,.inl j) hv
      simp [D,crossData,entry,crossEq,X,Y,Fintype.sum_prod_type,
        Fin.sum_univ_two,ite_mul,mul_ite] at H
      rw [Finset.sum_add_distrib] at H
      simpa [F,Finset.sum_ite_eq,Finset.sum_ite_eq'] using H
    have hZ (i : Fin a) (j : Fin 2) : F i j 0+s i*F i j 1+
        (F (σ i) j 0+s i*F (σ i) j 1)=0 := by
      have H := cross_row D b c v (i,.inr j) hv
      have H' : (∑ x : Fin a, ((if x=i then (1:ℂ) else 0)+
          (if x=σ i then 1 else 0))*(F x j 0+s i*F x j 1))=0 := by
        simp [D,crossData,entry,crossEq,X,Z,Ne.symm hbc,
          Fintype.sum_prod_type,Fin.sum_univ_two,ite_mul,mul_ite] at H
        convert H using 1
        apply Finset.sum_congr rfl
        intro x _
        dsimp [F]
        ring
      simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true] at H'
      exact H'
    have hF := UniversalTwoHeadCross.cross_kernel_zero σ s hs F hY hZ
    funext j
    obtain ⟨⟨i,u,w⟩,rfl⟩ := xrCode.surjective j
    exact congrFun (congrFun (congrFun hF i) u) w
  intro v w he
  apply sub_eq_zero.mp
  apply hz
  rw [Matrix.mulVec_sub,he,sub_self]
theorem common (D : Data ℂ a q h k)
    (hl : Function.Injective (jointMatrix D).mulVec)
    (hc : ∀ b c : Fin q,b≠c → ∃ E : Data ℂ a q h k,
      Function.Injective (crossMatrix E b c).mulVec) :
    ∃ E : Data ℂ a q h k,Function.Injective (jointMatrix E).mulVec ∧
      ∀ b c : Fin q,b≠c → Function.Injective (crossMatrix E b c).mulVec := by
  classical
  let P := Param a q h k
  let J := jointMatrix (symbolic (a:=a) (q:=q) (h:=h) (k:=k))
  have hJ : Function.Injective (J.map (eval (toParams D))).mulVec := by
    dsimp [J]
    rw [mapJoint,eval_symbolic,of_to]
    exact hl
  obtain ⟨A,hA,hAgood⟩ := FieldPolynomialTransfer.injectivity_polynomial J _ hJ
  let I := {p : Fin q × Fin q // p.1≠p.2}
  let M (p : I) := crossMatrix (symbolic (a:=a) (q:=q) (h:=h) (k:=k)) p.val.1 p.val.2
  have hw (p : I) : ∃ v : P → ℂ,Function.Injective ((M p).map (eval v)).mulVec := by
    obtain ⟨E,hE⟩ := hc p.val.1 p.val.2 p.property
    refine ⟨toParams E,?_⟩
    dsimp [M]
    rw [mapCross,eval_symbolic,of_to]
    exact hE
  choose v hv using hw
  choose Q hQ hgood using fun p => FieldPolynomialTransfer.injectivity_polynomial (M p) (v p) (hv p)
  have hp : (∏ p : I,Q p)≠0 := Finset.prod_ne_zero_iff.mpr (fun p _ => hQ p)
  have hprod : A*(∏ p : I,Q p)≠0 := mul_ne_zero hA hp
  have hex : ∃ w : P → ℂ,eval w (A*(∏ p : I,Q p))≠0 := by
    by_contra! H
    apply hprod
    apply MvPolynomial.funext
    intro w
    rw [H w,map_zero]
  obtain ⟨w,hw⟩ := hex
  rw [map_mul,map_prod] at hw
  obtain ⟨hAw,hQw⟩ := mul_ne_zero_iff.mp hw
  refine ⟨ofParams w,?_,?_⟩
  · have H := hAgood w hAw
    dsimp [J] at H
    rw [mapJoint,eval_symbolic] at H
    exact H
  · intro b c hbc
    let p : I := ⟨(b,c),hbc⟩
    have H := hgood p w (Finset.prod_ne_zero_iff.mp hQw p (Finset.mem_univ p))
    dsimp [M,p] at H
    rw [mapCross,eval_symbolic] at H
    exact H
theorem bounded_of_local (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data ℂ a q h k) (hl : Function.Injective (jointMatrix D).mulVec) :
    SquareWidthAnchors.BoundedSquare a m := by
  obtain ⟨n,rfl⟩ : ∃ n,a=n+2 := ⟨a-2,by omega⟩
  have hc (b c : Fin q) (hbc : b≠c) :
      ∃ E : Data ℂ (n+2) q h k,Function.Injective (crossMatrix E b c).mulVec := by
    apply cross_witness b c hbc (UniversalTwoHeadCross.cycle n) (fun i => (i.val:ℂ))
    intro i he
    apply UniversalTwoHeadCross.cycle_ne n i
    apply Fin.ext
    exact Nat.cast_injective he
  obtain ⟨E,hE,hcross⟩ := common D hl hc
  let eb : Axis q h ≃ Fin m := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point q (n+2) k ≃ Fin (SquareWidthAnchors.expected (n+2) m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  exact GenericSquareGrowth.bounded_of_spans _ m
    (GenericSquareGrowth.reindex (Equiv.refl _) eb.symm er.symm (spans E hE hcross))
theorem bounded_of_modular (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data ℤ a q h k)
    (hl : ∀ v, (jointMatrix (mapData (Int.castRingHom (ZMod 1009)) D)).mulVec v=0 → v=0) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply bounded_of_local a m q h k ha hm hr (mapData (Int.castRingHom ℂ) D)
  intro v w he
  have H : (jointMatrix (mapData (Int.castRingHom ℂ) D)).mulVec (v-w)=0 := by
    rw [Matrix.mulVec_sub,he,sub_self]
  rw [← mapJoint] at H
  apply sub_eq_zero.mp
  apply HeadCoreJointLift.complex_kernel (jointMatrix D) _ _ H
  intro x hx
  change ((jointMatrix D).map (Int.castRingHom (ZMod 1009))).mulVec x=0 at hx
  rw [mapJoint] at hx
  exact hl x hx
end Complex
end ResearchVerification.Friedland.SquareH2.LiteralParameterGlue
end
section
namespace ResearchVerification.Friedland.SquareH2.LiteralAdaptedEquations
open Matrix LiteralParameterGlue
open scoped BigOperators
variable {K : Type} [Field K] {a q h k : ℕ}
abbrev Form (K : Type) (a h : ℕ) := Fin a → LA h → LA h → K
def formOf (v : Fin (nb a h+nc a h) → K) : Form K a h :=
  fun i j l => v (localCode.symm (i,j,l))
def pairEval {J L : Type} [Fintype J] [Fintype L]
    (F : J → L → K) (y : J → K) (z : L → K) : K :=
  ∑ j : J,y j*(∑ l : L,F j l*z l)
def pureY (D : Data K a q h k) (b : Fin q) (p : Fin a) : LA h → K :=
  D.y (.inl (b,p))
def pureZ (D : Data K a q h k) (b : Fin q) (p : Fin a) : LA h → K :=
  D.z (.inl (b,p))
def markY (D : Data K a q h k) (t : Fin k) : LA h → K
  | .inl _ => 0
  | .inr j => D.y (.inr t) (.inr j)
def markZ (D : Data K a q h k) (t : Fin k) : LA h → K
  | .inl _ => 0
  | .inr j => D.z (.inr t) (.inr j)
theorem y_pure (D : Data K a q h k) (b : Fin q) (p : Fin a) (j : LA h) :
    Y D (.inl (b,p)) (axisAt b j)=pureY D b p j := by
  cases j <;> simp [Y,axisAt,pureY]
theorem z_pure (D : Data K a q h k) (b : Fin q) (p : Fin a) (j : LA h) :
    Z D (.inl (b,p)) (axisAt b j)=pureZ D b p j := by
  cases j <;> simp [Z,axisAt,pureZ]
theorem y_mark (D : Data K a q h k) (b : Fin q) (t : Fin k) (j : LA h) :
    Y D (.inr t) (axisAt b j)=markY D t j := by
  cases j <;> rfl
theorem z_mark (D : Data K a q h k) (b : Fin q) (t : Fin k) (j : LA h) :
    Z D (.inr t) (axisAt b j)=markZ D t j := by
  cases j <;> rfl
theorem row_zero (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (l : LE a h k) :
    (∑ i : Fin a,∑ j : LA h,∑ u : LA h,
      entry D (i,axisAt b j,axisAt b u) (localEq b l)*formOf v i j u)=0 := by
  have H := congrFun hv (leCode l)
  change (∑ i : Fin (nb a h+nc a h),
    entry D (localAt b i) (localEq b (leCode.symm (leCode l)))*v i)=0 at H
  rw [Equiv.symm_apply_apply] at H
  rw [← localCode.symm.sum_comp (fun i =>
    entry D (localAt b i) (localEq b l)*v i)] at H
  simpa only [localAt,Equiv.apply_symm_apply,formOf,Fintype.sum_prod_type] using H
def firstMatrix (D : Data K a q h k) (b : Fin q) : Matrix (Fin a) (Fin a) K :=
  fun p i => D.x (.inl (b,p)) i
def transformed (D : Data K a q h k) (b : Fin q) (G : Form K a h) :
    Form K a h :=
  fun p j l => ∑ i : Fin a,firstMatrix D b p i*G i j l
theorem radial_original (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p i : Fin a) :
    pairEval (formOf v i) (pureY D b p) (pureZ D b p)=0 := by
  have H := row_zero D b v hv (.inl (p,.inl i))
  simp only [localEq,entry,y_pure,z_pure,ite_mul,zero_mul,
    Finset.sum_ite_irrel] at H
  have H' : (∑ j : LA h,∑ l : LA h,
      pureY D b p j*pureZ D b p l*formOf v i j l)=0 := by
    simpa [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ] using H
  unfold pairEval
  simp only [Finset.mul_sum]
  calc
    _ = ∑ j : LA h,∑ l : LA h,
        pureY D b p j*pureZ D b p l*formOf v i j l := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = 0 := H'
theorem y_arm (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p : Fin a) (j : LA h) :
    (∑ l : LA h,transformed D b (formOf v) p j l*pureZ D b p l)=0 := by
  have H := row_zero D b v hv (.inl (p,.inr (.inl j)))
  simp only [localEq,entry,z_pure,LiteralParameterGlue.X,
    (axisAt_injective b).eq_iff,ite_mul,zero_mul,Finset.sum_ite_irrel] at H
  have H' : (∑ i : Fin a,∑ l : LA h,
      D.x (.inl (b,p)) i*pureZ D b p l*formOf v i j l)=0 := by
    simpa [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ] using H
  unfold transformed firstMatrix
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin a,∑ l : LA h,
        D.x (.inl (b,p)) i*pureZ D b p l*formOf v i j l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = 0 := H'
theorem z_arm (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p : Fin a) (l : LA h) :
    (∑ j : LA h,transformed D b (formOf v) p j l*pureY D b p j)=0 := by
  have H := row_zero D b v hv (.inl (p,.inr (.inr l)))
  simp only [localEq,entry,y_pure,LiteralParameterGlue.X,
    (axisAt_injective b).eq_iff,ite_mul,zero_mul] at H
  have H' : (∑ i : Fin a,∑ j : LA h,
      D.x (.inl (b,p)) i*pureY D b p j*formOf v i j l)=0 := by
    simpa [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ] using H
  unfold transformed firstMatrix
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin a,∑ j : LA h,
        D.x (.inl (b,p)) i*pureY D b p j*formOf v i j l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := H'
theorem radial_transformed (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p t : Fin a) :
    pairEval (transformed D b (formOf v) p) (pureY D b t) (pureZ D b t)=0 := by
  calc
    _ = ∑ i : Fin a,firstMatrix D b p i*
        pairEval (formOf v i) (pureY D b t) (pureZ D b t) := by
      simp only [pairEval,transformed,Finset.sum_mul,Finset.mul_sum]
      calc
        _ = ∑ j : LA h,∑ i : Fin a,∑ l : LA h,
            pureY D b t j*(firstMatrix D b p i*formOf v i j l*pureZ D b t l) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
        _ = ∑ i : Fin a,∑ j : LA h,∑ l : LA h,
            pureY D b t j*(firstMatrix D b p i*formOf v i j l*pureZ D b t l) := by
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro l _
          ring
    _ = 0 := by simp [radial_original D b v hv]
def CoordinateMarks (D : Data K a q h k) (e : Fin k → Fin a) : Prop :=
  ∀ t i,D.x (.inr t) i=if i=e t then 1 else 0
theorem mixed_y_original (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (t : Fin k) (j : Fin 2) :
    (∑ l : LA h,formOf v (e t) (.inl j) l*markZ D t l)=0 := by
  have H := row_zero D b v hv (.inr (t,.inl j))
  change (∑ i : Fin a,∑ u : LA h,∑ l : LA h,
    (if axisAt b (.inl j)=axisAt b u then
      D.x (.inr t) i*Z D (.inr t) (axisAt b l) else 0)*formOf v i u l)=0 at H
  have hc (i : Fin a) : D.x (.inr t) i=if i=e t then 1 else 0 := he t i
  simp only [(axisAt_injective b).eq_iff,z_mark,ite_mul,zero_mul] at H
  simp_rw [hc] at H
  have H' : (∑ l : LA h,markZ D t l*formOf v (e t) (.inl j) l)=0 := by
    simpa [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_mul] using H
  simpa only [mul_comm] using H'
theorem mixed_z_original (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (t : Fin k) (l : Fin 2) :
    (∑ j : LA h,formOf v (e t) j (.inl l)*markY D t j)=0 := by
  have H := row_zero D b v hv (.inr (t,.inr l))
  change (∑ i : Fin a,∑ j : LA h,∑ u : LA h,
    (if axisAt b (.inl l)=axisAt b u then
      D.x (.inr t) i*Y D (.inr t) (axisAt b j) else 0)*formOf v i j u)=0 at H
  have hc (i : Fin a) : D.x (.inr t) i=if i=e t then 1 else 0 := he t i
  simp only [(axisAt_injective b).eq_iff,y_mark,ite_mul,zero_mul] at H
  simp_rw [hc] at H
  have H' : (∑ j : LA h,markY D t j*formOf v (e t) j (.inl l))=0 := by
    simpa [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_mul] using H
  simpa only [mul_comm] using H'
theorem restore (D : Data K a q h k) (b : Fin q) (G : Form K a h)
    (U : Matrix (Fin a) (Fin a) K) (hU : U*firstMatrix D b=1)
    (i : Fin a) (j l : LA h) :
    G i j l=∑ p : Fin a,U i p*transformed D b G p j l := by
  let g : Fin a → K := fun t => G t j l
  have H : U.mulVec ((firstMatrix D b).mulVec g)=g := by
    rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  exact (congrFun H i).symm
omit [Field K] in
theorem form_core (v : Fin (nc a h) → K) (z : Fin (nb a h) → K)
    (i : Fin a) (j l : Fin h) :
    formOf (HeadCoreJointLift.localVec v z) i (.inr j) (.inr l)=
      v (crCode (i,j,l)) := by
  have H : localCode (finSumFinEquiv (.inr (crCode (i,j,l))))=
      (i,.inr j,.inr l) := by
    simp [localCode,localPartition]
  unfold formOf
  rw [← H,Equiv.symm_apply_apply]
  simp [HeadCoreJointLift.localVec]
end ResearchVerification.Friedland.SquareH2.LiteralAdaptedEquations
end
section
namespace ResearchVerification.Friedland.SquareH2.ProjectedHead
open Matrix LiteralParameterGlue LiteralAdaptedEquations
open scoped BigOperators
variable {K : Type} [Field K] {a q h k : ℕ}
abbrev AxisP (h : ℕ) := Unit ⊕ Fin h
def keep (i : Fin 2) : AxisP h → LA h
  | .inl _ => .inl (1-i)
  | .inr j => .inr j
def cut (i : Fin 2) (y u : LA h → K) : LA h → K :=
  u - (u (.inl i) / y (.inl i)) • y
def project (i : Fin 2) (y u : LA h → K) : AxisP h → K :=
  (cut i y u) ∘ keep i
theorem cut_zero (i : Fin 2) (y u : LA h → K) (hy : y (.inl i) ≠ 0) :
    cut i y u (.inl i) = 0 := by
  simp [cut, div_mul_cancel₀ _ hy]
theorem omit_pivot (i : Fin 2) (w : LA h → K) (hw : w (.inl i)=0) :
    (∑ j, w j) = ∑ j : AxisP h, w (keep i j) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique, keep]
  fin_cases i <;> simp_all
def restrictForm (i j : Fin 2) (M : LA h → LA h → K) :
    AxisP h → AxisP h → K := fun r s => M (keep i r) (keep j s)
theorem eval_project (i j : Fin 2) (M : LA h → LA h → K)
    (y z u v : LA h → K) (hy : y (.inl i) ≠ 0) (hz : z (.inl j) ≠ 0)
    (hr : ∀ r, (∑ l, M r l * z l)=0) (hc : ∀ l, (∑ r, M r l * y r)=0) :
    pairEval (restrictForm i j M) (project i y u) (project j z v) =
      pairEval M u v := by
  let A : Matrix (LA h) (LA h) K := M
  have hA : A.mulVec z=0 := funext hr
  have hB : y ᵥ* A=0 := by
    funext l
    change (∑ r, y r * M r l)=0
    simpa only [mul_comm] using hc l
  have drop_eval : pairEval M (cut i y u) (cut j z v) = pairEval M u v := by
    change cut i y u ⬝ᵥ (A *ᵥ cut j z v) = u ⬝ᵥ (A *ᵥ v)
    unfold cut
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hA, smul_zero, sub_zero,
        sub_dotProduct, smul_dotProduct, Matrix.dotProduct_mulVec y, hB, zero_dotProduct,
        smul_zero, sub_zero]
  rw [← drop_eval]
  unfold pairEval
  rw [omit_pivot i (fun r => cut i y u r * ∑ l, M r l * cut j z v l)
    (by rw [cut_zero i y u hy, zero_mul])]
  apply Finset.sum_congr rfl
  intro r _
  rw [omit_pivot j (fun l => M (keep i r) l * cut j z v l)
    (by rw [cut_zero j z v hz, mul_zero])]
  rfl
theorem eval_unit (M : LA h → LA h → K) (r s : LA h) :
    pairEval M (Pi.single r 1) (Pi.single s 1)=M r s := by
  let A : Matrix (LA h) (LA h) K := M
  change (Pi.single r 1) ⬝ᵥ (A *ᵥ Pi.single s 1)=A r s
  rw [single_one_dotProduct]
  exact dotProduct_single_one (A r) s
theorem projected_injective (i j : Fin 2) (M : LA h → LA h → K)
    (y z : LA h → K) (hy : y (.inl i) ≠ 0) (hz : z (.inl j) ≠ 0)
    (hr : ∀ r, (∑ l, M r l * z l)=0) (hc : ∀ l, (∑ r, M r l * y r)=0)
    (hm : restrictForm i j M=0) : M=0 := by
  funext r s
  rw [← eval_unit M, ← eval_project i j M y z _ _ hy hz hr hc, hm]
  simp [pairEval]
def adapted (D : Data K a q h k) (b : Fin q) (i j : Fin a → Fin 2)
    (v : Fin (nb a h+nc a h) → K) (p : Fin a) :=
  restrictForm (i p) (j p) (transformed D b (formOf v) p)
structure Chart (D : Data K a q h k) (b : Fin q) where
  i : Fin a → Fin 2
  j : Fin a → Fin 2
  U : Matrix (Fin a) (Fin a) K
  left : U * firstMatrix D b=1
  yp : ∀ p, pureY D b p (.inl (i p)) ≠ 0
  zp : ∀ p, pureZ D b p (.inl (j p)) ≠ 0
variable {D : Data K a q h k} {b : Fin q}
def test (C : Chart D b) (p : Fin a) (u w : LA h → K)
    (M : AxisP h → AxisP h → K) : K :=
  pairEval M (project (C.i p) (pureY D b p) u) (project (C.j p) (pureZ D b p) w)
theorem test_actual (C : Chart D b) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix D b).mulVec v=0) (p : Fin a) (u w : LA h → K) :
    test C p u w (adapted D b C.i C.j v p) =
      pairEval (transformed D b (formOf v) p) u w :=
  eval_project _ _ _ _ _ _ _ (C.yp p) (C.zp p) (y_arm D b v hv p) (z_arm D b v hv p)
theorem actual_zero (C : Chart D b) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix D b).mulVec v=0) (hm : adapted D b C.i C.j v=0) : v=0 := by
  have H (p : Fin a) : transformed D b (formOf v) p = 0 :=
    projected_injective _ _ _ _ _ (C.yp p) (C.zp p)
      (y_arm D b v hv p) (z_arm D b v hv p) (congrFun hm p)
  funext r
  obtain ⟨⟨t,s,l⟩,rfl⟩ := (localCode (a:=a) (h:=h)).symm.surjective r
  change formOf v t s l = 0
  rw [restore D b (formOf v) C.U C.left t s l]
  simp [H]
abbrev ShortForm (K : Type) (a h : ℕ) :=
  Fin a → AxisP h → AxisP h → K
def mixed (C : Chart D b) (M : ShortForm K a h) (r : Fin a)
    (u w : LA h → K) : K :=
  ∑ p, C.U r p * test C p u w (M p)
theorem mixed_actual (C : Chart D b) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix D b).mulVec v=0) (r : Fin a) (u w : LA h → K) :
    mixed C (adapted D b C.i C.j v) r u w=pairEval (formOf v r) u w := by
  unfold mixed
  simp_rw [test_actual C v hv]
  unfold pairEval
  have e (s l : LA h) := restore D b (formOf v) C.U C.left r s l
  simp_rw [e]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro p _
  ring
structure Rows (C : Chart D b) (e : Fin k → Fin a)
    (v : Fin (nc a h) → K) (M : ShortForm K a h) : Prop where
  radial : ∀ p t, t ≠ p → test C p (pureY D b t) (pureZ D b t) (M p)=0
  y : ∀ t (l : Fin 2), mixed C M (e t) (Pi.single (.inl l) 1) (markZ D t)=0
  z : ∀ t (l : Fin 2), mixed C M (e t) (markY D t) (Pi.single (.inl l) 1)=0
  core : ∀ p (r s : Fin h), M p (.inr r) (.inr s) =
    ∑ i, firstMatrix D b p i * v (crCode (i,r,s))
theorem rows_actual (C : Chart D b) (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (v : Fin (nc a h) → K) (z : Fin (nb a h) → K)
    (hv : (localMatrix D b).mulVec (HeadCoreJointLift.localVec v z)=0) :
    Rows C e v (adapted D b C.i C.j (HeadCoreJointLift.localVec v z)) := by
  let w := HeadCoreJointLift.localVec v z
  constructor
  · intro p t _
    rw [test_actual C _ hv]
    exact radial_transformed D b w hv p t
  · intro t l
    rw [mixed_actual C _ hv]
    change Pi.single (Sum.inl l : LA h) (1 : K) ⬝ᵥ
      (fun j => ∑ s,formOf w (e t) j s * markZ D t s)=0
    rw [single_one_dotProduct]
    exact mixed_y_original D b w hv e he t l
  · intro t l
    rw [mixed_actual C _ hv]
    unfold pairEval
    have H (r : LA h) :
        (∑ s, formOf w (e t) r s * (Pi.single (.inl l) (1 : K) : LA h → K) s)
          = formOf w (e t) r (.inl l) :=
      dotProduct_single_one (formOf w (e t) r) (.inl l)
    change (∑ r,markY D t r * (∑ s, formOf w (e t) r s *
      (Pi.single (.inl l) (1 : K) : LA h → K) s))=0
    simp_rw [H]
    simpa only [mul_comm] using mixed_z_original D b w hv e he t l
  · intro p r s
    change (∑ i, firstMatrix D b p i * formOf (HeadCoreJointLift.localVec v z)
      i (.inr r) (.inr s)) = _
    simp_rw [form_core]
theorem joint_of_rows (D : Data K a q h k) (C : ∀ b, Chart D b)
    (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (hred : ∀ (v : Fin (nc a h) → K) (M : Fin q → ShortForm K a h),
      (coreMatrix D).mulVec v=0 → (∀ b, Rows (C b) e v (M b)) →
      v=0 ∧ ∀ b, M b=0) :
    ∀ x, (jointMatrix D).mulVec x=0 → x=0 := by
  apply HeadCoreJointLift.kernel
  intro v z hc hz
  let M := fun b => adapted D b (C b).i (C b).j (HeadCoreJointLift.localVec v (z b))
  obtain ⟨hv,hm⟩ := hred v M hc (fun b => rows_actual (C b) e he v (z b) (hz b))
  refine ⟨hv, ?_⟩
  intro b
  have H := actual_zero (C b) _ (hz b) (hm b)
  funext j
  have Hj := congrFun H (finSumFinEquiv (.inl j))
  simpa [HeadCoreJointLift.localVec] using Hj
local instance primeInstance : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
theorem bounded_of_rows (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (A : Data ℤ a q h k)
    (C : ∀ b, Chart (mapData (Int.castRingHom (ZMod 1009)) A) b)
    (e : Fin k → Fin a) (he : CoordinateMarks (mapData (Int.castRingHom (ZMod 1009)) A) e)
    (hred : ∀ (v : Fin (nc a h) → ZMod 1009) (M : Fin q → ShortForm (ZMod 1009) a h),
      (coreMatrix (mapData (Int.castRingHom (ZMod 1009)) A)).mulVec v=0 →
      (∀ b, Rows (C b) e v (M b)) → v=0 ∧ ∀ b, M b=0) :
    SquareWidthAnchors.BoundedSquare a m :=
  bounded_of_modular a m q h k ha hm hr A (joint_of_rows _ C e he hred)
end ResearchVerification.Friedland.SquareH2.ProjectedHead
end
section
namespace ResearchVerification.Friedland.SquareH2.ProjectedBorder
open Matrix LiteralParameterGlue LiteralAdaptedEquations ProjectedHead
open scoped BigOperators
variable {K : Type} [Field K] {a q h k : ℕ} {D : Data K a q h k} {b : Fin q}
abbrev Edge (h : ℕ) := Unit ⊕ (Fin h ⊕ Fin h)
abbrev Border (K : Type) (a h : ℕ) := Edge h × Fin a → K
abbrev MixedRow (k : ℕ) := Fin k × (Fin 2 ⊕ Fin 2)
abbrev Core (K : Type) (a h : ℕ) := Fin (nc a h) → K
abbrev freeCount (a h : ℕ) := 2*h+2-a
def getBorder (M : ShortForm K a h) : Border K a h
  | (.inl _,p) => M p (.inl ()) (.inl ())
  | (.inr (.inl j),p) => M p (.inl ()) (.inr j)
  | (.inr (.inr i),p) => M p (.inr i) (.inl ())
def fill (_C : Chart D b) (v : Core K a h) (z : Border K a h) : ShortForm K a h
  | p,.inl _,.inl _ => z (.inl (),p)
  | p,.inl _,.inr j => z (.inr (.inl j),p)
  | p,.inr i,.inl _ => z (.inr (.inr i),p)
  | p,.inr i,.inr j => ∑ l, firstMatrix D b p l * v (crCode (l,i,j))
def coeff (x y : AxisP h → K) : Edge h → K
  | .inl _ => x (.inl ()) * y (.inl ())
  | .inr (.inl j) => x (.inl ()) * y (.inr j)
  | .inr (.inr i) => x (.inr i) * y (.inl ())
def weightRow (C : Chart D b) (p : Fin a) (u w : LA h → K) : Edge h → K :=
  coeff (project (C.i p) (pureY D b p) u) (project (C.j p) (pureZ D b p) w)
theorem expand (C : Chart D b) (v : Core K a h) (z : Border K a h)
    (p : Fin a) (u w : LA h → K) :
    test C p u w (fill C v z p) =
      (∑ j, weightRow C p u w j * z (j,p)) + test C p u w (fill C v 0 p) := by
  simp only [test, pairEval, Fintype.sum_sum_type, Fintype.sum_unique, weightRow,
    coeff, fill, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    mul_zero, zero_add, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  simp only [mul_left_comm, mul_comm]
  ring
def radial (C : Chart D b) (p : Fin a) : Matrix (Fin a) (Edge h) K :=
  fun t => weightRow C p (pureY D b t) (pureZ D b t)
def radialCore (C : Chart D b) (v : Core K a h) (tp : Fin a × Fin a) : K :=
  test C tp.2 (pureY D b tp.1) (pureZ D b tp.1) (fill C v 0 tp.2)
def mixedArgs (D : Data K a q h k) : MixedRow k → (LA h → K) × (LA h → K)
  | (t,.inl l) => (Pi.single (.inl l) 1,markZ D t)
  | (t,.inr l) => (markY D t,Pi.single (.inl l) 1)
def mixMat (C : Chart D b) (e : Fin k → Fin a) :
    Matrix (MixedRow k) (Edge h × Fin a) K :=
  fun t j => C.U (e t.1) j.2 * weightRow C j.2 (mixedArgs D t).1 (mixedArgs D t).2 j.1
def mixCore (C : Chart D b) (e : Fin k → Fin a) (v : Core K a h) (t : MixedRow k) : K :=
  mixed C (fill C v 0) (e t.1) (mixedArgs D t).1 (mixedArgs D t).2
theorem fill_eq {C : Chart D b} {e : Fin k → Fin a} {M : ShortForm K a h}
    {v : Core K a h} (H : Rows C e v M) : fill C v (getBorder M) = M := by
  funext p i j
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · rfl
  · rfl
  · exact (H.core p i j).symm
theorem equal_radial (C : Chart D b) (p : Fin a) (M : AxisP h → AxisP h → K) :
    test C p (pureY D b p) (pureZ D b p) M = 0 := by
  have hz : project (C.i p) (pureY D b p) (pureY D b p) = 0 := by
    funext i
    simp [project,cut,C.yp p]
  simp [test,hz,pairEval]
theorem linear_radial {C : Chart D b} {e : Fin k → Fin a} {M : ShortForm K a h}
    {v : Core K a h} (H : Rows C e v M) :
    blockDiagonal (radial C) *ᵥ getBorder M = - radialCore C v := by
  funext ⟨t,p⟩
  have hr : test C p (pureY D b t) (pureZ D b t) (M p)=0 := by
    by_cases he : t=p
    · subst t
      exact equal_radial C p _
    · exact H.radial p t he
  have hx := expand C v (getBorder M) p (pureY D b t) (pureZ D b t)
  rw [fill_eq H,hr] at hx
  change (∑ j, blockDiagonal (radial C) (t,p) j * getBorder M j) = _
  rw [Fintype.sum_prod_type]
  simp only [blockDiagonal_apply',ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  exact eq_neg_of_add_eq_zero_left hx.symm
theorem linear_mixed {C : Chart D b} {e : Fin k → Fin a} {M : ShortForm K a h}
    {v : Core K a h} (H : Rows C e v M) :
    mixMat C e *ᵥ getBorder M = - mixCore C e v := by
  funext t
  have hr : mixed C M (e t.1) (mixedArgs D t).1 (mixedArgs D t).2=0 := by
    rcases t with ⟨i,l|l⟩
    · exact H.y i l
    · exact H.z i l
  apply eq_neg_of_add_eq_zero_left
  rw [← hr]
  change (∑ j, mixMat C e t j * getBorder M j)+_=_
  rw [Fintype.sum_prod_type_right]
  unfold mixCore mixed
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hx := expand C v (getBorder M) p (mixedArgs D t).1 (mixedArgs D t).2
  rw [fill_eq H] at hx
  rw [hx,mul_add,Finset.mul_sum]
  simp only [mixMat,mul_assoc]
structure Pivots (C : Chart D b) (e : Fin k → Fin a) where
  P : Fin a → Matrix (Edge h) (Fin a) K
  N : Fin a → Matrix (Edge h) (Fin (freeCount a h)) K
  F : Fin a → Matrix (Fin (freeCount a h)) (Edge h) K
  first : ∀ p, P p * radial C p + N p * F p = 1
  T : Matrix (Fin (freeCount a h) × Fin a) (MixedRow k) K
  second : T * (mixMat C e * blockDiagonal N) = 1
section Algebra
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq X] [DecidableEq Z]
theorem two_stage (A : Matrix Y X K) (B : Matrix W X K)
    (P : Matrix X Y K) (N : Matrix X Z K) (F : Matrix Z X K) (T : Matrix Z W K)
    (hP : P*A+N*F=1) (hT : T*(B*N)=1)
    (x : X → K) (u : Y → K) (w : W → K)
    (ha : A *ᵥ x = -u) (hb : B *ᵥ x = -w) :
    x = N *ᵥ (T *ᵥ (B *ᵥ (P *ᵥ u) - w)) - P *ᵥ u := by
  have hx := congrArg (fun M : Matrix X X K => M *ᵥ x) hP
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,ha,mulVec_neg,one_mulVec] at hx
  have hz : N *ᵥ (F *ᵥ x) = x + P *ᵥ u := by
    rw [← sub_eq_iff_eq_add]
    rw [sub_eq_add_neg,add_comm]
    exact hx
  have hw : (B*N) *ᵥ (F *ᵥ x) = B *ᵥ (P *ᵥ u) - w := by
    rw [← mulVec_mulVec,hz,mulVec_add,hb]
    abel
  rw [← hw,mulVec_mulVec _ T,hT,one_mulVec,hz,add_sub_cancel_right]
end Algebra
variable {C : Chart D b} {e : Fin k → Fin a}
def recover (S : Pivots C e) (v : Core K a h) : Border K a h :=
  let y := blockDiagonal S.P *ᵥ radialCore C v
  blockDiagonal S.N *ᵥ (S.T *ᵥ (mixMat C e *ᵥ y - mixCore C e v)) - y
theorem forced (S : Pivots C e) {M : ShortForm K a h} {v : Core K a h}
    (H : Rows C e v M) : M = fill C v (recover S v) := by
  have hP : blockDiagonal S.P * blockDiagonal (radial C) +
      blockDiagonal S.N * blockDiagonal S.F = 1 := by
    rw [← blockDiagonal_mul,← blockDiagonal_mul,← blockDiagonal_add]
    have heq : (fun p => S.P p * radial C p) + (fun p => S.N p * S.F p) = 1 :=
      funext S.first
    rw [heq, blockDiagonal_one]
  have hz : getBorder M = recover S v :=
    two_stage _ _ _ _ _ _ hP S.second _ _ _ (linear_radial H) (linear_mixed H)
  rw [← hz,fill_eq H]
theorem recover_zero (S : Pivots C e) : recover S 0 = 0 := by
  have he : fill C 0 0 = 0 := by
    funext p i j
    rcases i with _|i <;> rcases j with _|j <;> simp [fill]
  have hr : radialCore C 0 = 0 := by
    funext i
    simp [radialCore,he,test,pairEval]
  have hm : mixCore C e 0 = 0 := by
    funext i
    simp [mixCore,he,mixed,test,pairEval]
  simp [recover,hr,hm]
theorem rows_zero (S : Pivots C e) {M : ShortForm K a h}
    (H : Rows C e 0 M) : M=0 := by
  rw [forced S H,recover_zero]
  funext p i j
  rcases i with _|i <;> rcases j with _|j <;> simp [fill]
local instance primeInst : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
theorem bounded_of_core (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (A : Data ℤ a q h k)
    (C : ∀ b, Chart (mapData (Int.castRingHom (ZMod 1009)) A) b)
    (e : Fin k → Fin a) (he : CoordinateMarks (mapData (Int.castRingHom (ZMod 1009)) A) e)
    (S : ∀ b, Pivots (C b) e)
    (hcore : ∀ v, (coreMatrix (mapData (Int.castRingHom (ZMod 1009)) A)).mulVec v=0 →
      (∀ b, Rows (C b) e v (fill (C b) v (recover (S b) v))) → v=0) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply bounded_of_rows a m q h k ha hm hr A C e he
  intro v M hv hM
  have h0 : v = 0 := by
    apply hcore v hv
    intro b
    rw [← forced (S b) (hM b)]
    exact hM b
  subst v
  exact ⟨rfl,fun b => rows_zero (S b) (hM b)⟩
end ResearchVerification.Friedland.SquareH2.ProjectedBorder
end
section
namespace ResearchVerification.Friedland.BorderNormalForm
open scoped BigOperators
variable {K B : Type*} [Field K] [Fintype B]
abbrev Axis (B : Type*) := Fin 2 ⊕ B
def point (t : K) (Y : B → K) : Axis B → K
  | .inl i => if i=0 then 1 else t
  | .inr j => Y j
def leftArm (F : Axis B → Axis B → K) (z : Axis B → K) (j : Axis B) : K :=
  ∑ k, F j k * z k
def rightArm (F : Axis B → Axis B → K) (y : Axis B → K) (k : Axis B) : K :=
  ∑ j, F j k * y j
def eval (F : Axis B → Axis B → K) (y z : Axis B → K) : K :=
  ∑ j, ∑ k, F j k * y j * z k
def head (t : K) : Axis B → K
  | .inl i => if i=0 then -t else 1
  | .inr _ => 0
def tail (Y p : B → K) : Axis B → K
  | .inl i => if i=0 then -(∑ j, p j * Y j) else 0
  | .inr j => p j
theorem head_at_point (t : K) (Y : B → K) :
    ∑ j, head (B:=B) t j * point t Y j = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, head, point]
theorem tail_at_point (t : K) (Y p : B → K) :
    ∑ j, tail Y p j * point t Y j = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, tail, point]
theorem normal_form (F : Axis B → Axis B → K) (t s : K) (Y Z : B → K)
    (hOld : ∀ j k : B, F (.inr j) (.inr k) = 0)
    (hL : ∀ j, leftArm F (point s Z) j = 0)
    (hR : ∀ k, rightArm F (point t Y) k = 0) :
    ∃ p q : B → K, ∃ c : K, ∀ j k,
      F j k = head t j * tail Z p k + tail Y q j * head s k +
        c * head t j * head s k := by
  let p : B → K := fun k => F (.inl 1) (.inr k)
  let q : B → K := fun j => F (.inr j) (.inl 1)
  let c : K := F (.inl 1) (.inl 1)
  have hp (k : B) : F (.inl 0) (.inr k) = -t * p k := by
    have h := hR (.inr k)
    simp [rightArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, hOld, p] at h ⊢
    linear_combination h
  have hq (j : B) : F (.inr j) (.inl 0) = -s * q j := by
    have h := hL (.inr j)
    simp [leftArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, hOld, q] at h ⊢
    linear_combination h
  have h10 : F (.inl 1) (.inl 0) = -(∑ k, p k*Z k) - c*s := by
    have h := hL (.inl 1)
    simp [leftArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, p, c] at h ⊢
    linear_combination h
  have h01 : F (.inl 0) (.inl 1) = -(∑ j, q j*Y j) - c*t := by
    have h := hR (.inl 1)
    simp [rightArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, q, c] at h ⊢
    linear_combination h
  have hsum : ∑ k, F (.inl 0) (.inr k) * Z k = -t * (∑ k, p k * Z k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp]
    ring
  have h00 : F (.inl 0) (.inl 0) =
      t*(∑ k, p k*Z k)+s*(∑ j, q j*Y j)+c*t*s := by
    have h := hL (.inl 0)
    simp [leftArm, Fintype.sum_sum_type, Fin.sum_univ_two, point] at h
    rw [hsum, h01] at h
    linear_combination h
  refine ⟨p,q,c,?_⟩
  intro j k
  rcases j with j | j <;> rcases k with k | k
  · fin_cases j <;> fin_cases k <;>
      simp [head, tail, h00, h01, h10, c] <;> ring
  · fin_cases j <;> simp [head, tail, hp, p]
  · fin_cases k <;> simp [head, tail, hq, q, mul_comm]
  · simp [head, tail, hOld]
theorem evaluate_normal (F : Axis B → Axis B → K) (t s : K)
    (Y Z p q : B → K) (c : K)
    (h : ∀ j k, F j k = head t j * tail Z p k +
      tail Y q j * head s k + c * head t j * head s k)
    (t' s' : K) (Y' Z' : B → K) :
    eval F (point t' Y') (point s' Z') =
      (t'-t)*(∑ k, p k*(Z' k-Z k)) +
      (s'-s)*(∑ j, q j*(Y' j-Y j)) + c*(t'-t)*(s'-s) := by
  have hh (u v : K) (A : B → K) :
      (∑ j, head (B:=B) u j * point v A j) = v-u := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, head, point]
    ring
  have ht (u : K) (A p A' : B → K) :
      (∑ j, tail A p j * point u A' j) = ∑ j, p j*(A' j-A j) := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, tail, point, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have prodSum (f g : Axis B → K) :
      (∑ j, ∑ k, f j * g k * point t' Y' j * point s' Z' k) =
      (∑ j, f j*point t' Y' j)*(∑ k, g k*point s' Z' k) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have H :
      eval F (point t' Y') (point s' Z') =
      (∑ j, ∑ k, head t j * tail Z p k * point t' Y' j * point s' Z' k) +
      (∑ j, ∑ k, tail Y q j * head s k * point t' Y' j * point s' Z' k) +
      c*(∑ j, ∑ k, head t j * head s k * point t' Y' j * point s' Z' k) := by
    unfold eval
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [h]
    ring
  simp only [H, prodSum, hh, ht]
  ring
end ResearchVerification.Friedland.BorderNormalForm
end
section
namespace ResearchVerification.Friedland.ReservedBorder
open MvPolynomial
open scoped BigOperators
open CommonBorderGlue
variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
abbrev Coeff (B : Type) := Option (B ⊕ B)
abbrev Param (I B : Type) := I × (B ⊕ B)
abbrev Other (i : I) := {j : I // j ≠ i}
noncomputable def localMatrix (t s : I → ℂ) (i : I) :
    Matrix (Other i) (Coeff B) (MvPolynomial (Param I B) ℂ) :=
  fun j c => match c with
    | none => 1
    | some (.inl b) =>
        C ((s j-s i)⁻¹) * (X (j.val,Sum.inl b)-X (i,Sum.inl b))
    | some (.inr b) =>
        C ((t j-t i)⁻¹) * (X (j.val,Sum.inr b)-X (i,Sum.inr b))
theorem ideal_transpose_surjective (i : I) (e : Other i ≃ Coeff B) :
    Function.Surjective
      (fun w : Other i → ℂ =>
        fun c : Coeff B => ∑ j, (if c=none ∨ e j=c then (1:ℂ) else 0)*w j) := by
  intro T
  let v : Coeff B → ℂ := fun c =>
    match c with
    | none => T none - ∑ b : B ⊕ B, T (some b)
    | some b => T (some b)
  refine ⟨fun j => v (e j), ?_⟩
  funext c
  have h := e.sum_comp (fun d : Coeff B => (if c=none ∨ d=c then (1:ℂ) else 0)*v d)
  change (∑ j : Other i, (if c=none ∨ e j=c then (1:ℂ) else 0)*v (e j)) = T c
  rw [h]
  cases c with
  | none =>
    simp [Fintype.sum_option, v]
  | some b =>
    simp [v, ite_mul, Finset.sum_ite_eq']
theorem local_specialization (t s : I → ℂ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (i : I) (e : Other i ≃ Coeff B) :
    ∃ x : Param I B → ℂ,
      Function.Surjective (((localMatrix t s i).transpose).map (eval x)).mulVec := by
  let x : Param I B → ℂ := fun z =>
    if h : z.1 ≠ i then
      if e ⟨z.1,h⟩ = some z.2 then
        z.2.elim (fun _ => s z.1-s i) (fun _ => t z.1-t i)
      else 0
    else 0
  have hxi (b : B ⊕ B) : x (i,b)=0 := by simp [x]
  have he (j : Other i) (c : Coeff B) :
      eval x (localMatrix t s i j c) =
        if c=none ∨ e j=c then 1 else 0 := by
    cases c with
    | none => simp [localMatrix]
    | some c =>
      cases c with
      | inl b =>
        have hn : s j-s i ≠ 0 := sub_ne_zero.mpr (fun h => j.property (hs h))
        by_cases h : e j=some (Sum.inl b)
        · simp [localMatrix, x, j.property, h, hn]
        · simp [localMatrix, x, j.property, h]
      | inr b =>
        have hn : t j-t i ≠ 0 := sub_ne_zero.mpr (fun h => j.property (ht h))
        by_cases h : e j=some (Sum.inr b)
        · simp [localMatrix, x, j.property, h, hn]
        · simp [localMatrix, x, j.property, h]
  refine ⟨x,?_⟩
  have H := ideal_transpose_surjective i e
  intro T
  obtain ⟨v,hv⟩ := H T
  refine ⟨v,?_⟩
  funext c
  have h := congrFun hv c
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, he] using h
theorem simultaneous (t s : I → ℂ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (e : ∀ i : I, Other i ≃ Coeff B) :
    ∃ x : Param I B → ℂ, ∀ i : I,
      Function.Surjective (((localMatrix t s i).transpose).map (eval x)).mulVec := by
  classical
  choose z hz using fun i => local_specialization t s ht hs i (e i)
  choose Q hQ hgood using fun i =>
    surjectivity_polynomial ((localMatrix t s i).transpose) (z i) (hz i)
  have hprod : (∏ i, Q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hQ i
  have hex : ∃ x : Param I B → ℂ, eval x (∏ i, Q i) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro x
    rw [hn x, map_zero]
  obtain ⟨x,hx⟩ := hex
  have hvals : (∏ i, eval x (Q i)) ≠ 0 := by simpa only [map_prod] using hx
  exact ⟨x,fun i => hgood i x (Finset.prod_ne_zero_iff.mp hvals i (Finset.mem_univ i))⟩
theorem kernel_zero (t s : I → ℂ) (x : Param I B → ℂ) (i : I)
    (h : Function.Surjective (((localMatrix t s i).transpose).map (eval x)).mulVec)
    (f : Coeff B → ℂ)
    (hf : ((localMatrix t s i).map (eval x)).mulVec f = 0) : f=0 := by
  let M := (localMatrix t s i).map (eval x)
  have h' : Function.Surjective M.transpose.mulVec := h
  obtain ⟨A,hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h'
  have hL : A.transpose * M = 1 := by
    have H := congrArg Matrix.transpose hA
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using H
  calc
    f = (1 : Matrix (Coeff B) (Coeff B) ℂ).mulVec f := by simp
    _ = (A.transpose*M).mulVec f := by rw [hL]
    _ = A.transpose.mulVec (M.mulVec f) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [show M.mulVec f=0 from hf]; simp
theorem all_reserved_kernels_zero (t s : I → ℂ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (e : ∀ i : I, Other i ≃ Coeff B) :
    ∃ x : Param I B → ℂ, ∀ i : I, ∀ f : Coeff B → ℂ,
      ((localMatrix t s i).map (eval x)).mulVec f=0 → f=0 := by
  obtain ⟨x,hx⟩ := simultaneous t s ht hs e
  exact ⟨x,fun i f hf => kernel_zero t s x i (hx i) f hf⟩
end ResearchVerification.Friedland.ReservedBorder
end
section
namespace ResearchVerification.Friedland.EvenBorderConormal
open scoped BigOperators
open BorderNormalForm
variable {K : Type*} [Field K]
theorem paired_zero (t s x y : K) (h : t≠s)
    (h0 : x+y=0) (h1 : t*x+s*y=0) : x=0 ∧ y=0 := by
  have hmul : (t-s)*x=0 := by linear_combination h1-s*h0
  have hx : x=0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h)
  exact ⟨hx,by simpa [hx] using h0⟩
variable {G C D : Type} [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C] [Fintype D]
abbrev Slice (G : Type) := G × Fin 2
abbrev Old (C D : Type) := C ⊕ D
theorem even_conormal
    (e : ∀ i : Slice G, ReservedBorder.Other i ≃ ReservedBorder.Coeff C) :
    ∃ t : Slice G → ℂ, ∃ Y Z : Slice G → Old C D → ℂ,
      ∀ F : Slice G → Axis (Old C D) → Axis (Old C D) → ℂ,
      (∀ i j k, F i (.inr j) (.inr k)=0) →
      (∀ i j, leftArm (F i) (point (t i) (Z i)) j=0) →
      (∀ i k, rightArm (F i) (point (t i) (Y i)) k=0) →
      (∀ i j, eval (F i) (point (t j) (Y j)) (point (t j) (Z j))=0) →
      (∀ g d h, F (g,0) (.inl h) (.inr (.inr d))+
        F (g,1) (.inl h) (.inr (.inr d))=0) →
      (∀ g d h, F (g,0) (.inr (.inr d)) (.inl h)+
        F (g,1) (.inr (.inr d)) (.inl h)=0) →
      F=0 := by
  classical
  let t : Slice G → ℂ := fun i => ((Fintype.equivFin (Slice G) i).val : ℂ)
  have ht : Function.Injective t := by
    intro i j hij
    apply (Fintype.equivFin (Slice G)).injective
    apply Fin.ext
    change ((Fintype.equivFin (Slice G) i).val : ℂ) =
      ((Fintype.equivFin (Slice G) j).val : ℂ) at hij
    exact_mod_cast hij
  obtain ⟨z,hz⟩ := ReservedBorder.all_reserved_kernels_zero t t ht ht e
  let Y : Slice G → Old C D → ℂ := fun i k =>
    k.elim (fun b => z (i,.inr b)) (fun _ => 0)
  let Z : Slice G → Old C D → ℂ := fun i k =>
    k.elim (fun b => z (i,.inl b)) (fun _ => 0)
  refine ⟨t,Y,Z,?_⟩
  intro F hOld hL hR hRad hP hQ
  choose p q c hform using fun i =>
    normal_form (F i) (t i) (t i) (Y i) (Z i) (hOld i) (hL i) (hR i)
  have hpFree (i : Slice G) (d : D) : p i (.inr d)=0 := by
    obtain ⟨g,b⟩ := i
    have h0 := hP g d 1
    have h1 := hP g d 0
    rw [hform,hform] at h0 h1
    simp [head,tail] at h0 h1
    have H : t (g,0) * p (g,0) (.inr d)+t (g,1)*p (g,1) (.inr d)=0 := by
      linear_combination -h1
    have hne : t (g,0)≠t (g,1) := by
      intro he
      have he' := ht he
      have hn : (0:Fin 2)=(1:Fin 2) := congrArg Prod.snd he'
      exact (by decide : (0:Fin 2)≠1) hn
    obtain ⟨hA,hB⟩ := paired_zero _ _ _ _ hne h0 H
    fin_cases b
    · exact hA
    · exact hB
  have hqFree (i : Slice G) (d : D) : q i (.inr d)=0 := by
    obtain ⟨g,b⟩ := i
    have h0 := hQ g d 1
    have h1 := hQ g d 0
    rw [hform,hform] at h0 h1
    simp [head,tail] at h0 h1
    have H : t (g,0) * q (g,0) (.inr d)+t (g,1)*q (g,1) (.inr d)=0 := by
      linear_combination -h1
    have hne : t (g,0)≠t (g,1) := by
      intro he
      have he' := ht he
      have hn : (0:Fin 2)=(1:Fin 2) := congrArg Prod.snd he'
      exact (by decide : (0:Fin 2)≠1) hn
    obtain ⟨hA,hB⟩ := paired_zero _ _ _ _ hne h0 H
    fin_cases b
    · exact hA
    · exact hB
  have hreserved (i : Slice G) :
      ∀ f : ReservedBorder.Coeff C → ℂ,
        f none=c i →
        (∀ b, f (some (.inl b))=p i (.inl b)) →
        (∀ b, f (some (.inr b))=q i (.inl b)) → f=0 := by
    intro f hf hp hq
    apply hz i f
    funext j
    let δ : ℂ := t j-t i
    have hd : δ≠0 := sub_ne_zero.mpr (fun hh => j.property (ht hh))
    let P : ℂ := ∑ b : C, p i (.inl b)*(z (j.val,.inl b)-z (i,.inl b))
    let Q : ℂ := ∑ b : C, q i (.inl b)*(z (j.val,.inr b)-z (i,.inr b))
    have hval := hRad i j.val
    rw [evaluate_normal (F i) (t i) (t i) (Y i) (Z i)
      (p i) (q i) (c i) (hform i)] at hval
    have hPsum : (∑ b : Old C D, p i b*(Z j b-Z i b))=P := by
      simp [Z,P,Fintype.sum_sum_type]
    have hQsum : (∑ b : Old C D, q i b*(Y j b-Y i b))=Q := by
      simp [Y,Q,Fintype.sum_sum_type]
    rw [hPsum,hQsum] at hval
    change δ*P+δ*Q+c i*δ*δ=0 at hval
    have hmul : δ*(P+Q+c i*δ)=0 := by linear_combination hval
    have hlin := (mul_eq_zero.mp hmul).resolve_left hd
    have hpSum :
        (∑ b : C, δ⁻¹*(z (j.val,.inl b)-z (i,.inl b))*p i (.inl b))=δ⁻¹*P := by
      unfold P
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hqSum :
        (∑ b : C, δ⁻¹*(z (j.val,.inr b)-z (i,.inr b))*q i (.inl b))=δ⁻¹*Q := by
      unfold Q
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    change (((ReservedBorder.localMatrix t t i).map (MvPolynomial.eval z)).mulVec f) j=0
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_option,
      ReservedBorder.localMatrix,map_one,one_mul,hf,Fintype.sum_sum_type,
      map_mul,MvPolynomial.eval_C,map_sub,MvPolynomial.eval_X,hp,hq]
    change c i+((∑ b : C, δ⁻¹*(z (j.val,.inl b)-z (i,.inl b))*p i (.inl b))+
      (∑ b : C, δ⁻¹*(z (j.val,.inr b)-z (i,.inr b))*q i (.inl b)))=0
    rw [hpSum,hqSum]
    calc
      _ = δ⁻¹*(P+Q+c i*δ) := by field_simp [hd]; ring
      _ = 0 := by rw [hlin,mul_zero]
  have hall (i : Slice G) : p i=0 ∧ q i=0 ∧ c i=0 := by
    let f : ReservedBorder.Coeff C → ℂ := fun x =>
      match x with
      | none => c i
      | some (.inl b) => p i (.inl b)
      | some (.inr b) => q i (.inl b)
    have h := hreserved i f rfl (fun _ => rfl) (fun _ => rfl)
    refine ⟨?_,?_,?_⟩
    · funext b
      rcases b with b | d
      · exact congrFun h (some (.inl b))
      · exact hpFree i d
    · funext b
      rcases b with b | d
      · exact congrFun h (some (.inr b))
      · exact hqFree i d
    · exact congrFun h none
  funext i j k
  obtain ⟨hp,hq,hc⟩ := hall i
  rw [hform,hp,hq,hc]
  cases j <;> cases k <;> simp [tail]
end ResearchVerification.Friedland.EvenBorderConormal
end
section
namespace ResearchVerification.Friedland.EvenBorderWitness
open GroupedCollisionGlue
open EvenBorderConormal
open scoped BigOperators
section Basis
variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C]
  [DecidableEq I] [DecidableEq J] [DecidableEq C]
def unit {A : Type*} [DecidableEq A] (a : A) (b : A) : K :=
  if b=a then 1 else 0
omit [DecidableEq J] [DecidableEq C] in
theorem eval_first (F : I × J × C → K) (i : I) (y : J → K) (z : C → K) :
    eval3 F (unit i) y z = ∑ j, ∑ k, F (i,j,k)*y j*z k := by
  unfold eval3
  rw [Fintype.sum_prod_type]
  calc
    (∑ h : I, ∑ q : J × C, F (h,q)*unit i h*y q.1*z q.2) =
        ∑ h : I, if h=i then ∑ q : J × C, F (i,q)*y q.1*z q.2 else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h=i
      · subst h
        simp [unit]
      · simp [unit,hh]
    _ = _ := by simp [Fintype.sum_prod_type]
omit [DecidableEq C] in
theorem eval_first_second (F : I × J × C → K) (i : I) (j : J) (z : C → K) :
    eval3 F (unit i) (unit j) z = ∑ k, F (i,j,k)*z k := by
  rw [eval_first]
  calc
    (∑ h : J, ∑ k : C, F (i,h,k)*unit j h*z k) =
        ∑ h : J, if h=j then ∑ k : C, F (i,j,k)*z k else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h=j
      · subst h
        simp [unit]
      · simp [unit,hh]
    _ = _ := by simp
omit [DecidableEq J] in
theorem eval_first_third (F : I × J × C → K) (i : I) (y : J → K) (k : C) :
    eval3 F (unit i) y (unit k) = ∑ j, F (i,j,k)*y j := by
  rw [eval_first]
  apply Finset.sum_congr rfl
  intro j _
  simp [unit,mul_ite]
theorem eval_basis (F : I × J × C → K) (i : I) (j : J) (k : C) :
    eval3 F (unit i) (unit j) (unit k)=F (i,j,k) := by
  rw [eval_first_second]
  simp [unit,mul_ite]
omit [DecidableEq I] [DecidableEq J] [DecidableEq C] in
theorem eval_add_first (F : I × J × C → K) (u v : I → K) (y : J → K) (z : C → K) :
    eval3 F (u+v) y z=eval3 F u y z+eval3 F v y z := by
  unfold eval3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Pi.add_apply]
  ring
end Basis
variable {G C D : Type} [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
theorem even_border
    (e : ∀ i : Slice G, ReservedBorder.Other i ≃ ReservedBorder.Coeff C) :
    TensorBorderGlue.BorderWitness (A:=Slice G) (B:=Old C D) (H:=Fin 2)
      (R:=G × D) (S:=Slice G) := by
  classical
  obtain ⟨t,Y₀,Z₀,h⟩ := even_conormal (D:=D) e
  let E : BorderNormalForm.Axis (Old C D) ≃ TensorBorderGlue.Axis (Old C D) (Fin 2) :=
    Equiv.sumComm _ _
  let X : TensorBorderGlue.Pt (G×D) (Slice G) → Slice G → ℂ := fun p =>
    match p with
    | .inl (g,_) => unit (g,0)+unit (g,1)
    | .inr i => unit i
  let Y : TensorBorderGlue.Pt (G×D) (Slice G) → TensorBorderGlue.Axis (Old C D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl (_,d) => unit (.inl (.inr d))
    | .inr i => fun j => BorderNormalForm.point (t i) (Y₀ i) (E.symm j)
  let Z : TensorBorderGlue.Pt (G×D) (Slice G) → TensorBorderGlue.Axis (Old C D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl (_,d) => unit (.inl (.inr d))
    | .inr i => fun j => BorderNormalForm.point (t i) (Z₀ i) (E.symm j)
  apply TensorBorderDuality.border_witness_of_conormal_zero X Y Z
  · rintro ⟨g,d⟩ j
    simp [Y,unit]
  · rintro ⟨g,d⟩ j
    simp [Z,unit]
  · intro f hOld hcon
    rcases hcon with ⟨hRad,hL,hR⟩
    let F : Slice G → BorderNormalForm.Axis (Old C D) →
        BorderNormalForm.Axis (Old C D) → ℂ := fun i j k => f (i,E j,E k)
    have hO (i : Slice G) (j k : Old C D) : F i (.inr j) (.inr k)=0 := by
      exact hOld i j k
    have hleft (i : Slice G) (j : BorderNormalForm.Axis (Old C D)) :
        BorderNormalForm.leftArm (F i) (BorderNormalForm.point (t i) (Z₀ i)) j=0 := by
      have H := hL (.inr i) (unit (E j))
      change eval3 f (unit i) (unit (E j))
        (fun k => BorderNormalForm.point (t i) (Z₀ i) (E.symm k))=0 at H
      rw [eval_first_second] at H
      unfold BorderNormalForm.leftArm
      have hs := E.sum_comp (fun k => f (i,E j,k)*
        BorderNormalForm.point (t i) (Z₀ i) (E.symm k))
      simpa [F] using hs.trans H
    have hright (i : Slice G) (k : BorderNormalForm.Axis (Old C D)) :
        BorderNormalForm.rightArm (F i) (BorderNormalForm.point (t i) (Y₀ i)) k=0 := by
      have H := hR (.inr i) (unit (E k))
      change eval3 f (unit i)
        (fun j => BorderNormalForm.point (t i) (Y₀ i) (E.symm j)) (unit (E k))=0 at H
      rw [eval_first_third] at H
      unfold BorderNormalForm.rightArm
      have hs := E.sum_comp (fun j => f (i,j,E k)*
        BorderNormalForm.point (t i) (Y₀ i) (E.symm j))
      simpa [F] using hs.trans H
    have hrad (i j : Slice G) :
        BorderNormalForm.eval (F i) (BorderNormalForm.point (t j) (Y₀ j))
          (BorderNormalForm.point (t j) (Z₀ j))=0 := by
      have H := hRad (.inr j) (unit i)
      change eval3 f (unit i)
        (fun b => BorderNormalForm.point (t j) (Y₀ j) (E.symm b))
        (fun c => BorderNormalForm.point (t j) (Z₀ j) (E.symm c))=0 at H
      rw [eval_first] at H
      unfold BorderNormalForm.eval
      calc
        _ = ∑ b : BorderNormalForm.Axis (Old C D), ∑ c : TensorBorderGlue.Axis (Old C D) (Fin 2),
            f (i,E b,c)*BorderNormalForm.point (t j) (Y₀ j) b*
            BorderNormalForm.point (t j) (Z₀ j) (E.symm c) := by
          apply Finset.sum_congr rfl
          intro b _
          simpa [F] using E.sum_comp (fun c => f (i,E b,c)*
            BorderNormalForm.point (t j) (Y₀ j) b*
            BorderNormalForm.point (t j) (Z₀ j) (E.symm c))
        _ = 0 := by
          have hs := E.sum_comp (fun b => ∑ c : TensorBorderGlue.Axis (Old C D) (Fin 2),
            f (i,b,c)*BorderNormalForm.point (t j) (Y₀ j) (E.symm b)*
            BorderNormalForm.point (t j) (Z₀ j) (E.symm c))
          simpa using hs.trans H
    have hp (g : G) (d : D) (j : Fin 2) :
        F (g,0) (.inl j) (.inr (.inr d))+
        F (g,1) (.inl j) (.inr (.inr d))=0 := by
      have H := hL (.inl (g,d)) (unit (.inr j))
      change eval3 f (unit (g,0)+unit (g,1)) (unit (.inr j)) (unit (.inl (.inr d)))=0 at H
      rw [eval_add_first,eval_basis,eval_basis] at H
      exact H
    have hq (g : G) (d : D) (k : Fin 2) :
        F (g,0) (.inr (.inr d)) (.inl k)+
        F (g,1) (.inr (.inr d)) (.inl k)=0 := by
      have H := hR (.inl (g,d)) (unit (.inr k))
      change eval3 f (unit (g,0)+unit (g,1)) (unit (.inl (.inr d))) (unit (.inr k))=0 at H
      rw [eval_add_first,eval_basis,eval_basis] at H
      exact H
    have hF := h F hO hleft hright hrad hp hq
    funext q
    obtain ⟨i,j,k⟩ := q
    have H := congrFun (congrFun (congrFun hF i) (E.symm j)) (E.symm k)
    simpa [F] using H
end ResearchVerification.Friedland.EvenBorderWitness
end
section
namespace ResearchVerification.Friedland.EvenSquareGrowth
open TensorBorderGlue
open MvPolynomial
open scoped BigOperators
section Padding
variable {A B H R S P : Type}
  [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S] [Fintype P]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]
def padPoint (t : Pt R S) : Pt (R ⊕ P) S :=
  t.elim (fun r => .inl (.inl r)) Sum.inr
def padCol (c : FullCol A B H R S) : FullCol A B H (R ⊕ P) S :=
  (padPoint c.1,c.2)
theorem pad_border (hb : BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) :
    BorderWitness (A:=A) (B:=B) (H:=H) (R:=R ⊕ P) (S:=S) := by
  classical
  obtain ⟨x,hx⟩ := hb
  let x' : Param A B H (R ⊕ P) S → ℂ := fun p => match p with
    | .inl (.inl r,d) => x (.inl (r,d))
    | .inl (.inr _,_) => 0
    | .inr v => x (.inr v)
  have hX (t : Pt R S) (i : A) :
      eval x' (xp (padPoint (P:=P) t) i) = eval x (xp t i) := by
    cases t <;> simp [x',xp,padPoint]
  have hY (t : Pt R S) (j : Axis B H) :
      eval x' (yp (padPoint (P:=P) t) j) = eval x (yp t j) := by
    cases t <;> cases j <;> simp [x',yp,padPoint]
  have hZ (t : Pt R S) (k : Axis B H) :
      eval x' (zp (padPoint (P:=P) t) k) = eval x (zp t k) := by
    cases t <;> cases k <;> simp [x',zp,padPoint]
  have he (q : FullRow A B H) (c : FullCol A B H R S) :
      eval x' (fullMatrix q (padCol (P:=P) c)) = eval x (fullMatrix q c) := by
    rcases q with ⟨i,j,k⟩
    rcases c with ⟨t,d⟩
    rcases d with i'|j'|k'
    · by_cases hh : i'=i <;> simp [padCol,fullMatrix,hh,hY,hZ]
    · by_cases hh : j'=j <;> simp [padCol,fullMatrix,hh,hX,hZ]
    · by_cases hh : k'=k <;> simp [padCol,fullMatrix,hh,hX,hY]
  refine ⟨x',?_⟩
  intro T
  obtain ⟨v,hv⟩ := hx T
  let w : FullCol A B H (R ⊕ P) S → ℂ := fun d =>
    ∑ c : FullCol A B H R S, if padCol c=d then v c else 0
  refine ⟨w,?_⟩
  funext q
  change (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R ⊕ P) (S:=S)).submatrix
    newRow id).map (eval x')).mulVec
      (fun d => ∑ c : FullCol A B H R S, if padCol c=d then v c else 0) q=T q
  rw [mulVec_column_extension]
  simp only [Matrix.map_apply,Matrix.submatrix_apply,id_eq,he]
  exact congrFun hv q
end Padding
theorem paired_budget (s m : ℕ) (hs : 2 ≤ s) (hm : 2*s ≤ m) :
    s*(m-(s-1)) ≤ SquareWidthAnchors.expected (2*s) m := by
  have H := SquareWidthAnchors.expected_border_budget (2*s) m (by omega) hm
  have he : 2*m-2*s+2 = 2*(m-(s-1)) := by omega
  rw [he] at H
  have H' : 4*(s*(m-(s-1))) ≤ 4*SquareWidthAnchors.expected (2*s) m := by
    calc
      _ = 2*s*(2*(m-(s-1))) := by ring
      _ ≤ _ := H
  omega
theorem even_width_step (s m : ℕ) (hs : 2 ≤ s) (hm : 2*s ≤ m)
    (hr : SquareWidthAnchors.expected (2*s) (m+2) =
      SquareWidthAnchors.expected (2*s) m+2*s)
    (hb : SquareWidthAnchors.BoundedSquare (2*s) m) :
    SquareWidthAnchors.BoundedSquare (2*s) (m+2) := by
  classical
  let G := Fin s
  let C := Fin (s-1)
  let D := Fin (m-(s-1))
  let A := EvenBorderConormal.Slice G
  let B := EvenBorderConormal.Old C D
  let r := SquareWidthAnchors.expected (2*s) m
  let P := Fin (r-s*(m-(s-1)))
  let R := (G × D) ⊕ P
  have hbudget : s*(m-(s-1)) ≤ r := paired_budget s m hs hm
  let ea : Fin (2*s) ≃ A := Fintype.equivOfCardEq (by
    simp [A,G,EvenBorderConormal.Slice,Nat.mul_comm])
  let eb : Fin m ≃ B := Fintype.equivOfCardEq (by
    simp [B,C,D,EvenBorderConormal.Old]
    omega)
  let er : Fin r ≃ R := Fintype.equivOfCardEq (by
    simp [R,G,D,P]
    omega)
  have e (i : A) : ReservedBorder.Other i ≃ ReservedBorder.Coeff C :=
    Fintype.equivOfCardEq (by
      change Fintype.card {j : A // ¬j=i} = Fintype.card (Option (C ⊕ C))
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      simp [A,G,C,EvenBorderConormal.Slice]
      omega)
  have hborder0 := EvenBorderWitness.even_border (G:=G) (C:=C) (D:=D) e
  have hborder : BorderWitness (A:=A) (B:=B) (H:=Fin 2) (R:=R) (S:=A) :=
    pad_border (P:=P) hborder0
  have hbase : GenericSquareGrowth.Spans A B R :=
    GenericSquareGrowth.reindex ea.symm eb.symm er.symm (GenericSquareGrowth.spans_of_bounded _ _ hb)
  have hfull := GenericSquareGrowth.grow_spans hbase hborder
  let eB : Fin (m+2) ≃ Axis B (Fin 2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,← Fintype.card_congr eb]
    simp)
  let eR : Fin (SquareWidthAnchors.expected (2*s) (m+2)) ≃ Pt R A :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,hr,Fintype.card_sum,← Fintype.card_congr er,
        ← Fintype.card_congr ea]
      simp [r])
  exact GenericSquareGrowth.bounded_of_spans _ _
    (GenericSquareGrowth.reindex ea eB eR hfull)
theorem even_all_widths_of_anchors (s : ℕ) (hs : 2 ≤ s)
    (hseed : ∀ m, SquareWidthAnchors.Anchor (2*s) m →
      m ≤ 2*s+2*s*(2*s-2)*(2*s-2)+1 → SquareWidthAnchors.BoundedSquare (2*s) m) :
    ∀ m, 2*s ≤ m → SquareWidthAnchors.BoundedSquare (2*s) m := by
  exact SquareWidthAnchors.all_widths_of_anchors (2*s) (by omega)
    (SquareWidthAnchors.BoundedSquare (2*s)) hseed
    (fun m hm hr hb => even_width_step s m hs hm hr hb)
end ResearchVerification.Friedland.EvenSquareGrowth
end
section
namespace ResearchVerification.Friedland.OddBorderPolynomial
open Polynomial
open scoped BigOperators
noncomputable def dd (t : ℂ) : ℕ → Polynomial ℂ
  | 0 => 0
  | n+1 => X * dd t n + C (t^n)
theorem dd_eval (t x : ℂ) (n : ℕ) :
    (x-t)*(dd t n).eval x = x^n-t^n := by
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    simp only [dd,eval_add,eval_mul,eval_X,eval_C,pow_succ]
    calc
      _ = x*((x-t)*(dd t n).eval x)+(x-t)*t^n := by ring
      _ = _ := by rw [ih]; ring
theorem dd_coeff (t : ℂ) (n k : ℕ) :
    (dd t n).coeff k = if k<n then t^(n-1-k) else 0 := by
  induction n generalizing k with
  | zero => simp [dd]
  | succ n ih =>
    cases k with
    | zero =>
      rw [dd,coeff_add,coeff_X_mul_zero,zero_add,coeff_C]
      simp
    | succ k =>
      rw [dd,coeff_add,coeff_X_mul,ih]
      have he : n-1-k = n+1-1-(k+1) := by omega
      simp only [coeff_C,Nat.succ_ne_zero,if_false,add_zero,Nat.succ_lt_succ_iff,he]
noncomputable def shifted (t : ℂ) (n : ℕ) : Polynomial ℂ :=
  (X+C t)*dd t n
theorem shifted_coeff_zero (t : ℂ) (n : ℕ) (hn : 0<n) :
    (shifted t n).coeff 0 = t^n := by
  rw [shifted,add_mul,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_mul,dd_coeff,if_pos hn]
  rw [Nat.sub_zero,← pow_succ',show n-1+1=n by omega]
theorem shifted_coeff_succ (t : ℂ) (n k : ℕ) :
    (shifted t n).coeff (k+1) =
      (if k<n then t^(n-1-k) else 0) +
        t*(if k+1<n then t^(n-1-(k+1)) else 0) := by
  simp [shifted,add_mul,dd_coeff]
theorem shifted_above (t : ℂ) (n k : ℕ) (h : n<k) :
    (shifted t n).coeff k = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  rw [shifted_coeff_succ]
  simp [show ¬j<n by omega,show ¬j+1<n by omega]
theorem shifted_top (t : ℂ) (n : ℕ) (h : 0<n) :
    (shifted t n).coeff n=1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  rw [shifted_coeff_succ]
  simp
theorem triangular_zero {I : Type*} [Fintype I]
    (d : I → ℕ) (hd : Function.Injective d)
    (f : I → ℂ) (P : I → Polynomial ℂ) (Q : Polynomial ℂ)
    (hdiag : ∀ i, (P i).coeff (d i)=1)
    (habove : ∀ i k, d i<k → (P i).coeff k=0)
    (hQ : ∀ i, Q.coeff (d i)=0)
    (h : Q+∑ i, C (f i)*P i=0) : f=0 := by
  classical
  by_contra hn
  have hne : ∃ i, f i≠0 := by
    by_contra! he
    exact hn (funext he)
  let S := Finset.univ.filter (fun i : I => f i≠0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,by simp [S,hi]⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S d hs
  have hfi : f i≠0 := (Finset.mem_filter.mp hi).2
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (d i)) h
  simp only [coeff_add,finsetSum_coeff,coeff_C_mul,coeff_zero,hQ,zero_add] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · exact hfi (by simpa [hdiag] using hcoeff)
  · intro j _ hj
    by_cases hf : f j=0
    · simp [hf]
    · have hjS : j∈S := by simp [S,hf]
      have hlt : d j<d i := lt_of_le_of_ne (hmax j hjS)
        (fun he => hj (hd he))
      simp [habove j _ hlt]
  · intro him
    exact (him (Finset.mem_univ i)).elim
noncomputable def low (s : ℕ) (t c pstar qstar : ℂ) (p : Fin (s-1) → ℂ) :
    Polynomial ℂ :=
  C c*(X+C t) + C pstar + C qstar*shifted t 3 +
    ∑ b, C (p b)*dd t (b.val+3)
noncomputable def equation (s : ℕ) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) : Polynomial ℂ :=
  low s t c pstar qstar p + ∑ b, C (q b)*shifted t (s+1+b.val)
theorem low_above (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p : Fin (s-1) → ℂ) (k : ℕ) (hk : s<k) :
    (low s t c pstar qstar p).coeff k=0 := by
  simp only [low,coeff_add,coeff_C_mul,finsetSum_coeff]
  have hk0 : k≠0 := by omega
  have hk1 : 1≠k := by omega
  simp only [coeff_X,coeff_C,hk0,hk1,if_false,add_zero,mul_zero,zero_add,
    shifted_above t 3 k (by omega : 3<k)]
  apply Finset.sum_eq_zero
  intro b _
  have hlt := b.isLt
  simp [dd_coeff,show ¬k<b.val+3 by omega]
theorem equation_above (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) (k : ℕ) (hk : 2*s-1<k) :
    (equation s t c pstar qstar p q).coeff k=0 := by
  simp only [equation,coeff_add,finsetSum_coeff,coeff_C_mul,
    low_above s hs t c pstar qstar p k (by omega : s<k),zero_add]
  apply Finset.sum_eq_zero
  intro b _
  have hb := b.isLt
  rw [shifted_above t _ _ (by omega),mul_zero]
theorem equation_zero_of_roots (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) (nodes : Fin (2*s) → ℂ)
    (hinj : Function.Injective nodes)
    (hroots : ∀ i, (equation s t c pstar qstar p q).eval (nodes i)=0) :
    equation s t c pstar qstar p q=0 := by
  classical
  let P := equation s t c pstar qstar p q
  have hdeg : P.natDegree ≤ 2*s-1 :=
    natDegree_le_iff_coeff_eq_zero.mpr (equation_above s hs t c pstar qstar p q)
  by_contra hP
  let S : Finset ℂ := Finset.univ.map ⟨nodes,hinj⟩
  have hS : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    apply Multiset.mem_toFinset.mpr
    exact (mem_roots hP).mpr (hroots i)
  have H := (Finset.card_le_card hS).trans
    ((Multiset.toFinset_card_le P.roots).trans (card_roots' P))
  have hcard : S.card=2*s := by simp [S]
  omega
theorem coupled_relation (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) (h : equation s t c pstar qstar p q=0) :
    q=0 ∧ pstar=t^3*qstar := by
  have hq : q=0 := by
    apply triangular_zero (fun b : Fin (s-1) => s+1+b.val)
      (fun i j h => Fin.ext (by dsimp at h; omega)) q (fun b => shifted t (s+1+b.val))
      (low s t c pstar qstar p)
    · intro b
      exact shifted_top t _ (by omega)
    · intro b k hk
      exact shifted_above t _ _ hk
    · intro b
      exact low_above s hs t c pstar qstar p _ (by omega)
    · exact h
  have hlow : low s t c pstar qstar p=0 := by simpa [equation,hq] using h
  have h0 := congrArg (fun P : Polynomial ℂ => P.coeff 0) hlow
  have h1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) hlow
  simp only [low,coeff_add,coeff_C_mul,finsetSum_coeff,coeff_zero] at h0 h1
  simp [dd_coeff,shifted_coeff_zero] at h0
  simp [dd_coeff,shifted_coeff_succ] at h1
  have hsum : (∑ b : Fin (s-1), p b*t^(b.val+2)) =
      t*(∑ b : Fin (s-1), p b*t^(b.val+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [show b.val+2=b.val+1+1 by omega,pow_succ]
    ring
  rw [hsum] at h0
  exact ⟨hq,by linear_combination h0-t*h1⟩
theorem reserved_zero (s : ℕ) (hs : 3 ≤ s) (t c : ℂ)
    (p q : Fin (s-1) → ℂ) (h : equation s t c 0 0 p q=0) :
    p=0 ∧ q=0 ∧ c=0 := by
  obtain ⟨hq,_⟩ := coupled_relation s hs t c 0 0 p q h
  have hlow : C c*(X+C t)+∑ b, C (p b)*dd t (b.val+3)=0 := by
    simpa [equation,low,hq] using h
  have hp : p=0 := by
    apply triangular_zero (fun b : Fin (s-1) => b.val+2)
      (fun i j h => Fin.ext (by dsimp at h; omega)) p (fun b => dd t (b.val+3))
      (C c*(X+C t))
    · intro b
      simp [dd_coeff]
    · intro b k hk
      simp [dd_coeff,show ¬k<b.val+3 by omega]
    · intro b
      simp [coeff_C_mul,coeff_add,coeff_X]
    · exact hlow
  have H := congrArg (fun P : Polynomial ℂ => P.coeff 1) hlow
  exact ⟨hp,hq,by simpa [hp,coeff_C_mul,coeff_add] using H⟩
end ResearchVerification.Friedland.OddBorderPolynomial
end
section
namespace ResearchVerification.Friedland.OddBorderRadial
open scoped BigOperators
open BorderNormalForm
open OddBorderPolynomial
abbrev Old (s : ℕ) (D : Type) := Fin (s-1) ⊕ Option D
def yt {s : ℕ} {D : Type} (t : ℂ) : Old s D → ℂ
  | .inl b => t^(s+1+b.val)
  | .inr none => t^3
  | .inr (some _) => 0
def zt {s : ℕ} {D : Type} (t : ℂ) : Old s D → ℂ
  | .inl b => t^(b.val+3)
  | .inr none => t
  | .inr (some _) => 0
variable {D : Type} [Fintype D]
theorem zdiff (s : ℕ) (t x : ℂ) (p : Old s D → ℂ) :
    (∑ b, p b*(zt x b-zt t b)) =
      (x-t)*((∑ b : Fin (s-1), p (.inl b)*(dd t (b.val+3)).eval x)+p (.inr none)) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_option,zt,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  rw [mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    calc
      _ = p (.inl b)*((x-t)*(dd t (b.val+3)).eval x) := by rw [dd_eval]
      _ = _ := by ring
  · ring
theorem ydiff (s : ℕ) (t x : ℂ) (q : Old s D → ℂ) :
    (∑ b, q b*(yt x b-yt t b)) =
      (x-t)*((∑ b : Fin (s-1), q (.inl b)*(dd t (s+1+b.val)).eval x)+
        q (.inr none)*(dd t 3).eval x) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_option,yt,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  rw [mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    calc
      _ = q (.inl b)*((x-t)*(dd t (s+1+b.val)).eval x) := by rw [dd_eval]
      _ = _ := by ring
  · calc
      _ = q (.inr none)*((x-t)*(dd t 3).eval x) := by rw [dd_eval]
      _ = _ := by ring
theorem radial_identity (s : ℕ) (t x c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k) :
    BorderNormalForm.eval F (point x (yt x)) (point (x^2) (zt x)) =
      (x-t)^2*(equation s t c (p (.inr none)) (q (.inr none))
        (fun b => p (.inl b)) (fun b => q (.inl b))).eval x := by
  rw [evaluate_normal F t (t^2) (yt t) (zt t) p q c hform,
    zdiff s t x p,ydiff s t x q]
  simp only [equation,low,shifted,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_finsetSum]
  have H : (∑ b : Fin (s-1), q (.inl b)*((x+t)*(dd t (s+1+b.val)).eval x)) =
      (x+t)*(∑ b : Fin (s-1), q (.inl b)*(dd t (s+1+b.val)).eval x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [H]
  ring
theorem radial_polynomial_zero (s : ℕ) (hs : 3 ≤ s)
    (t c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k)
    (nodes : Fin (2*s) → ℂ) (hinj : Function.Injective nodes)
    (hne : ∀ i, nodes i≠t)
    (hrad : ∀ i, BorderNormalForm.eval F (point (nodes i) (yt (nodes i)))
      (point ((nodes i)^2) (zt (nodes i)))=0) :
    equation s t c (p (.inr none)) (q (.inr none))
      (fun b => p (.inl b)) (fun b => q (.inl b))=0 := by
  apply equation_zero_of_roots s hs _ _ _ _ _ _ nodes hinj
  intro i
  have H := hrad i
  rw [radial_identity s t (nodes i) c p q F hform] at H
  exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (hne i)))
end ResearchVerification.Friedland.OddBorderRadial
end
section
namespace ResearchVerification.Friedland.OddBorderFreeCoordinates
open scoped BigOperators
open EvenBorderConormal
theorem two_evaluations_zero (u v x y : ℂ) (hne : u≠v)
    (h₀ : x+u*y=0) (h₁ : x+v*y=0) : x=0 ∧ y=0 := by
  have h : (u-v)*y=0 := by linear_combination h₀-h₁
  have hy := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hy] using h₀,hy⟩
theorem cycle_pair_zero {I : Type*} (next : I ≃ I)
    (hne : ∀ i, next i≠i) (t theta : I → ℂ)
    (ht : Function.Injective t) (hθ : Function.Injective theta)
    (x y : I → ℂ)
    (h₀ : ∀ i, (x i+theta i*y i)+(x (next i)+theta i*y (next i))=0)
    (h₁ : ∀ i, t i*(x i+theta i*y i)+
      t (next i)*(x (next i)+theta i*y (next i))=0) :
    x=0 ∧ y=0 := by
  have each (i : I) :
      x i+theta i*y i=0 ∧ x (next i)+theta i*y (next i)=0 :=
    paired_zero _ _ _ _ (fun h => hne i (ht h.symm)) (h₀ i) (h₁ i)
  have hall (i : I) : x i=0 ∧ y i=0 := by
    have H := (each (next.symm i)).2
    rw [next.apply_symm_apply] at H
    have hd : theta i≠theta (next.symm i) := by
      intro he
      have h := congrArg next (hθ he)
      rw [next.apply_symm_apply] at h
      exact hne i h
    exact two_evaluations_zero _ _ _ _ hd (each i).1 H
  exact ⟨funext fun i => (hall i).1,funext fun i => (hall i).2⟩
theorem isolate_moment (t u v w : ℝ) (ht : 0<t) (hu : 0<u)
    (hv : 0<v) (hw : 0<w) (htu : t≠u) (htv : t≠v) (htw : t≠w)
    (x y z q : ℂ)
    (h0 : x+y+z+q=0)
    (h2 : (t:ℂ)^2*x+(u:ℂ)^2*y+(v:ℂ)^2*z+(w:ℂ)^2*q=0)
    (h3 : (t:ℂ)^3*x+(u:ℂ)^3*y+(v:ℂ)^3*z+(w:ℂ)^3*q=0)
    (h4 : (t:ℂ)^4*x+(u:ℂ)^4*y+(v:ℂ)^4*z+(w:ℂ)^4*q=0) : x=0 := by
  let A : ℂ := (u:ℂ)+(v:ℂ)+(w:ℂ)
  let B : ℂ := (u:ℂ)*(v:ℂ)+(u:ℂ)*(w:ℂ)+(v:ℂ)*(w:ℂ)
  let D : ℂ := (u:ℂ)*(v:ℂ)*(w:ℂ)
  let P (s : ℂ) := (s-(u:ℂ))*(s-(v:ℂ))*(s-(w:ℂ))*(B*s+D)
  have hpoly (s : ℂ) : P s=B*s^4+(D-B*A)*s^3+(B^2-D*A)*s^2-D^2 := by
    dsimp [P,A,B,D]
    ring
  have hpU : P u=0 := by simp [P]
  have hpV : P v=0 := by simp [P]
  have hpW : P w=0 := by simp [P]
  have hsum : x*P t+y*P u+z*P v+q*P w=0 := by
    rw [hpoly,hpoly,hpoly,hpoly]
    linear_combination B*h4+(D-B*A)*h3+(B^2-D*A)*h2-D^2*h0
  rw [hpU,hpV,hpW,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at hsum
  have htu' : (t:ℂ)-(u:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast htu
  have htv' : (t:ℂ)-(v:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast htv
  have htw' : (t:ℂ)-(w:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast htw
  have hpos : 0<(u*v+u*w+v*w)*t+u*v*w := by positivity
  have hlast : B*(t:ℂ)+D≠0 := by
    dsimp [B,D]
    exact_mod_cast (ne_of_gt hpos)
  have hp : P t≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero htu' htv') htw') hlast
  exact (mul_eq_zero.mp hsum).resolve_right hp
theorem four_moments_zero (t : Fin 4 → ℝ) (f : Fin 4 → ℂ)
    (hpos : ∀ i, 0<t i) (hinj : Function.Injective t)
    (h0 : ∑ i, f i=0)
    (h2 : ∑ i, ((t i:ℂ)^2)*f i=0)
    (h3 : ∑ i, ((t i:ℂ)^3)*f i=0)
    (h4 : ∑ i, ((t i:ℂ)^4)*f i=0) : f=0 := by
  have hn (i j : Fin 4) (h : i≠j) : t i≠t j := fun he => h (hinj he)
  simp only [Fin.sum_univ_four] at h0 h2 h3 h4
  funext i
  fin_cases i
  · exact isolate_moment _ _ _ _ (hpos 0) (hpos 1) (hpos 2) (hpos 3)
      (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 0 3 (by decide))
      _ _ _ _ h0 h2 h3 h4
  · apply isolate_moment (t 1) (t 0) (t 2) (t 3)
      (hpos 1) (hpos 0) (hpos 2) (hpos 3)
      (hn 1 0 (by decide)) (hn 1 2 (by decide)) (hn 1 3 (by decide))
      (f 1) (f 0) (f 2) (f 3)
    · linear_combination h0
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  · apply isolate_moment (t 2) (t 0) (t 1) (t 3)
      (hpos 2) (hpos 0) (hpos 1) (hpos 3)
      (hn 2 0 (by decide)) (hn 2 1 (by decide)) (hn 2 3 (by decide))
      (f 2) (f 0) (f 1) (f 3)
    · linear_combination h0
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  · apply isolate_moment (t 3) (t 0) (t 1) (t 2)
      (hpos 3) (hpos 0) (hpos 1) (hpos 2)
      (hn 3 0 (by decide)) (hn 3 1 (by decide)) (hn 3 2 (by decide))
      (f 3) (f 0) (f 1) (f 2)
    · linear_combination h0
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
theorem four_coupled_zero (t : Fin 4 → ℝ) (p q : Fin 4 → ℂ)
    (hpos : ∀ i, 0<t i) (hinj : Function.Injective t)
    (hrel : ∀ i, p i=(t i:ℂ)^3*q i)
    (hp0 : ∑ i, p i=0) (hp1 : ∑ i, (t i:ℂ)*p i=0)
    (hq0 : ∑ i, q i=0) (hq2 : ∑ i, (t i:ℂ)^2*q i=0) :
    p=0 ∧ q=0 := by
  have h3 : ∑ i, (t i:ℂ)^3*q i=0 := by simpa only [← hrel] using hp0
  have h4 : ∑ i, (t i:ℂ)^4*q i=0 := by
    rw [show (∑ i, (t i:ℂ)^4*q i)=∑ i, (t i:ℂ)*p i from by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrel]
      ring]
    exact hp1
  have hq := four_moments_zero t q hpos hinj hq0 hq2 h3 h4
  exact ⟨funext fun i => by rw [hrel,hq]; simp,hq⟩
end ResearchVerification.Friedland.OddBorderFreeCoordinates
end
section
namespace ResearchVerification.Friedland.OddBorderConormal
open BorderNormalForm OddBorderRadial OddBorderPolynomial
open scoped BigOperators
variable {I D R : Type} [Fintype I] [Fintype D]
def FreeDetector (t : I → ℂ) (X : R → I → ℂ) (Y Z : R → Option D → ℂ) : Prop :=
  ∀ p q : I → Option D → ℂ,
    (∀ i, p i none=t i^3*q i none) →
    (∀ r, (∑ i, X r i*(∑ d, p i d*Z r d))=0) →
    (∀ r, (∑ i, t i*X r i*(∑ d, p i d*Z r d))=0) →
    (∀ r, (∑ i, X r i*(∑ d, q i d*Y r d))=0) →
    (∀ r, (∑ i, t i^2*X r i*(∑ d, q i d*Y r d))=0) →
    p=0 ∧ q=0
def padFree {s : ℕ} (v : Option D → ℂ) : Old s D → ℂ
  | .inl _ => 0
  | .inr d => v d
def padOld {s : ℕ} (v : Option D → ℂ) : Axis (Old s D) → ℂ
  | .inl _ => 0
  | .inr j => padFree v j
theorem left_eval (s : ℕ) (t c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k)
    (h : Fin 2) (v : Option D → ℂ) :
    (∑ k, F (.inl h) k*padOld v k)=
      head (B:=Old s D) t (.inl h)*(∑ d : Option D,p (.inr d)*v d) := by
  simp only [Fintype.sum_sum_type,padOld,padFree,mul_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hform]
  simp [head,tail,mul_assoc]
theorem right_eval (s : ℕ) (t c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k)
    (h : Fin 2) (v : Option D → ℂ) :
    (∑ j, F j (.inl h)*padOld v j)=
      head (B:=Old s D) (t^2) (.inl h)*(∑ d : Option D,q (.inr d)*v d) := by
  simp only [Fintype.sum_sum_type,padOld,padFree,mul_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hform]
  simp only [head,tail,zero_mul,add_zero,zero_add,mul_zero]
  ring
theorem odd_conormal (s : ℕ) (hs : 3 ≤ s)
    (t : I → ℂ) (ht : Function.Injective t)
    (e : ∀ i : I, Fin (2*s) ≃ {j : I // j≠i})
    (X : R → I → ℂ) (Y Z : R → Option D → ℂ)
    (hdet : FreeDetector t X Y Z)
    (F : I → Axis (Old s D) → Axis (Old s D) → ℂ)
    (hOld : ∀ i j k, F i (.inr j) (.inr k)=0)
    (hL : ∀ i j, leftArm (F i) (point ((t i)^2) (zt (t i))) j=0)
    (hR : ∀ i k, rightArm (F i) (point (t i) (yt (t i))) k=0)
    (hRad : ∀ i j, BorderNormalForm.eval (F i) (point (t j) (yt (t j)))
      (point ((t j)^2) (zt (t j)))=0)
    (hP : ∀ r h, (∑ i, X r i*(∑ k, F i (.inl h) k*padOld (Z r) k))=0)
    (hQ : ∀ r h, (∑ i, X r i*(∑ j, F i j (.inl h)*padOld (Y r) j))=0) :
    F=0 := by
  choose p q c hform using fun i =>
    normal_form (F i) (t i) ((t i)^2) (yt (t i)) (zt (t i))
      (hOld i) (hL i) (hR i)
  have hpoly (i : I) : equation s (t i) (c i) (p i (.inr none)) (q i (.inr none))
      (fun b => p i (.inl b)) (fun b => q i (.inl b))=0 := by
    let nodes : Fin (2*s) → ℂ := fun j => t (e i j).val
    have hinj : Function.Injective nodes := by
      intro j k he
      apply (e i).injective
      apply Subtype.ext
      exact ht he
    have hne (j : Fin (2*s)) : nodes j≠t i :=
      fun he => (e i j).property (ht he)
    exact radial_polynomial_zero s hs (t i) (c i) (p i) (q i) (F i)
      (hform i) nodes hinj hne (fun j => hRad i (e i j).val)
  let pf : I → Option D → ℂ := fun i d => p i (.inr d)
  let qf : I → Option D → ℂ := fun i d => q i (.inr d)
  have hrel (i : I) : pf i none=t i^3*qf i none :=
    (coupled_relation s hs (t i) (c i) (pf i none) (qf i none)
      (fun b => p i (.inl b)) (fun b => q i (.inl b)) (hpoly i)).2
  have hp (r : R) (h : Fin 2) :
      (∑ i, X r i*(head (B:=Old s D) (t i) (.inl h)*
        (∑ d, pf i d*Z r d)))=0 := by
    have H := hP r h
    simp_rw [left_eval s _ _ _ _ _ (hform _)] at H
    exact H
  have hq (r : R) (h : Fin 2) :
      (∑ i, X r i*(head (B:=Old s D) ((t i)^2) (.inl h)*
        (∑ d, qf i d*Y r d)))=0 := by
    have H := hQ r h
    simp_rw [right_eval s _ _ _ _ _ (hform _)] at H
    exact H
  have hp0 (r : R) : (∑ i, X r i*(∑ d, pf i d*Z r d))=0 := by
    simpa [head] using hp r 1
  have hq0 (r : R) : (∑ i, X r i*(∑ d, qf i d*Y r d))=0 := by
    simpa [head] using hq r 1
  have hp1 (r : R) : (∑ i, t i*X r i*(∑ d, pf i d*Z r d))=0 := by
    have H := hp r 0
    simp only [head,if_true] at H
    have he : (∑ i, X r i*(t i*(∑ d, pf i d*Z r d)))=0 := by
      simpa using H
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hq1 (r : R) : (∑ i, t i^2*X r i*(∑ d, qf i d*Y r d))=0 := by
    have H := hq r 0
    simp only [head,if_true] at H
    have he : (∑ i, X r i*(t i^2*(∑ d, qf i d*Y r d)))=0 := by
      simpa using H
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨hpz,hqz⟩ := hdet pf qf hrel hp0 hp1 hq0 hq1
  have hfinal (i : I) : p i=0 ∧ q i=0 ∧ c i=0 := by
    have hpF (d : Option D) : p i (.inr d)=0 := congrFun (congrFun hpz i) d
    have hqF (d : Option D) : q i (.inr d)=0 := congrFun (congrFun hqz i) d
    have H := hpoly i
    rw [hpF none,hqF none] at H
    obtain ⟨hpR,hqR,hc⟩ := reserved_zero s hs (t i) (c i) _ _ H
    refine ⟨?_,?_,hc⟩
    · funext d
      cases d with
      | inl b => exact congrFun hpR b
      | inr d => exact hpF d
    · funext d
      cases d with
      | inl b => exact congrFun hqR b
      | inr d => exact hqF d
  funext i j k
  obtain ⟨hp',hq',hc⟩ := hfinal i
  rw [hform,hp',hq',hc]
  cases j <;> cases k <;> simp [tail]
end ResearchVerification.Friedland.OddBorderConormal
end
section
namespace ResearchVerification.Friedland.OddBorderWitness
open GroupedCollisionGlue EvenBorderWitness OddBorderConormal OddBorderRadial
open scoped BigOperators
section Basis
variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C]
theorem eval_slice_sum (F : I × J × C → K) (x : I → K) (y : J → K) (z : C → K) :
    eval3 F x y z=∑ i, x i*(∑ j, ∑ k, F (i,j,k)*y j*z k) := by
  unfold eval3
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem eval_second [DecidableEq J] (F : I × J × C → K) (x : I → K)
    (j : J) (z : C → K) :
    eval3 F x (unit j) z=∑ i, x i*(∑ k,F (i,j,k)*z k) := by
  rw [eval_slice_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  calc
    (∑ l : J, ∑ k : C, F (i,l,k)*unit j l*z k) =
        ∑ l : J, if l=j then ∑ k : C,F (i,j,k)*z k else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l=j
      · subst l
        simp [unit]
      · simp [unit,hl]
    _ = _ := by simp
theorem eval_third [DecidableEq C] (F : I × J × C → K) (x : I → K)
    (y : J → K) (k : C) :
    eval3 F x y (unit k)=∑ i, x i*(∑ j,F (i,j,k)*y j) := by
  rw [eval_slice_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [unit,mul_ite]
end Basis
variable {I D R : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Fintype R]
theorem odd_border (s : ℕ) (hs : 3 ≤ s)
    (t : I → ℂ) (ht : Function.Injective t)
    (e : ∀ i : I, Fin (2*s) ≃ {j : I // j≠i})
    (X₀ : R → I → ℂ) (Y₀ Z₀ : R → Option D → ℂ)
    (hdet : FreeDetector t X₀ Y₀ Z₀) :
    TensorBorderGlue.BorderWitness (A:=I) (B:=Old s D) (H:=Fin 2)
      (R:=R) (S:=I) := by
  classical
  let E : BorderNormalForm.Axis (Old s D) ≃ TensorBorderGlue.Axis (Old s D) (Fin 2) :=
    Equiv.sumComm _ _
  let X : TensorBorderGlue.Pt R I → I → ℂ := fun p =>
    match p with
    | .inl r => X₀ r
    | .inr i => unit i
  let Y : TensorBorderGlue.Pt R I → TensorBorderGlue.Axis (Old s D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl r => fun j => padOld (Y₀ r) (E.symm j)
    | .inr i => fun j => BorderNormalForm.point (t i) (yt (t i)) (E.symm j)
  let Z : TensorBorderGlue.Pt R I → TensorBorderGlue.Axis (Old s D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl r => fun j => padOld (Z₀ r) (E.symm j)
    | .inr i => fun j => BorderNormalForm.point ((t i)^2) (zt (t i)) (E.symm j)
  apply TensorBorderDuality.border_witness_of_conormal_zero X Y Z
  · intro r j
    rfl
  · intro r j
    rfl
  · intro f hOld hcon
    rcases hcon with ⟨hRad,hL,hR⟩
    let F : I → BorderNormalForm.Axis (Old s D) →
        BorderNormalForm.Axis (Old s D) → ℂ := fun i j k => f (i,E j,E k)
    have hO (i : I) (j k : Old s D) : F i (.inr j) (.inr k)=0 := by
      exact hOld i j k
    have hleft (i : I) (j : BorderNormalForm.Axis (Old s D)) :
        BorderNormalForm.leftArm (F i) (BorderNormalForm.point ((t i)^2) (zt (t i))) j=0 := by
      have H := hL (.inr i) (unit (E j))
      change eval3 f (unit i) (unit (E j))
        (fun k => BorderNormalForm.point ((t i)^2) (zt (t i)) (E.symm k))=0 at H
      rw [eval_first_second] at H
      unfold BorderNormalForm.leftArm
      have hs := E.sum_comp (fun k => f (i,E j,k)*
        BorderNormalForm.point ((t i)^2) (zt (t i)) (E.symm k))
      simpa [F] using hs.trans H
    have hright (i : I) (k : BorderNormalForm.Axis (Old s D)) :
        BorderNormalForm.rightArm (F i) (BorderNormalForm.point (t i) (yt (t i))) k=0 := by
      have H := hR (.inr i) (unit (E k))
      change eval3 f (unit i)
        (fun j => BorderNormalForm.point (t i) (yt (t i)) (E.symm j)) (unit (E k))=0 at H
      rw [eval_first_third] at H
      unfold BorderNormalForm.rightArm
      have hs := E.sum_comp (fun j => f (i,j,E k)*
        BorderNormalForm.point (t i) (yt (t i)) (E.symm j))
      simpa [F] using hs.trans H
    have hrad (i j : I) :
        BorderNormalForm.eval (F i) (BorderNormalForm.point (t j) (yt (t j)))
          (BorderNormalForm.point ((t j)^2) (zt (t j)))=0 := by
      have H := hRad (.inr j) (unit i)
      change eval3 f (unit i)
        (fun b => BorderNormalForm.point (t j) (yt (t j)) (E.symm b))
        (fun c => BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c))=0 at H
      rw [eval_first] at H
      unfold BorderNormalForm.eval
      calc
        _ = ∑ b : BorderNormalForm.Axis (Old s D), ∑ c : TensorBorderGlue.Axis (Old s D) (Fin 2),
            f (i,E b,c)*BorderNormalForm.point (t j) (yt (t j)) b*
            BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c) := by
          apply Finset.sum_congr rfl
          intro b _
          simpa [F] using E.sum_comp (fun c => f (i,E b,c)*
            BorderNormalForm.point (t j) (yt (t j)) b*
            BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c))
        _ = 0 := by
          have hs := E.sum_comp (fun b => ∑ c : TensorBorderGlue.Axis (Old s D) (Fin 2),
            f (i,b,c)*BorderNormalForm.point (t j) (yt (t j)) (E.symm b)*
            BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c))
          simpa using hs.trans H
    have hp (r : R) (h : Fin 2) :
        (∑ i, X₀ r i*(∑ k, F i (.inl h) k*padOld (Z₀ r) k))=0 := by
      have H := hL (.inl r) (unit (E (.inl h)))
      change eval3 f (X₀ r) (unit (E (.inl h)))
        (fun k => padOld (Z₀ r) (E.symm k))=0 at H
      rw [eval_second] at H
      calc
        _ = ∑ i, X₀ r i*(∑ k, f (i,E (.inl h),k)*padOld (Z₀ r) (E.symm k)) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          simpa [F] using E.sum_comp (fun k => f (i,E (.inl h),k)*padOld (Z₀ r) (E.symm k))
        _ = 0 := H
    have hq (r : R) (h : Fin 2) :
        (∑ i, X₀ r i*(∑ j, F i j (.inl h)*padOld (Y₀ r) j))=0 := by
      have H := hR (.inl r) (unit (E (.inl h)))
      change eval3 f (X₀ r) (fun j => padOld (Y₀ r) (E.symm j))
        (unit (E (.inl h)))=0 at H
      rw [eval_third] at H
      calc
        _ = ∑ i, X₀ r i*(∑ j, f (i,j,E (.inl h))*padOld (Y₀ r) (E.symm j)) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          simpa [F] using E.sum_comp (fun j => f (i,j,E (.inl h))*padOld (Y₀ r) (E.symm j))
        _ = 0 := H
    have hF := odd_conormal s hs t ht e X₀ Y₀ Z₀ hdet F hO hleft hright hrad hp hq
    funext q
    obtain ⟨i,j,k⟩ := q
    have H := congrFun (congrFun (congrFun hF i) (E.symm j)) (E.symm k)
    simpa [F] using H
end ResearchVerification.Friedland.OddBorderWitness
end
section
namespace ResearchVerification.Friedland.OddSquareGrowth
open TensorBorderGlue
open scoped BigOperators Nat
theorem odd_budget (s m : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m) :
    (2*s+1)*(2*(m-s)+1) ⌈/⌉ 4 ≤ SquareWidthAnchors.expected (2*s+1) m := by
  apply (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mpr
  have H := SquareWidthAnchors.expected_border_budget (2*s+1) m (by omega) hm
  have he : 2*m-(2*s+1)+2=2*(m-s)+1 := by omega
  rw [he] at H
  exact H
theorem even_ordinary_budget (s n : ℕ) :
    (2*s+1)*n+(2*s+1) ⌈/⌉ 4 =
      ((2*s+1)*(2*(2*n)+1)) ⌈/⌉ 4 := by
  let a := 2*s+1
  let r := a ⌈/⌉ 4
  have hr : a ≤ 4*r := (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mp le_rfl
  have hprev : 4*(r-1)<a := by
    by_contra! h
    have hh := (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mpr h
    have ha : 0<a := by dsimp [a]; omega
    have hpos : 0<r := by
      by_contra! hz
      have H : r=0 := by omega
      rw [H] at hr
      omega
    change r≤r-1 at hh
    omega
  change a*n+r = (a*(2*(2*n)+1)) ⌈/⌉ 4
  apply le_antisymm
  · by_contra! h
    have hh : (a*(2*(2*n)+1)) ⌈/⌉ 4 ≤ a*n+r-1 := by omega
    have H := (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mp hh
    have hpos : 0<r := by
      by_contra! hz
      have H : r=0 := by omega
      rw [H] at hr
      dsimp [a] at hr
      omega
    rw [show a*n+r-1=a*n+(r-1) by omega] at H
    have he : a*(2*(2*n)+1)=4*(a*n)+a := by ring
    rw [he,Nat.mul_add] at H
    omega
  · apply (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mpr
    calc
      a*(2*(2*n)+1)=4*(a*n)+a := by ring
      _ ≤ 4*(a*n)+4*r := Nat.add_le_add_left hr _
      _ = 4*(a*n+r) := by ring
theorem odd_width_step_of_detector {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R]
    (s m : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hD : Fintype.card D=m-s)
    (hR : Fintype.card R≤SquareWidthAnchors.expected (2*s+1) m)
    (t : Fin (2*s+1) → ℂ) (ht : Function.Injective t)
    (X : R → Fin (2*s+1) → ℂ) (Y Z : R → Option D → ℂ)
    (hdet : OddBorderConormal.FreeDetector t X Y Z)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  classical
  let A := Fin (2*s+1)
  let B := OddBorderRadial.Old s D
  let r := SquareWidthAnchors.expected (2*s+1) m
  let P := Fin (r-Fintype.card R)
  let R' := R ⊕ P
  let eb : Fin m ≃ B := Fintype.equivOfCardEq (by
    simp [B,OddBorderRadial.Old,hD]
    omega)
  let er : Fin r ≃ R' := Fintype.equivOfCardEq (by
    simp [R',P]
    omega)
  have e (i : A) : Fin (2*s) ≃ {j : A // j≠i} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      simp [A])
  have hborder0 := OddBorderWitness.odd_border s hs t ht e X Y Z hdet
  have hborder : BorderWitness (A:=A) (B:=B) (H:=Fin 2) (R:=R') (S:=A) :=
    EvenSquareGrowth.pad_border (P:=P) hborder0
  have hbase : GenericSquareGrowth.Spans A B R' :=
    GenericSquareGrowth.reindex (Equiv.refl A) eb.symm er.symm
      (GenericSquareGrowth.spans_of_bounded _ _ hb)
  have hfull := GenericSquareGrowth.grow_spans hbase hborder
  let eB : Fin (m+2) ≃ Axis B (Fin 2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,← Fintype.card_congr eb]
    simp)
  let eR : Fin (SquareWidthAnchors.expected (2*s+1) (m+2)) ≃ Pt R' A :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,hr,Fintype.card_sum,← Fintype.card_congr er]
      simp [r,A])
  exact GenericSquareGrowth.bounded_of_spans _ _
    (GenericSquareGrowth.reindex (Equiv.refl A) eB eR hfull)
end ResearchVerification.Friedland.OddSquareGrowth
end
section
namespace ResearchVerification.Friedland.OddBorderPairAssembly
open scoped BigOperators
open OddBorderConormal OddBorderFreeCoordinates
variable {I D R : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
def pairX (next : I ≃ I) (i : I) (j : I) : ℂ :=
  (if j=i then 1 else 0)+(if j=next i then 1 else 0)
def pairY (theta : I → ℂ) (r : I × D) : Option (D × Fin 2) → ℂ
  | none => 0
  | some (d,k) => if d=r.2 then if k=0 then 1 else theta r.1 else 0
omit [Fintype I] [DecidableEq I] in
theorem pair_eval (theta : I → ℂ) (r : I × D)
    (p : Option (D × Fin 2) → ℂ) :
    (∑ d, p d*pairY theta r d)=
      p (some (r.2,0))+theta r.1*p (some (r.2,1)) := by
  simp only [Fintype.sum_option,pairY,mul_zero,zero_add,Fintype.sum_prod_type]
  calc
    _ = ∑ d : D, if d=r.2 then
        p (some (d,0))+p (some (d,1))*theta r.1 else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d=r.2 <;> simp [hd,Fin.sum_univ_two]
    _ = _ := by simp [mul_comm]
theorem pair_first_eval (next : I ≃ I) (i : I) (f : I → ℂ) :
    (∑ j, pairX next i j*f j)=f i+f (next i) := by
  simp [pairX,add_mul,Finset.sum_add_distrib,ite_mul]
theorem ordinary_pairs_zero (next : I ≃ I) (hne : ∀ i, next i≠i)
    (t theta : I → ℂ) (ht : Function.Injective t) (hθ : Function.Injective theta)
    (p : I → Option (D × Fin 2) → ℂ)
    (h0 : ∀ r : I × D, (∑ i, pairX next r.1 i*(∑ d,p i d*pairY theta r d))=0)
    (h1 : ∀ r : I × D, (∑ i, t i*pairX next r.1 i*(∑ d,p i d*pairY theta r d))=0) :
    ∀ i d k, p i (some (d,k))=0 := by
  intro i d k
  let x : I → ℂ := fun j => p j (some (d,0))
  let y : I → ℂ := fun j => p j (some (d,1))
  have H0 (j : I) : (x j+theta j*y j)+(x (next j)+theta j*y (next j))=0 := by
    have H := h0 (j,d)
    simp_rw [pair_eval] at H
    rw [pair_first_eval] at H
    exact H
  have H1 (j : I) : t j*(x j+theta j*y j)+
      t (next j)*(x (next j)+theta j*y (next j))=0 := by
    have H := h1 (j,d)
    simp_rw [pair_eval] at H
    have he : (∑ i, t i*pairX next j i*(p i (some (d,0))+theta j*p i (some (d,1))))=
        ∑ i, pairX next j i*(t i*(p i (some (d,0))+theta j*p i (some (d,1)))) := by
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [he,pair_first_eval] at H
    exact H
  obtain ⟨hx,hy⟩ := cycle_pair_zero next hne t theta ht hθ x y H0 H1
  fin_cases k
  · exact congrFun hx i
  · exact congrFun hy i
def coupledPad (v : ℂ) : Option (D × Fin 2) → ℂ
  | none => v
  | some _ => 0
omit [DecidableEq D] in
theorem coupled_eval (p : Option (D × Fin 2) → ℂ) (v : ℂ) :
    (∑ d,p d*coupledPad v d)=p none*v := by
  simp [Fintype.sum_option,coupledPad]
theorem assemble (next : I ≃ I) (hne : ∀ i, next i≠i)
    (t theta : I → ℂ) (ht : Function.Injective t)
    (ht2 : Function.Injective (fun i => t i^2)) (hθ : Function.Injective theta)
    (W : R → I → ℂ)
    (hstar : ∀ p q : I → ℂ, (∀ i,p i=t i^3*q i) →
      (∀ r, (∑ i,W r i*p i)=0) →
      (∀ r, (∑ i,t i*W r i*p i)=0) →
      (∀ r, (∑ i,W r i*q i)=0) →
      (∀ r, (∑ i,t i^2*W r i*q i)=0) → p=0 ∧ q=0) :
    FreeDetector (D:=D × Fin 2) t
      (fun r : (I × D) ⊕ R => r.elim (fun p => pairX next p.1) W)
      (fun r : (I × D) ⊕ R => r.elim (pairY theta) (fun _ => coupledPad 1))
      (fun r : (I × D) ⊕ R => r.elim (pairY theta) (fun _ => coupledPad 1)) := by
  intro p q hrel hp0 hp1 hq0 hq1
  have hp := ordinary_pairs_zero next hne t theta ht hθ p
    (fun r => hp0 (.inl r)) (fun r => hp1 (.inl r))
  have hq := ordinary_pairs_zero next hne (fun i => t i^2) theta ht2 hθ q
    (fun r => hq0 (.inl r)) (fun r => hq1 (.inl r))
  obtain ⟨hp',hq'⟩ := hstar (fun i => p i none) (fun i => q i none) hrel
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hp0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hp1 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hq0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hq1 (.inr r))
  constructor
  · funext i d
    cases d with
    | none => exact congrFun hp' i
    | some d => exact hp i d.1 d.2
  · funext i d
    cases d with
    | none => exact congrFun hq' i
    | some d => exact hq i d.1 d.2
end ResearchVerification.Friedland.OddBorderPairAssembly
end
section
namespace ResearchVerification.Friedland.OddBorderCoupledAssembly
open scoped BigOperators
open OddBorderFreeCoordinates
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
def groupX (e : I → G × Fin 4) (g : G) (i : I) : ℂ :=
  if (e i).1=g then 1 else 0
def push (e : I → G × Fin 4) (f : I → ℂ) (g : G) (k : Fin 4) : ℂ :=
  ∑ i, if e i=(g,k) then f i else 0
omit [DecidableEq I] [Fintype G] in
theorem moment_push (e : I → G × Fin 4) (f : I → ℂ)
    (g : G) (w : Fin 4 → ℂ) :
    (∑ k, w k*push e f g k)=
      ∑ i, groupX e g i*(w (e i).2*f i) := by
  simp only [push,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hg : (e i).1=g
  · have H (k : Fin 4) : (e i)=(g,k) ↔ (e i).2=k := by
      constructor
      · exact fun h => congrArg Prod.snd h
      · intro h
        exact Prod.ext hg h
    simp [H,groupX,hg,mul_ite]
  · have H (k : Fin 4) : e i≠(g,k) := fun h => hg (congrArg Prod.fst h)
    simp [H,groupX,hg]
omit [Fintype G] in
theorem push_eq (e : I → G × Fin 4) (he : Function.Injective e)
    (f : I → ℂ) (i : I) : push e f (e i).1 (e i).2=f i := by
  simp [push,Prod.mk.eta,he.eq_iff]
omit [Fintype G] in
theorem grouped_star_zero (e : I → G × Fin 4) (he : Function.Injective e)
    (T : G → Fin 4 → ℝ) (hpos : ∀ g k, 0<T g k)
    (hinj : ∀ g, Function.Injective (T g))
    (p q : I → ℂ)
    (hrel : ∀ i, p i=((T (e i).1 (e i).2:ℂ)^3)*q i)
    (h0 : ∀ g, (∑ i,groupX e g i*p i)=0)
    (h1 : ∀ g, (∑ i,(T (e i).1 (e i).2:ℂ)*groupX e g i*p i)=0)
    (h2 : ∀ g, (∑ i,groupX e g i*q i)=0)
    (h3 : ∀ g, (∑ i,(T (e i).1 (e i).2:ℂ)^2*groupX e g i*q i)=0) :
    p=0 ∧ q=0 := by
  have hpush (g : G) : push e q g=0 := by
    apply four_moments_zero (T g) (push e q g) (hpos g) (hinj g)
    · have H := moment_push e q g (fun _ => 1)
      simp only [one_mul] at H
      exact H.trans (h2 g)
    · rw [moment_push]
      calc
        _ = ∑ i,(T (e i).1 (e i).2:ℂ)^2*groupX e g i*q i := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hh : (e i).1=g <;> simp [groupX,hh]
        _ = 0 := h3 g
    · rw [moment_push]
      calc
        _ = ∑ i,groupX e g i*p i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hrel]
          by_cases hh : (e i).1=g <;> simp [groupX,hh]
        _ = 0 := h0 g
    · rw [moment_push]
      calc
        _ = ∑ i,(T (e i).1 (e i).2:ℂ)*groupX e g i*p i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hrel]
          by_cases hh : (e i).1=g
          · simp only [groupX,hh,if_true,mul_one,one_mul]
            ring
          · simp [groupX,hh]
        _ = 0 := h1 g
  have hq : q=0 := by
    funext i
    rw [← push_eq e he q i,hpush]
    rfl
  refine ⟨?_,hq⟩
  funext i
  rw [hrel,hq]
  simp
end ResearchVerification.Friedland.OddBorderCoupledAssembly
end
section
namespace ResearchVerification.Friedland.OddEvenOrdinaryGrowth
open scoped BigOperators Nat
open OddBorderCoupledAssembly OddBorderPairAssembly
theorem width_step (s m n : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hn : m-s=2*n)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  classical
  let a := 2*s+1
  let g := a ⌈/⌉ 4
  let I := Fin a
  let G := Fin g
  let D := Fin n
  have ha : 1<a := by dsimp [a]; omega
  have hcap : a≤4*g :=
    (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mp le_rfl
  let _ : NeZero a := ⟨by omega⟩
  let next : I ≃ I := Equiv.addRight (1:I)
  have hnext (i : I) : next i≠i := by
    intro h
    change i+1=i at h
    have he : (1:I)=0 := add_left_cancel (h.trans (add_zero i).symm)
    have H := congrArg Fin.val he
    have h1 : (1:I).val=1 := by
      change 1%a=1
      exact Nat.mod_eq_of_lt ha
    rw [h1] at H
    simp at H
  let e : I → G × Fin 4 := fun i =>
    (⟨i.val/4,by have hi := i.isLt; omega⟩,⟨i.val%4,Nat.mod_lt _ (by decide)⟩)
  have he : Function.Injective e := by
    intro i j h
    have h1 := congrArg (fun q : G × Fin 4 => q.1.val) h
    have h2 := congrArg (fun q : G × Fin 4 => q.2.val) h
    change i.val/4=j.val/4 at h1
    change i.val%4=j.val%4 at h2
    apply Fin.ext
    omega
  let t : I → ℂ := fun i => ((i.val+1:ℕ):ℂ)
  let T : G → Fin 4 → ℝ := fun k j => ((4*k.val+j.val+1:ℕ):ℝ)
  have ht : Function.Injective t := by
    intro i j h
    apply Fin.ext
    have H : i.val+1=j.val+1 := by
      dsimp [t] at h
      exact_mod_cast h
    omega
  have ht2 : Function.Injective (fun i => t i^2) := by
    intro i j h
    have H : (i.val+1)^2=(j.val+1)^2 := by
      dsimp [t] at h
      exact_mod_cast h
    apply Fin.ext
    by_contra hh
    rcases lt_or_gt_of_ne hh with hlt|hlt
    · have hlt' : (i.val+1)^2<(j.val+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
    · have hlt' : (j.val+1)^2<(i.val+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
  have hTpos (k : G) (j : Fin 4) : 0<T k j := by
    dsimp [T]
    positivity
  have hTinj (k : G) : Function.Injective (T k) := by
    intro i j h
    apply Fin.ext
    have H : 4*k.val+i.val+1=4*k.val+j.val+1 := by
      dsimp [T] at h
      exact_mod_cast h
    omega
  have htT (i : I) : (T (e i).1 (e i).2:ℂ)=t i := by
    dsimp [T,e,t]
    have H : 4*(i.val/4)+i.val%4+1=i.val+1 := by omega
    exact_mod_cast H
  let W : G → I → ℂ := groupX e
  have hstar (p q : I → ℂ) (hrel : ∀ i,p i=t i^3*q i)
      (h0 : ∀ k, (∑ i,W k i*p i)=0)
      (h1 : ∀ k, (∑ i,t i*W k i*p i)=0)
      (h2 : ∀ k, (∑ i,W k i*q i)=0)
      (h3 : ∀ k, (∑ i,t i^2*W k i*q i)=0) : p=0 ∧ q=0 := by
    apply grouped_star_zero e he T hTpos hTinj p q
    · simpa only [htT] using hrel
    · exact h0
    · simpa only [htT] using h1
    · exact h2
    · simpa only [htT] using h3
  have hdet := assemble (D:=D) next hnext t t ht ht2 ht W hstar
  let R := (I × D) ⊕ G
  have hR : Fintype.card R≤SquareWidthAnchors.expected a m := by
    have H := OddSquareGrowth.odd_budget s m hs hm
    rw [hn] at H
    have H' := OddSquareGrowth.even_ordinary_budget s n
    change a*n+g=(a*(2*(2*n)+1)) ⌈/⌉ 4 at H'
    rw [← H'] at H
    simpa [R,I,D,G] using H
  have hD : Fintype.card (D × Fin 2)=m-s := by simp [D,hn,Nat.mul_comm]
  exact OddSquareGrowth.odd_width_step_of_detector s m hs hm hD hR t ht
    _ _ _ hdet hr hb
end ResearchVerification.Friedland.OddEvenOrdinaryGrowth
end
section
namespace ResearchVerification.Friedland.FiveSliceBorderGadget
def xs : Fin 4 → Fin 5 → ℤ :=
  ![![47,51,76,95,3], ![14,83,95,25,31], ![87,42,27,83,25], ![41,65,55,8,2]]
def ys : Fin 4 → Fin 2 → ℤ :=
  ![![87,76], ![84,54], ![82,33], ![45,79]]
def zs : Fin 4 → Fin 2 → ℤ :=
  ![![12,30], ![12,45], ![98,13], ![38,40]]
def slope (i : Fin 5) : ℤ := i.val+1
def gadget : Matrix (Fin 16) (Fin 15) ℤ := fun r c =>
  let j : Fin 4 := ⟨r.val/4,by omega⟩
  let i : Fin 5 := ⟨c.val%5,by omega⟩
  let t := slope i
  let x := xs j i
  let k := c.val/5
  match r.val%4 with
  | 0 => if k=0 then x*zs j 0*t^3 else if k=1 then x*zs j 1 else 0
  | 1 => if k=0 then x*zs j 0*t^4 else if k=1 then x*zs j 1*t else 0
  | 2 => if k=0 then x*ys j 0 else if k=2 then x*ys j 1 else 0
  | _ => if k=0 then x*ys j 0*t^2 else if k=2 then x*ys j 1*t^2 else 0
def leftInverseData : Array ℤ := #[
  0, 16, 100, 99, 100, 53, 9, 34, 38, 34, 58, 46, 57, 2, 64, 22,
  0, 19, 1, 37, 94, 20, 43, 81, 71, 53, 1, 85, 98, 75, 38, 53,
  0, 19, 50, 65, 89, 58, 67, 14, 90, 53, 1, 11, 60, 81, 91, 60,
  0, 15, 98, 54, 68, 80, 44, 25, 35, 95, 1, 74, 61, 5, 35, 7,
  0, 51, 92, 49, 38, 92, 67, 23, 29, 20, 57, 18, 44, 63, 13, 70,
  0, 39, 18, 70, 98, 54, 87, 57, 47, 14, 13, 16, 77, 76, 29, 80,
  0, 35, 54, 64, 27, 21, 43, 40, 92, 83, 50, 58, 95, 20, 36, 87,
  0, 65, 84, 4, 25, 50, 80, 99, 96, 25, 60, 35, 27, 10, 69, 10,
  0, 52, 45, 28, 100, 50, 69, 52, 47, 16, 81, 88, 9, 16, 12, 40,
  0, 72, 10, 79, 99, 62, 91, 54, 2, 96, 57, 44, 81, 25, 68, 77,
  0, 83, 17, 0, 76, 96, 65, 54, 54, 88, 60, 59, 58, 19, 56, 65,
  0, 65, 50, 86, 23, 21, 34, 60, 73, 75, 10, 38, 85, 11, 46, 57,
  0, 4, 50, 56, 69, 98, 76, 15, 14, 59, 85, 77, 81, 79, 98, 47,
  0, 99, 56, 8, 77, 53, 32, 10, 44, 21, 35, 78, 9, 59, 35, 67,
  0, 7, 25, 31, 0, 59, 71, 13, 44, 78, 84, 55, 27, 66, 40, 69
]
def leftInverse : Matrix (Fin 15) (Fin 16) ℤ :=
  fun i j => leftInverseData[i.val*16+j.val]?.getD 0
def quotientData : Array ℤ := #[
  24806, 108748, 331392, 1219188, 862471, 2942, 10246, 13905, 7346, 5835, 13074, 36518, 88108, 151908, 30878,
  24151, 169386, 516255, 1794527, 1256928, 5174, 12872, 15640, 8367, 4220, 7635, 39394, 87225, 102741, 55864,
  23802, 158577, 513940, 1857388, 1320983, 5073, 14931, 19884, 10163, 6830, 9857, 34801, 74145, 93185, 15436,
  25344, 142373, 450156, 2440035, 1832054, 3660, 11930, 16820, 10705, 8240, 9371, 25719, 57161, 107759, 29805,
  19858, 114725, 403227, 951390, 697374, 3809, 14504, 22129, 12381, 7805, 10454, 34775, 73992, 84881, 20513,
  17259, 136855, 452745, 913348, 629606, 4660, 15100, 20599, 10207, 5995, 8510, 44215, 101140, 110189, 35599,
  32441, 167730, 486525, 2514742, 1687806, 4615, 8482, 10741, 10271, 3765, 11809, 44298, 96777, 121648, 36732,
  25073, 120185, 350367, 1343028, 904054, 3331, 8591, 13645, 12149, 4860, 9686, 33247, 66330, 51068, 50899,
  23495, 100361, 303390, 955203, 650601, 2773, 10454, 15675, 10628, 5545, 9959, 33004, 67965, 91745, 44587,
  25652, 167798, 553173, 2478428, 1752769, 4828, 14849, 21345, 16689, 7684, 11754, 48448, 107274, 132609, 40933,
  26614, 162345, 534135, 2537969, 1855937, 5072, 16140, 24638, 19254, 9760, 8755, 33250, 61748, 47718, 38659,
  26283, 154748, 471177, 2337950, 1511026, 4398, 8333, 11648, 12922, 3610, 10181, 43433, 103431, 137978, 40534,
  28373, 154196, 509085, 1639984, 1297274, 4513, 16787, 23226, 9515, 9110, 13685, 36484, 71676, 112883, 29158,
  20230, 106363, 373746, 1157386, 709644, 4025, 13501, 21117, 16537, 5885, 9061, 26739, 47465, 57440, 24141,
  26925, 140853, 445059, 2073521, 1530384, 3342, 9750, 13833, 8144, 5785, 10056, 31414, 60478, 74274, 23048
]
def quotientMatrix : Matrix (Fin 15) (Fin 15) ℤ :=
  fun i j => quotientData[i.val*15+j.val]?.getD 0
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_integer_product (i j : Fin 15) :
    (leftInverse * gadget) i j = (if i=j then 1 else 0)+101*quotientMatrix i j := by
  have h : ∀ i j : Fin 15,
      (leftInverse * gadget) i j = (if i=j then 1 else 0)+101*quotientMatrix i j := by
    decide +kernel
  exact h i j
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_left_inverse_mod :
    leftInverse.map (Int.castRingHom (ZMod 101)) *
      gadget.map (Int.castRingHom (ZMod 101)) = 1 := by
  rw [← Matrix.map_mul]
  ext i j
  rw [Matrix.map_apply,exact_integer_product,map_add,map_mul]
  have hz : (Int.castRingHom (ZMod 101)) (101 : ℤ)=0 := by decide
  rw [hz,zero_mul,add_zero]
  by_cases h : i=j <;> simp [h,Matrix.one_apply]
set_option maxRecDepth 4096 in
theorem transpose_surjective :
    Function.Surjective (gadget.map (Int.castRingHom ℂ)).transpose.mulVec := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have h : gadget.transpose.map (Int.castRingHom (ZMod 101)) *
      leftInverse.transpose.map (Int.castRingHom (ZMod 101)) = 1 := by
    change (gadget.map (Int.castRingHom (ZMod 101))).transpose *
      (leftInverse.map (Int.castRingHom (ZMod 101))).transpose = 1
    have H := congrArg Matrix.transpose exact_left_inverse_mod
    rw [Matrix.transpose_mul,Matrix.transpose_one] at H
    exact H
  exact GroupedCollisionGlue.modular_right_inverse_lift 101 gadget.transpose leftInverse.transpose h
theorem injective : Function.Injective (gadget.map (Int.castRingHom ℂ)).mulVec := by
  let M := gadget.map (Int.castRingHom ℂ)
  obtain ⟨A,hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp transpose_surjective
  have hL : A.transpose*M=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using
      congrArg Matrix.transpose hA
  intro f g h
  change M.mulVec f=M.mulVec g at h
  have H := congrArg A.transpose.mulVec h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL] at H
  simpa using H
end ResearchVerification.Friedland.FiveSliceBorderGadget
end
section
namespace ResearchVerification.Friedland.OddBorderFive
open FiveSliceBorderGadget
open scoped BigOperators
def X (j : Fin 4) (i : Fin 5) : ℂ := (xs j i : ℂ)
def Y (j : Fin 4) (k : Fin 2) : ℂ := (ys j k : ℂ)
def Z (j : Fin 4) (k : Fin 2) : ℂ := (zs j k : ℂ)
def T (i : Fin 5) : ℂ := (slope i : ℂ)
def rowEntry (j h : Fin 4) (k : Fin 3) (i : Fin 5) : ℂ :=
  ![![X j i*Z j 0*T i^3, X j i*Z j 1, 0],
    ![X j i*Z j 0*T i^4, X j i*Z j 1*T i, 0],
    ![X j i*Y j 0, 0, X j i*Y j 1],
    ![X j i*Y j 0*T i^2, 0, X j i*Y j 1*T i^2]] h k
theorem entry_eq (j h : Fin 4) (k : Fin 3) (i : Fin 5) :
    (gadget.map (Int.castRingHom ℂ)) (finProdFinEquiv (j,h))
      (finProdFinEquiv (k,i)) = rowEntry j h k i := by
  have hj := j.isLt
  have hh := h.isLt
  have hk := k.isLt
  have hi := i.isLt
  have hr₁ : (finProdFinEquiv (j,h)).val/4=j.val := by
    change (h.val+4*j.val)/4=j.val
    omega
  have hr₂ : (finProdFinEquiv (j,h)).val%4=h.val := by
    change (h.val+4*j.val)%4=h.val
    omega
  have hc₁ : (finProdFinEquiv (k,i)).val/5=k.val := by
    change (i.val+5*k.val)/5=k.val
    omega
  have hc₂ : (finProdFinEquiv (k,i)).val%5=i.val := by
    change (i.val+5*k.val)%5=i.val
    omega
  simp only [Matrix.map_apply,gadget,hr₁,hr₂,hc₁,hc₂]
  fin_cases h <;> fin_cases k <;>
    simp [rowEntry,X,Y,Z,T]
theorem five_mixed_zero (p q v w : Fin 5 → ℂ)
    (hrel : ∀ i, p i=T i^3*q i)
    (h0 : ∀ j : Fin 4, (∑ i, X j i*(Z j 0*p i+Z j 1*v i))=0)
    (h1 : ∀ j : Fin 4, (∑ i, T i*X j i*(Z j 0*p i+Z j 1*v i))=0)
    (h2 : ∀ j : Fin 4, (∑ i, X j i*(Y j 0*q i+Y j 1*w i))=0)
    (h3 : ∀ j : Fin 4, (∑ i, T i^2*X j i*(Y j 0*q i+Y j 1*w i))=0) :
    p=0 ∧ q=0 ∧ v=0 ∧ w=0 := by
  let f : Fin 3 → Fin 5 → ℂ := ![q,v,w]
  let g : Fin 15 → ℂ := fun c => f ((finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).symm c).1 ((finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).symm c).2
  have hg : (gadget.map (Int.castRingHom ℂ)).mulVec g=0 := by
    funext r
    obtain ⟨⟨j,h⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).surjective r
    unfold Matrix.mulVec dotProduct
    rw [← (finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).sum_comp]
    simp only [entry_eq,g,Equiv.symm_apply_apply,Fintype.sum_prod_type,Fin.sum_univ_three]
    fin_cases h
    · have hh := h0 j
      simp_rw [hrel] at hh
      simp [rowEntry,f,← Finset.sum_add_distrib]
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · have hh := h1 j
      simp_rw [hrel] at hh
      simp [rowEntry,f,← Finset.sum_add_distrib]
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [rowEntry,f,← Finset.sum_add_distrib]
      convert h2 j using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [rowEntry,f,← Finset.sum_add_distrib]
      convert h3 j using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
  have hg0 : g=0 := injective (by simpa using hg)
  have hf : ∀ k i, f k i=0 := by
    intro k i
    have H := congrFun hg0 (finProdFinEquiv (k,i))
    simpa [g] using H
  have hq : q=0 := funext fun i => hf 0 i
  refine ⟨?_,hq,funext fun i => hf 1 i,funext fun i => hf 2 i⟩
  funext i
  rw [hrel,hq]
  simp
end ResearchVerification.Friedland.OddBorderFive
end
section
namespace ResearchVerification.Friedland.OddBorderMixedAssembly
open scoped BigOperators
open OddBorderConormal OddBorderPairAssembly OddBorderFreeCoordinates
variable {I D R : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
def MixedDetector (t : I → ℂ) (X : R → I → ℂ) (Y Z : R → Fin 2 → ℂ) : Prop :=
  ∀ p q v w : I → ℂ, (∀ i,p i=t i^3*q i) →
    (∀ r, (∑ i,X r i*(Z r 0*p i+Z r 1*v i))=0) →
    (∀ r, (∑ i,t i*X r i*(Z r 0*p i+Z r 1*v i))=0) →
    (∀ r, (∑ i,X r i*(Y r 0*q i+Y r 1*w i))=0) →
    (∀ r, (∑ i,t i^2*X r i*(Y r 0*q i+Y r 1*w i))=0) →
    p=0 ∧ q=0 ∧ v=0 ∧ w=0
theorem five_detector : MixedDetector OddBorderFive.T
    OddBorderFive.X OddBorderFive.Y OddBorderFive.Z :=
  OddBorderFive.five_mixed_zero
abbrev Ordinary (D : Type) := (D × Fin 2) ⊕ Unit
def liftPair (v : Option (D × Fin 2) → ℂ) : Option (Ordinary D) → ℂ
  | none => 0
  | some (.inl d) => v (some d)
  | some (.inr _) => 0
def liftMixed (v : Fin 2 → ℂ) : Option (Ordinary D) → ℂ
  | none => v 0
  | some (.inl _) => 0
  | some (.inr _) => v 1
def restrictPair (p : Option (Ordinary D) → ℂ) : Option (D × Fin 2) → ℂ
  | none => 0
  | some d => p (some (.inl d))
omit [DecidableEq D] in
theorem eval_liftPair (p : Option (Ordinary D) → ℂ)
    (v : Option (D × Fin 2) → ℂ) :
    (∑ d,p d*liftPair v d)=∑ d,restrictPair p d*v d := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,liftPair,restrictPair]
omit [DecidableEq D] in
theorem eval_liftMixed (p : Option (Ordinary D) → ℂ) (v : Fin 2 → ℂ) :
    (∑ d,p d*liftMixed v d)=v 0*p none+v 1*p (some (.inr ())) := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,liftMixed,mul_comm]
theorem mixed_assemble (next : I ≃ I) (hne : ∀ i,next i≠i)
    (t theta : I → ℂ) (ht : Function.Injective t)
    (ht2 : Function.Injective (fun i => t i^2)) (hθ : Function.Injective theta)
    (X : R → I → ℂ) (Y Z : R → Fin 2 → ℂ)
    (hdet : MixedDetector t X Y Z) :
    FreeDetector (D:=Ordinary D) t
      (fun r : (I × D) ⊕ R => r.elim (fun u => pairX next u.1) X)
      (fun r : (I × D) ⊕ R => r.elim (fun u => liftPair (pairY theta u)) (fun r => liftMixed (Y r)))
      (fun r : (I × D) ⊕ R => r.elim (fun u => liftPair (pairY theta u)) (fun r => liftMixed (Z r))) := by
  intro p q hrel hp0 hp1 hq0 hq1
  have hp := ordinary_pairs_zero next hne t theta ht hθ
    (fun i => restrictPair (p i))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hp0 (.inl r))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hp1 (.inl r))
  have hq := ordinary_pairs_zero next hne (fun i => t i^2) theta ht2 hθ
    (fun i => restrictPair (q i))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hq0 (.inl r))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hq1 (.inl r))
  obtain ⟨hp',hq',hv',hw'⟩ := hdet
    (fun i => p i none) (fun i => q i none)
    (fun i => p i (some (.inr ()))) (fun i => q i (some (.inr ()))) hrel
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hp0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hp1 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hq0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hq1 (.inr r))
  constructor
  · funext i d
    cases d with
    | none => exact congrFun hp' i
    | some d =>
      cases d with
      | inl d => exact hp i d.1 d.2
      | inr d =>
        cases d
        exact congrFun hv' i
  · funext i d
    cases d with
    | none => exact congrFun hq' i
    | some d =>
      cases d with
      | inl d => exact hq i d.1 d.2
      | inr d =>
        cases d
        exact congrFun hw' i
end ResearchVerification.Friedland.OddBorderMixedAssembly
end
section
namespace ResearchVerification.Friedland.OddBorderSmallMixed
open scoped BigOperators
open OddBorderMixedAssembly OddBorderFreeCoordinates EvenBorderConormal
def mixedX (n : ℕ) (r : Fin 3) (i : Fin n) : ℂ :=
  if r=0 then 1 else if i.val/2=r.val-1 then 1 else 0
def mixedY (r : Fin 3) (j : Fin 2) : ℂ :=
  if r=0 then if j=0 then 1 else 0 else if j=1 then 1 else 0
theorem four_detector (t : Fin 4 → ℝ) (hpos : ∀ i,0<t i)
    (hinj : Function.Injective t) :
    MixedDetector (fun i => (t i:ℂ)) (mixedX 4) mixedY mixedY := by
  intro p q v w hrel hp0 hp1 hq0 hq1
  have H0 := hp0 0
  have H1 := hp1 0
  have H2 := hq0 0
  have H3 := hq1 0
  simp [mixedX,mixedY] at H0 H1 H2 H3
  obtain ⟨hp,hq⟩ := four_coupled_zero t p q hpos hinj hrel H0 H1 H2 H3
  have ht (i j : Fin 4) (hne : i≠j) : (t i:ℂ)≠(t j:ℂ) := by
    intro he
    exact hne (hinj (by exact_mod_cast he))
  have ht2 (i j : Fin 4) (hne : i≠j) : (t i:ℂ)^2≠(t j:ℂ)^2 := by
    intro he
    have H : (t i)^2=(t j)^2 := by exact_mod_cast he
    have hh : (t i-t j)*(t i+t j)=0 := by nlinarith [H]
    have hplus : t i+t j≠0 := by linarith [hpos i,hpos j]
    have h : t i=t j := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hplus)
    exact hne (hinj h)
  have hv01 : v 0=0 ∧ v 1=0 := by
    have H := hp0 1
    have H' := hp1 1
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht 0 1 (by decide)) H H'
  have hv23 : v 2=0 ∧ v 3=0 := by
    have H := hp0 2
    have H' := hp1 2
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht 2 3 (by decide)) H H'
  have hw01 : w 0=0 ∧ w 1=0 := by
    have H := hq0 1
    have H' := hq1 1
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht2 0 1 (by decide)) H H'
  have hw23 : w 2=0 ∧ w 3=0 := by
    have H := hq0 2
    have H' := hq1 2
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht2 2 3 (by decide)) H H'
  refine ⟨hp,hq,?_,?_⟩
  · funext i
    fin_cases i
    · exact hv01.1
    · exact hv01.2
    · exact hv23.1
    · exact hv23.2
  · funext i
    fin_cases i
    · exact hw01.1
    · exact hw01.2
    · exact hw23.1
    · exact hw23.2
theorem three_detector (t : Fin 3 → ℝ) (hpos : ∀ i,0<t i)
    (hinj : Function.Injective t) :
    MixedDetector (fun i => (t i:ℂ)) (mixedX 3) mixedY mixedY := by
  intro p q v w hrel hp0 hp1 hq0 hq1
  let T : Fin 4 → ℝ := ![t 0,t 1,t 2,t 0+t 1+t 2+1]
  let P : Fin 4 → ℂ := ![p 0,p 1,p 2,0]
  let Q : Fin 4 → ℂ := ![q 0,q 1,q 2,0]
  let V : Fin 4 → ℂ := ![v 0,v 1,v 2,0]
  let W : Fin 4 → ℂ := ![w 0,w 1,w 2,0]
  have ht : ∀ i,0<T i := by
    intro i
    fin_cases i
    · exact hpos 0
    · exact hpos 1
    · exact hpos 2
    · change 0<t 0+t 1+t 2+1
      linarith [hpos 0,hpos 1,hpos 2]
  have htinj : Function.Injective T := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [T] at h ⊢
    all_goals first
      | have H := hinj h; omega
      | linarith [hpos 0,hpos 1,hpos 2]
  have Hrel (i : Fin 4) : P i=(T i:ℂ)^3*Q i := by
    fin_cases i
    · exact hrel 0
    · exact hrel 1
    · exact hrel 2
    · simp [P,Q]
  have H0 (r : Fin 3) :
      (∑ i,mixedX 4 r i*(mixedY r 0*P i+mixedY r 1*V i))=0 := by
    have h := hp0 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,P,V] using h
  have H1 (r : Fin 3) :
      (∑ i,(T i:ℂ)*mixedX 4 r i*(mixedY r 0*P i+mixedY r 1*V i))=0 := by
    have h := hp1 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,T,P,V] using h
  have H2 (r : Fin 3) :
      (∑ i,mixedX 4 r i*(mixedY r 0*Q i+mixedY r 1*W i))=0 := by
    have h := hq0 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,Q,W] using h
  have H3 (r : Fin 3) :
      (∑ i,(T i:ℂ)^2* mixedX 4 r i*(mixedY r 0*Q i+mixedY r 1*W i))=0 := by
    have h := hq1 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,T,Q,W] using h
  obtain ⟨HP,HQ,HV,HW⟩ := four_detector T ht htinj P Q V W Hrel H0 H1 H2 H3
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    fin_cases i
    · exact congrFun HP 0
    · exact congrFun HP 1
    · exact congrFun HP 2
  · funext i
    fin_cases i
    · exact congrFun HQ 0
    · exact congrFun HQ 1
    · exact congrFun HQ 2
  · funext i
    fin_cases i
    · exact congrFun HV 0
    · exact congrFun HV 1
    · exact congrFun HV 2
  · funext i
    fin_cases i
    · exact congrFun HW 0
    · exact congrFun HW 1
    · exact congrFun HW 2
end ResearchVerification.Friedland.OddBorderSmallMixed
end
section
namespace ResearchVerification.Friedland.OddMixedBlocks
open scoped BigOperators
open OddBorderMixedAssembly
section Sum
variable {I J R S : Type} [Fintype I] [Fintype J]
def sumX (X : R → I → ℂ) (X' : S → J → ℂ) : R ⊕ S → I ⊕ J → ℂ
  | .inl r,.inl i => X r i
  | .inr r,.inr i => X' r i
  | _,_ => 0
theorem sum_detector (t : I → ℂ) (t' : J → ℂ)
    (X : R → I → ℂ) (Y Z : R → Fin 2 → ℂ)
    (X' : S → J → ℂ) (Y' Z' : S → Fin 2 → ℂ)
    (h : MixedDetector t X Y Z) (h' : MixedDetector t' X' Y' Z') :
    MixedDetector (Sum.elim t t') (sumX X X') (Sum.elim Y Y') (Sum.elim Z Z') := by
  intro p q v w hrel h0 h1 h2 h3
  obtain ⟨hp,hq,hv,hw⟩ := h
    (fun i => p (.inl i)) (fun i => q (.inl i))
    (fun i => v (.inl i)) (fun i => w (.inl i))
    (fun i => hrel (.inl i))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h0 (.inl r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h1 (.inl r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h2 (.inl r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h3 (.inl r))
  obtain ⟨hp',hq',hv',hw'⟩ := h'
    (fun i => p (.inr i)) (fun i => q (.inr i))
    (fun i => v (.inr i)) (fun i => w (.inr i))
    (fun i => hrel (.inr i))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h0 (.inr r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h1 (.inr r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h2 (.inr r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h3 (.inr r))
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    cases i with
    | inl i => exact congrFun hp i
    | inr i => exact congrFun hp' i
  · funext i
    cases i with
    | inl i => exact congrFun hq i
    | inr i => exact congrFun hq' i
  · funext i
    cases i with
    | inl i => exact congrFun hv i
    | inr i => exact congrFun hv' i
  · funext i
    cases i with
    | inl i => exact congrFun hw i
    | inr i => exact congrFun hw' i
end Sum
section Product
variable {G I R : Type} [Fintype G] [DecidableEq G] [Fintype I]
def prodX (X : G → R → I → ℂ) (r : G × R) (i : G × I) : ℂ :=
  if i.1=r.1 then X r.1 r.2 i.2 else 0
def prodY (Y : G → R → Fin 2 → ℂ) (r : G × R) : Fin 2 → ℂ := Y r.1 r.2
def prodT (t : G → I → ℂ) (i : G × I) : ℂ := t i.1 i.2
theorem weighted_prod (X : G → R → I → ℂ) (g : G) (r : R)
    (u v : G × I → ℂ) :
    (∑ i, u i*prodX X (g,r) i*v i)=∑ i, u (g,i)*X g r i*v (g,i) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ h : G, if h=g then ∑ i : I,u (g,i)*X g r i*v (g,i) else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h=g
      · subst h
        simp [prodX]
      · simp [prodX,hh]
    _ = _ := by simp
theorem product_detector (t : G → I → ℂ)
    (X : G → R → I → ℂ) (Y Z : G → R → Fin 2 → ℂ)
    (h : ∀ g, MixedDetector (t g) (X g) (Y g) (Z g)) :
    MixedDetector (prodT t) (prodX X) (prodY Y) (prodY Z) := by
  intro p q v w hrel h0 h1 h2 h3
  have hall (g : G) :
      (∀ i, p (g,i)=0) ∧ (∀ i,q (g,i)=0) ∧
      (∀ i,v (g,i)=0) ∧ (∀ i,w (g,i)=0) := by
    obtain ⟨hp,hq,hv,hw⟩ := h g
      (fun i => p (g,i)) (fun i => q (g,i))
      (fun i => v (g,i)) (fun i => w (g,i))
      (fun i => hrel (g,i))
      (fun r => by
        have H := weighted_prod X g r (fun _ => 1)
          (fun i => prodY Z (g,r) 0*p i+prodY Z (g,r) 1*v i)
        simp only [one_mul,prodY] at H
        exact H.symm.trans (h0 (g,r)))
      (fun r => by
        have H := weighted_prod X g r (prodT t)
          (fun i => prodY Z (g,r) 0*p i+prodY Z (g,r) 1*v i)
        exact H.symm.trans (h1 (g,r)))
      (fun r => by
        have H := weighted_prod X g r (fun _ => 1)
          (fun i => prodY Y (g,r) 0*q i+prodY Y (g,r) 1*w i)
        simp only [one_mul,prodY] at H
        exact H.symm.trans (h2 (g,r)))
      (fun r => by
        have H := weighted_prod X g r (fun i => (prodT t i)^2)
          (fun i => prodY Y (g,r) 0*q i+prodY Y (g,r) 1*w i)
        exact H.symm.trans (h3 (g,r)))
    exact ⟨fun i => congrFun hp i,fun i => congrFun hq i,
      fun i => congrFun hv i,fun i => congrFun hw i⟩
  exact ⟨funext fun i => (hall i.1).1 i.2,
    funext fun i => (hall i.1).2.1 i.2,
    funext fun i => (hall i.1).2.2.1 i.2,
    funext fun i => (hall i.1).2.2.2 i.2⟩
end Product
end ResearchVerification.Friedland.OddMixedBlocks
end
section
namespace ResearchVerification.Friedland.OddMixedGrowth
open scoped BigOperators Nat
open OddBorderMixedAssembly OddMixedBlocks
theorem reindex_detector {I J R : Type} [Fintype I] [Fintype J]
    (e : J ≃ I) (t : I → ℂ) (X : R → I → ℂ)
    (Y Z : R → Fin 2 → ℂ) (h : MixedDetector t X Y Z) :
    MixedDetector (fun i => t (e i)) (fun r i => X r (e i)) Y Z := by
  intro p q v w hrel h0 h1 h2 h3
  obtain ⟨hp,hq,hv,hw⟩ := h
    (fun i => p (e.symm i)) (fun i => q (e.symm i))
    (fun i => v (e.symm i)) (fun i => w (e.symm i))
    (fun i => by simpa using hrel (e.symm i))
    (fun r => by
      have H := e.sum_comp (fun i => X r i*(Z r 0*p (e.symm i)+Z r 1*v (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h0 r))
    (fun r => by
      have H := e.sum_comp (fun i => t i*X r i*(Z r 0*p (e.symm i)+Z r 1*v (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h1 r))
    (fun r => by
      have H := e.sum_comp (fun i => X r i*(Y r 0*q (e.symm i)+Y r 1*w (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h2 r))
    (fun r => by
      have H := e.sum_comp (fun i => t i^2*X r i*(Y r 0*q (e.symm i)+Y r 1*w (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h3 r))
  exact ⟨funext fun i => by simpa using congrFun hp (e i),
    funext fun i => by simpa using congrFun hq (e i),
    funext fun i => by simpa using congrFun hv (e i),
    funext fun i => by simpa using congrFun hw (e i)⟩
def node (b g : ℕ) : Fin b ⊕ (Fin g × Fin 4) → ℕ
  | .inl i => i.val+1
  | .inr (k,i) => b+4*k.val+i.val+1
theorem node_injective (b g : ℕ) : Function.Injective (node b g) := by
  intro i j h
  rcases i with i|⟨k,i⟩ <;> rcases j with j|⟨l,j⟩
  · apply congrArg Sum.inl
    apply Fin.ext
    change i.val+1=j.val+1 at h
    omega
  · have hi := i.isLt
    change i.val+1=b+4*l.val+j.val+1 at h
    omega
  · have hj := j.isLt
    change b+4*k.val+i.val+1=j.val+1 at h
    omega
  · apply congrArg Sum.inr
    have hi := i.isLt
    have hj := j.isLt
    change b+4*k.val+i.val+1=b+4*l.val+j.val+1 at h
    have hk : k.val=l.val := by omega
    have hij : i.val=j.val := by omega
    exact Prod.ext (Fin.ext hk) (Fin.ext hij)
theorem width_step_of_terminal (s m n b d g : ℕ)
    (hs : 3 ≤ s) (hm : 2*s+1 ≤ m) (hn : m-s=2*n+1)
    (ha : 2*s+1=b+4*g) (hd : 4*d ≤ 3*b+3)
    (X₀ : Fin d → Fin b → ℂ) (Y₀ Z₀ : Fin d → Fin 2 → ℂ)
    (h₀ : MixedDetector (fun i : Fin b => ((i.val+1:ℕ):ℂ)) X₀ Y₀ Z₀)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  classical
  let a := 2*s+1
  let I := Fin a
  let J := Fin b ⊕ (Fin g × Fin 4)
  let S := Fin d ⊕ (Fin g × Fin 3)
  let e : I ≃ J := Fintype.equivOfCardEq (by simp [I,J,a,ha,Nat.mul_comm])
  let t : I → ℂ := fun i => (node b g (e i):ℂ)
  let T (k : Fin g) (i : Fin 4) : ℝ := ((b+4*k.val+i.val+1:ℕ):ℝ)
  have hTpos (k : Fin g) (i : Fin 4) : 0<T k i := by
    dsimp [T]
    positivity
  have hTinj (k : Fin g) : Function.Injective (T k) := by
    intro i j h
    have H : b+4*k.val+i.val+1=b+4*k.val+j.val+1 := by
      dsimp [T] at h
      exact_mod_cast h
    exact Fin.ext (by omega)
  have hf (k : Fin g) : MixedDetector
      (fun i : Fin 4 => ((b+4*k.val+i.val+1:ℕ):ℂ))
      (OddBorderSmallMixed.mixedX 4) OddBorderSmallMixed.mixedY OddBorderSmallMixed.mixedY := by
    simpa [T] using OddBorderSmallMixed.four_detector (T k) (hTpos k) (hTinj k)
  have hprod := product_detector _ _ _ _ hf
  have hsum := sum_detector _ _ _ _ _ _ _ _ h₀ hprod
  have htJ : (fun i : J => (node b g i:ℂ)) =
      Sum.elim (fun i : Fin b => ((i.val+1:ℕ):ℂ))
        (prodT (fun k : Fin g => fun i : Fin 4 => ((b+4*k.val+i.val+1:ℕ):ℂ))) := by
    funext i
    rcases i with i|⟨k,i⟩ <;> rfl
  rw [← htJ] at hsum
  have hmixed := reindex_detector e _ _ _ _ hsum
  have ht : Function.Injective t := by
    intro i j h
    apply e.injective
    apply node_injective b g
    dsimp [t] at h
    exact_mod_cast h
  have ht2 : Function.Injective (fun i => t i^2) := by
    intro i j h
    apply e.injective
    apply node_injective b g
    have H : (node b g (e i))^2=(node b g (e j))^2 := by
      dsimp [t] at h
      exact_mod_cast h
    exact (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp H
  have ha1 : 1<a := by dsimp [a]; omega
  let _ : NeZero a := ⟨by omega⟩
  let next : I ≃ I := Equiv.addRight (1:I)
  have hnext (i : I) : next i ≠ i := by
    intro h
    change i+1=i at h
    have he : (1:I)=0 := add_left_cancel (h.trans (add_zero i).symm)
    have H := congrArg Fin.val he
    have h1 : (1:I).val=1 := by
      change 1%a=1
      exact Nat.mod_eq_of_lt ha1
    rw [h1] at H
    simp at H
  have hdet := mixed_assemble (D:=Fin n) next hnext t t ht ht2 ht _ _ _ hmixed
  let R := (I × Fin n) ⊕ S
  have hbudget : Fintype.card R ≤ SquareWidthAnchors.expected a m := by
    have H := SquareWidthAnchors.expected_border_budget a m (by dsimp [a]; omega)
      (by exact hm)
    have hwidth : 2*m-a+2=4*n+3 := by dsimp [a]; omega
    rw [hwidth,show a*(4*n+3)=4*(a*n)+3*a by ring] at H
    have hd' : 4*(d+g*3) ≤ 3*a+3 := by dsimp [a]; omega
    have h : a*n+(d+g*3) ≤ SquareWidthAnchors.expected a m := by omega
    simpa [R,I,S] using h
  have hD : Fintype.card (Ordinary (Fin n))=m-s := by
    simp [Ordinary,hn,Nat.mul_comm]
  exact OddSquareGrowth.odd_width_step_of_detector s m hs hm hD hbudget t ht
    _ _ _ hdet hr hb
theorem odd_ordinary_step (s m n : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hn : m-s=2*n+1)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  by_cases h : (2*s+1)%4=3
  · let g := (2*s+1-3)/4
    have ha : 2*s+1=3+4*g := by dsimp [g]; omega
    let T : Fin 3 → ℝ := fun i => ((i.val+1:ℕ):ℝ)
    have ht (i : Fin 3) : 0<T i := by dsimp [T]; positivity
    have hinj : Function.Injective T := by
      intro i j h
      have H : i.val+1=j.val+1 := by
        dsimp [T] at h
        exact_mod_cast h
      exact Fin.ext (by omega)
    have H : MixedDetector (fun i : Fin 3 => ((i.val+1:ℕ):ℂ))
        (OddBorderSmallMixed.mixedX 3) OddBorderSmallMixed.mixedY OddBorderSmallMixed.mixedY := by
      simpa [T] using OddBorderSmallMixed.three_detector T ht hinj
    exact width_step_of_terminal s m n 3 3 g hs hm hn ha (by decide)
      _ _ _ H hr hb
  · let g := (2*s+1-5)/4
    have ha : 2*s+1=5+4*g := by dsimp [g]; omega
    have H : MixedDetector (fun i : Fin 5 => ((i.val+1:ℕ):ℂ))
        OddBorderFive.X OddBorderFive.Y OddBorderFive.Z := by
      have ht : OddBorderFive.T=(fun i : Fin 5 => ((i.val+1:ℕ):ℂ)) := by
        funext i
        simp [OddBorderFive.T,FiveSliceBorderGadget.slope]
      rw [← ht]
      exact five_detector
    exact width_step_of_terminal s m n 5 4 g hs hm hn ha (by decide)
      _ _ _ H hr hb
end ResearchVerification.Friedland.OddMixedGrowth
end
section
namespace ResearchVerification.Friedland.UniversalSquareGrowth
open SquareWidthAnchors
theorem odd_width_step (s m : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hr : expected (2*s+1) (m+2)=expected (2*s+1) m+(2*s+1))
    (hb : BoundedSquare (2*s+1) m) : BoundedSquare (2*s+1) (m+2) := by
  let n := (m-s)/2
  by_cases h : m-s=2*n
  · exact OddEvenOrdinaryGrowth.width_step s m n hs hm h hr hb
  · have ho : m-s=2*n+1 := by dsimp [n] at h ⊢; omega
    exact OddMixedGrowth.odd_ordinary_step s m n hs hm ho hr hb
theorem width_step (a m : ℕ) (ha : 4 ≤ a) (ha5 : a ≠ 5)
    (hm : a ≤ m) (hr : expected a (m+2)=expected a m+a)
    (hb : BoundedSquare a m) : BoundedSquare a (m+2) := by
  by_cases h : a%2=0
  · obtain ⟨s,rfl⟩ : ∃ s, a=2*s := ⟨a/2,by omega⟩
    exact EvenSquareGrowth.even_width_step s m (by omega) hm hr hb
  · obtain ⟨s,rfl⟩ : ∃ s, a=2*s+1 := ⟨a/2,by omega⟩
    exact odd_width_step s m (by omega) hm hr hb
theorem literal_h2_of_anchors
    (hseed : ∀ a m, 4 ≤ a → a ≠ 5 → a ≠ 6 → a ≠ 7 →
      Anchor a m → m ≤ a+a*(a-2)*(a-2)+1 → BoundedSquare a m) :
    ∀ a m : ℕ, 3 ≤ a → a ≤ m → m<(a-1)*(m-1) →
      (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
      a ≠ 5 → a ≠ 6 → a ≠ 7 → BoundedSquare a m := by
  apply literal_h2_of_finite_anchors hseed
  intro a m ha h5 _ _ hm hr hb
  exact width_step a m ha h5 hm hr hb
end ResearchVerification.Friedland.UniversalSquareGrowth
end
section
open scoped Nat BigOperators
namespace ResearchVerification.Friedland.FourSliceReused
def Spans (m : ℕ) : Prop :=
  ∃ a : Fin (2*m-1) → Fin 4 → ℂ, ∃ b c : Fin (2*m-1) → Fin m → ℂ,
    ∀ T : Fin 4 → Fin m → Fin m → ℂ, ∃ u : Fin (2*m-1) → Fin 4 → ℂ,
      ∃ v w : Fin (2*m-1) → Fin m → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(b t j*c t k) + a t i*(v t j*c t k) + a t i*(b t j*w t k))
end ResearchVerification.Friedland.FourSliceReused
namespace ResearchVerification.Friedland.FourSliceReused
abbrev LocalAxis := Option (Fin 3)
def Base (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) : Prop :=
  ∀ T : Fin 4 → Fin 3 → Fin 3 → ℂ, ∃ u : Fin 5 → Fin 4 → ℂ, ∃ v w : Fin 5 → Fin 3 → ℂ,
    ∀ i j k, T i j k = ∑ t, (u t i*(b t j*c t k) + a t i*(v t j*c t k) + a t i*(b t j*w t k))
def Border (A : Fin 2 → Fin 4 → ℂ) (B C : Fin 2 → LocalAxis → ℂ)
    (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) : Prop :=
  ∀ T : Fin 4 → LocalAxis → LocalAxis → ℂ,
    ∃ u : Fin 2 → Fin 4 → ℂ, ∃ v w : Fin 2 → LocalAxis → ℂ, ∃ vb wb : Fin 5 → ℂ,
      ∀ i j k, (j=none ∨ k=none) →
        T i j k = (∑ t, (u t i*(B t j*C t k) + A t i*(v t j*C t k) + A t i*(B t j*w t k))) +
          ∑ t, (a t i*((if j=none then vb t else 0)*k.elim 0 (c t)) +
            a t i*(j.elim 0 (b t)*(if k=none then wb t else 0)))
end ResearchVerification.Friedland.FourSliceReused
namespace ResearchVerification.Friedland.FourSliceReused.Finite
def prodFin {A B : Type} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) : A×B ≃ Fin (a*b) :=
  (ea.prodCongr eb).trans finProdFinEquiv
def sumFin {A B : Type} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) : A⊕B ≃ Fin (a+b) :=
  (Equiv.sumCongr ea eb).trans finSumFinEquiv
def tab {m n : ℕ} (data : Array ℤ) (i : Fin m) (j : Fin n) : ℤ := data[i.val*n+j.val]?.getD 0
abbrev R₀ := Fin 4 × Fin 3 × Fin 3
abbrev C₀ := Fin 5 × (Fin 4 ⊕ (Fin 3 ⊕ Fin 3))
def r₀ : R₀ ≃ Fin 36 := prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))
def c₀ : C₀ ≃ Fin 50 := prodFin (Equiv.refl _) (sumFin (Equiv.refl _) finSumFinEquiv)
def baseMatrix (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ) : Matrix R₀ C₀ ℤ
  | (i,j,k),(t,Sum.inl h) => if h=i then b t j*c t k else 0
  | (i,j,k),(t,Sum.inr (Sum.inl h)) => if h=j then a t i*c t k else 0
  | (i,j,k),(t,Sum.inr (Sum.inr h)) => if h=k then a t i*b t j else 0
lemma base_of_matrix (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ)
    (hs : Function.Surjective ((baseMatrix a b c).map (Int.castRingHom ℂ)).mulVec) :
    Base (fun t i => (a t i : ℂ)) (fun t i => (b t i : ℂ)) (fun t i => (c t i : ℂ)) := by
  intro T
  obtain ⟨y,hy⟩ := hs fun z => T z.1 z.2.1 z.2.2
  refine ⟨fun t i => y (t,Sum.inl i),fun t j => y (t,Sum.inr (Sum.inl j)),fun t k => y (t,Sum.inr (Sum.inr k)),?_⟩
  intro i j k
  refine (congrFun hy (i,j,k)).symm.trans ?_
  change (∑ z : C₀, ((baseMatrix a b c (i,j,k) z : ℤ) : ℂ)*y z) = _
  simp [baseMatrix,Fintype.sum_prod_type,Fintype.sum_sum_type,apply_ite,Finset.sum_ite_eq',
    mul_comm,mul_assoc,add_assoc]
abbrev R₁ := Fin 4 × (LocalAxis ⊕ Fin 3)
abbrev C₁ := (Fin 2 × (Fin 4 ⊕ (LocalAxis ⊕ LocalAxis))) ⊕ (Fin 5 × Fin 2)
def r₁ : R₁ ≃ Fin 28 := prodFin (Equiv.refl _) (sumFin (finSuccEquiv 3).symm (Equiv.refl _))
def c₁ : C₁ ≃ Fin 34 :=
  sumFin (prodFin (Equiv.refl _) (sumFin (Equiv.refl _) (sumFin (finSuccEquiv 3).symm (finSuccEquiv 3).symm)))
    (prodFin (Equiv.refl _) (Equiv.refl _))
def coords : R₁ → Fin 4 × LocalAxis × LocalAxis
  | (i,Sum.inl k) => (i,none,k)
  | (i,Sum.inr j) => (i,some j,none)
def borderMatrix (A : Fin 2 → Fin 4 → ℤ) (B C : Fin 2 → LocalAxis → ℤ)
    (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ) : Matrix R₁ C₁ ℤ := fun r z =>
  let (i,j,k) := coords r
  match z with
  | Sum.inl (t,Sum.inl h) => if h=i then B t j*C t k else 0
  | Sum.inl (t,Sum.inr (Sum.inl h)) => if h=j then A t i*C t k else 0
  | Sum.inl (t,Sum.inr (Sum.inr h)) => if h=k then A t i*B t j else 0
  | Sum.inr (t,h) => if h=0 then (if j=none then a t i*k.elim 0 (c t) else 0)
    else (if k=none then a t i*j.elim 0 (b t) else 0)
lemma border_of_matrix (A : Fin 2 → Fin 4 → ℤ) (B C : Fin 2 → LocalAxis → ℤ)
    (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ)
    (hs : Function.Surjective ((borderMatrix A B C a b c).map (Int.castRingHom ℂ)).mulVec) :
    Border (fun t i => (A t i : ℂ)) (fun t i => (B t i : ℂ)) (fun t i => (C t i : ℂ))
      (fun t i => (a t i : ℂ)) (fun t i => (b t i : ℂ)) (fun t i => (c t i : ℂ)) := by
  intro T
  obtain ⟨y,hy⟩ := hs fun z => T (coords z).1 (coords z).2.1 (coords z).2.2
  refine ⟨fun t i => y (Sum.inl (t,Sum.inl i)),fun t j => y (Sum.inl (t,Sum.inr (Sum.inl j))),
    fun t k => y (Sum.inl (t,Sum.inr (Sum.inr k))),fun t => y (Sum.inr (t,0)),fun t => y (Sum.inr (t,1)),?_⟩
  intro i j k he
  obtain ⟨r,hr⟩ : ∃ r : R₁, coords r=(i,j,k) := by
    cases j with
    | none => exact ⟨(i,Sum.inl k),rfl⟩
    | some j =>
      have hk := he.resolve_left (by simp)
      subst k
      exact ⟨(i,Sum.inr j),rfl⟩
  have heq := congrFun hy r
  change (∑ z : C₁, ((borderMatrix A B C a b c r z : ℤ) : ℂ)*y z) = T (coords r).1 (coords r).2.1 (coords r).2.2 at heq
  rw [hr] at heq
  refine heq.symm.trans ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [borderMatrix,hr,apply_ite,Finset.sum_ite_eq']
    ring
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fin.sum_univ_two]
    cases j <;> cases k <;> simp [borderMatrix,hr,mul_comm,mul_assoc]
end ResearchVerification.Friedland.FourSliceReused.Finite
namespace ResearchVerification.Friedland.FourSliceReused.Finite.Parity
def intBit (b : Bool) : ℤ := if b then 1 else 0
def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0
lemma cast_intBit (b : Bool) : ((intBit b : ℤ) : ZMod 2) = fieldBit b := by cases b <;> rfl
lemma fieldBit_xor (a b : Bool) : fieldBit (a ^^ b) = fieldBit a + fieldBit b := by
  cases a <;> cases b <;> decide
def xorColumns (cols : ℕ → ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => xorColumns cols mask m ^^^ (if mask.testBit m then cols m else 0)
lemma xorColumns_entry (cols : ℕ → ℕ) (mask row m : ℕ) :
    fieldBit ((xorColumns cols mask m).testBit row) =
      ∑ j ∈ Finset.range m, fieldBit ((cols j).testBit row) * fieldBit (mask.testBit j) := by
  induction m with
  | zero => simp [xorColumns, fieldBit]
  | succ m ih =>
    rw [xorColumns, Nat.testBit_xor, fieldBit_xor, ih, Finset.sum_range_succ]
    cases mask.testBit m <;> simp [fieldBit]
lemma complex_surjectivity {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (hab : A.map (Int.castRingHom (ZMod 2)) * B.map (Int.castRingHom (ZMod 2)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have h2 : ((C.det : ℤ) : ZMod 2) = 1 := by
    change (Int.castRingHom (ZMod 2)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C = A * B from rfl, Matrix.map_mul, hab,
      Matrix.det_one]
  have hne : C.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at h2
    exact zero_ne_one h2
  have hu : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hne
  have hsurj : Function.Surjective (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx
lemma surjective_of_certificate {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) (cols masks : ℕ → ℕ)
    (hcols : ∀ i j, A i j = intBit ((cols j.val).testBit i.val))
    (hcheck : ∀ i : Fin d, xorColumns cols (masks i.val) m = 2 ^ i.val) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let B : Matrix (Fin m) (Fin d) ℤ := fun j i => intBit ((masks i.val).testBit j.val)
  apply complex_surjectivity A B
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ k : Fin m, fieldBit ((cols k.val).testBit i.val) * fieldBit ((masks j.val).testBit k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      change ((A i k : ℤ) : ZMod 2) * ((intBit ((masks j.val).testBit k.val) : ℤ) : ZMod 2) = _
      rw [hcols, cast_intBit, cast_intBit]
    _ = ∑ k ∈ Finset.range m, fieldBit ((cols k).testBit i.val) * fieldBit ((masks j.val).testBit k) := by
      exact Fin.sum_univ_eq_sum_range (fun k => fieldBit ((cols k).testBit i.val) *
        fieldBit ((masks j.val).testBit k)) m
    _ = fieldBit ((xorColumns cols (masks j.val) m).testBit i.val) := (xorColumns_entry _ _ _ _).symm
    _ = _ := by
      rw [hcheck j, Nat.testBit_two_pow]
      by_cases h : i = j
      · subst j; simp [fieldBit]
      · have hji : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hji, fieldBit]
end ResearchVerification.Friedland.FourSliceReused.Finite.Parity
namespace ResearchVerification.Friedland.FourSliceReused.Finite
private lemma reindexed_rank {I K : Type} [Fintype K] {d n : ℕ}
    (M : Matrix I K ℤ) (rows : I ≃ Fin d) (cols : K ≃ Fin n) (words masks : ℕ → ℕ)
    (entries : ∀ i : Fin d, ∀ j : Fin n, M (rows.symm i) (cols.symm j) = Parity.intBit ((words j.val).testBit i.val))
    (checked : ∀ i : Fin d, Parity.xorColumns words (masks i.val) n = 2^i.val) :
    Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  let F : Matrix (Fin d) (Fin n) ℤ := fun i j => M (rows.symm i) (cols.symm j)
  have hs := Parity.surjective_of_certificate F words masks entries checked
  intro y
  obtain ⟨z,hz⟩ := hs fun i => y (rows.symm i)
  refine ⟨fun k => z (cols k),?_⟩
  funext i
  have h := congrFun hz (rows i)
  change (∑ k, ((F (rows i) k : ℤ) : ℂ) * z k) = y (rows.symm (rows i)) at h
  change (∑ k, (M i k : ℂ)*z (cols k)) = y i
  have he := cols.sum_comp (fun j : Fin n => (M i (cols.symm j) : ℂ)*z j)
  simp only [Equiv.symm_apply_apply] at he
  rw [he]
  simpa only [F,Equiv.symm_apply_apply] using h
namespace BaseWitness
def A : Fin 5 → Fin 4 → ℤ := tab #[1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1]
def B : Fin 5 → Fin 3 → ℤ := tab #[0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1]
def C : Fin 5 → Fin 3 → ℤ := tab #[0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]
def M : Matrix R₀ C₀ ℤ := baseMatrix A B C
private def columnWords : Array ℕ := #[0x120, 0x24000, 0x4800000, 0x900000000, 0x804, 0x4020, 0x20100, 0x9048, 0x12090, 0x24120, 0x9, 0x1200, 0x240000, 0x48000000, 0x40000, 0x200000, 0x1000000, 0x240000, 0x480000, 0x900000, 0x186, 0x30c00, 0x6180000, 0xc30000000, 0x30180000, 0x180c00000, 0xc06000000, 0x209040000, 0x412080000, 0x824100000, 0x10, 0x2000, 0x400000, 0x80000000, 0x80002, 0x400010, 0x2000080, 0x200008, 0x400010, 0x800020, 0x140, 0x28000, 0x5000000, 0xa00000000, 0x28000a05, 0x140005028, 0xa00028140, 0x200008040, 0x400010080, 0x800020100]
private def rightMasks : Array ℕ := #[0x2000005400, 0x500040000, 0x49400590001, 0x2000005000, 0x40000000, 0x48000010004, 0x58000010005, 0x11004c0004, 0x48000010005, 0x320000058a3, 0x5c0340133, 0x49400590011, 0x320000050a3, 0x80000000, 0x48000010024, 0x68000010026, 0x11c04c0104, 0x48000010026, 0x4000, 0x100040000, 0x40000090004, 0x5000, 0x100000000, 0x40000010004, 0x10000, 0x1004c0004, 0x40000010000, 0xc030a00400c, 0x213c4000c, 0x40312c90008, 0xc030a00600c, 0x200000000, 0x40302010004, 0xc030201000c, 0x2038c0008, 0x4030201000c]
private def word (j : ℕ) := columnWords[j]?.getD 0
private def mask (i : ℕ) := rightMasks[i]?.getD 0
lemma rank : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  apply reindexed_rank M r₀ c₀ word mask
  · decide +kernel
  · decide +kernel
end BaseWitness
namespace BorderWitness
def A : Fin 2 → Fin 4 → ℤ := tab #[0, 0, 0, 1, 1, 0, 0, 0]
def B (t : Fin 2) (j : LocalAxis) : ℤ := tab #[1, 0, 0, 0, 1, 1, 0, 1] t ((finSuccEquiv 3).symm j)
def C (t : Fin 2) (j : LocalAxis) : ℤ := tab #[1, 0, 1, 1, 1, 0, 1, 0] t ((finSuccEquiv 3).symm j)
def a : Fin 5 → Fin 4 → ℤ := tab #[1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1]
def b : Fin 5 → Fin 3 → ℤ := tab #[0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0]
def c : Fin 5 → Fin 3 → ℤ := tab #[0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0]
def M : Matrix R₁ C₁ ℤ := borderMatrix A B C a b c
private def columnWords : Array ℕ := #[0xd, 0x680, 0x34000, 0x1a00000, 0x1a00000, 0x2000000, 0x4000000, 0x8000000, 0x200000, 0x400000, 0x800000, 0x1000000, 0x55, 0x2a80, 0x154000, 0xaa00000, 0x5, 0x10, 0x20, 0x40, 0x51, 0x2, 0x4, 0x8, 0x10004, 0x80020, 0x183060c, 0x2040810, 0x180060c, 0xa002850, 0x140050a, 0xe003870, 0xc18000, 0x2040000]
private def rightMasks : Array ℕ := #[0x111000, 0x200000, 0x101000, 0x10001, 0x20000, 0x40000, 0x31000, 0x1011110b, 0x602037ab, 0x301021ab, 0x200130a2, 0x208020000, 0xa0040040, 0x2280310a0, 0x14000004, 0x101101600, 0x1101000, 0x15101000, 0x200000020, 0x2040000, 0x215105024, 0x100, 0x200, 0x400, 0x508, 0x20, 0x40, 0x80]
private def word (j : ℕ) := columnWords[j]?.getD 0
private def mask (i : ℕ) := rightMasks[i]?.getD 0
lemma rank : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  apply reindexed_rank M r₁ c₁ word mask
  · decide +kernel
  · decide +kernel
end BorderWitness
end ResearchVerification.Friedland.FourSliceReused.Finite
namespace ResearchVerification.Friedland.FourSliceReused
open _root_.ResearchVerification.Friedland.FourSliceReused.Finite
lemma base_witness : ∃ a : Fin 5 → Fin 4 → ℂ, ∃ b c : Fin 5 → Fin 3 → ℂ, Base a b c := by
  exact ⟨_,_,_,base_of_matrix BaseWitness.A BaseWitness.B BaseWitness.C BaseWitness.rank⟩
lemma border_witness : ∃ A : Fin 2 → Fin 4 → ℂ, ∃ B C : Fin 2 → LocalAxis → ℂ,
    ∃ a : Fin 5 → Fin 4 → ℂ, ∃ b c : Fin 5 → Fin 3 → ℂ, Border A B C a b c := by
  exact ⟨_,_,_,_,_,_,border_of_matrix BorderWitness.A BorderWitness.B BorderWitness.C
    BorderWitness.a BorderWitness.b BorderWitness.c BorderWitness.rank⟩
end ResearchVerification.Friedland.FourSliceReused
namespace ResearchVerification.Friedland.FourSliceReused.Grid
open MvPolynomial
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz
lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))
lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩
lemma graded_surjective {R C S : Type} [Fintype R] [Fintype C] [Fintype S] [DecidableEq S]
    (f : R → S) (g : C → S) (priority : S → Fin 3) (A : Matrix R C ℂ)
    (zero_above : ∀ i j, f i ≠ g j → priority (f i) ≤ priority (g j) → A i j=0)
    (local_maps : ∀ s : S, Function.Surjective
      (A.submatrix (fun i : {i // f i=s} => i.val) (fun j : {j // g j=s} => j.val)).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  have hpre (j : R) : ∃ v : {k // g k=f j} → ℂ, ∀ i : {i // f i=f j},
      (∑ k, A i.val k.val * v k) = if i.val=j then 1 else 0 := by
    obtain ⟨v,hv⟩ := local_maps (f j) fun i => if i.val=j then 1 else 0
    exact ⟨v,fun i => congrFun hv i⟩
  choose v hv using hpre
  let B : Matrix C R ℂ := fun k j => if h : g k=f j then v j ⟨k,h⟩ else 0
  let L := A*B
  have entries (i j : R) : L i j = ∑ k : {k // g k=f j}, A i k.val*v j k := by
    change (∑ k : C, A i k*(if h : g k=f j then v j ⟨k,h⟩ else 0)) = _
    let F (k : C) := A i k * (if h : g k=f j then v j ⟨k,h⟩ else 0)
    have e := (Equiv.sumCompl (fun k : C => g k=f j)).sum_comp F
    rw [Fintype.sum_sum_type] at e
    have hp (q : {k // g k=f j}) : g q.val=f j := q.property
    have hn (q : {k // g k≠f j}) : g q.val≠f j := q.property
    simpa [F,hp,hn] using e.symm
  have off (i j : R) (h : f i ≠ f j) (hle : priority (f i) ≤ priority (f j)) : L i j=0 := by
    rw [entries]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_above i k.val (by simpa only [k.property] using h)
      (by simpa only [k.property] using hle),zero_mul]
  have triangular : L.BlockTriangular (fun i => OrderDual.toDual (priority (f i))) := by
    intro i j h
    change priority (f i) < priority (f j) at h
    exact off i j (fun he => (ne_of_lt h) (congrArg priority he)) (le_of_lt h)
  have diag (s : (Fin 3)ᵒᵈ) : L.toSquareBlock (fun i => OrderDual.toDual (priority (f i))) s = 1 := by
    ext i j
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    have hlev : priority (f i)=priority (f j) := hi.trans hj.symm
    change L i j = _
    by_cases hij : f i=f j
    · rw [entries,hv j ⟨i,hij⟩,Matrix.one_apply]
      simp only [Subtype.mk.injEq]
    · rw [off i j hij (le_of_eq hlev),Matrix.one_apply]
      simp [show i ≠ j from fun h => hij (congrArg f h)]
  have detL : L.det=1 := by rw [triangular.det_fintype]; simp [diag]
  have hL : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [detL]; exact isUnit_one))
  intro y
  obtain ⟨z,hz⟩ := hL y
  refine ⟨B.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hz
lemma cover_matrix {R C I J : Type} [Fintype C] [DecidableEq C] [Fintype J]
    (A : Matrix R C ℂ) (L : Matrix I J ℂ) (rmap : I → R) (cmap : J → C)
    (hR : Function.Surjective rmap) (hM : ∀ i j, A (rmap i) (cmap j)=L i j)
    (hs : Function.Surjective L.mulVec) : Function.Surjective A.mulVec := by
  classical
  let E : Matrix C J ℂ := fun k j => if k=cmap j then 1 else 0
  have hcols (i j) : (A*E) (rmap i) j=L i j := by
    rw [Matrix.mul_apply]
    simpa [E,mul_ite,Finset.sum_ite_eq'] using hM i j
  intro y
  obtain ⟨z,hz⟩ := hs (fun i => y (rmap i))
  refine ⟨E.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  funext r
  obtain ⟨i,rfl⟩ := hR r
  change (∑ j, (A*E) (rmap i) j*z j) = _
  simpa only [hcols,Matrix.mulVec,dotProduct] using congrFun hz i
end ResearchVerification.Friedland.FourSliceReused.Grid
namespace ResearchVerification.Friedland.FourSliceReused.Grid
open MvPolynomial
abbrev Pt (G : Type) := Fin 5 ⊕ (G × Fin 2)
abbrev Axis (G : Type) := Fin 3 ⊕ G
abbrev Dir (I : Type) := Fin 4 ⊕ (I ⊕ I)
abbrev V (G : Type) := (Fin 5 × Dir (Fin 3)) ⊕ (G × Fin 2 × Dir LocalAxis)
abbrev RR (G : Type) := Fin 4 × Axis G × Axis G
abbrev CC (G : Type) := Pt G × Dir (Axis G)
abbrev Pair (G : Type) := {p : G × G // p.1 ≠ p.2}
abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := Fin 3 ⊕ (Fin 3 ⊕ Unit)
def arms : Arm → LocalAxis × LocalAxis
  | .inl k => (none,some k)
  | .inr (.inl j) => (some j,none)
  | .inr (.inr _) => (none,none)
def loc {G : Type} (g : G) : LocalAxis → Axis G
  | none => .inr g
  | some j => .inl j
def Row {G : Type} : Sector G → Type
  | .inl _ => Fin 4 × Fin 3 × Fin 3
  | .inr (.inl _) => Fin 4 × Arm
  | .inr (.inr _) => Fin 4
def Col {G : Type} : Sector G → Type
  | .inl _ => Fin 5 × Dir (Fin 3)
  | .inr (.inl _) => (Fin 2 × Dir LocalAxis) ⊕ (Fin 5 × Bool)
  | .inr (.inr _) => Fin 2 ⊕ Fin 2
instance {G : Type} (s : Sector G) : Fintype (Row s) := by rcases s with u|g|p <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Row s) := by rcases s with u|g|p <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : Fintype (Col s) := by rcases s with u|g|p <;> dsimp [Col] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Col s) := by rcases s with u|g|p <;> dsimp [Col] <;> infer_instance
def row {G : Type} : (s : Sector G) → Row s → RR G
  | .inl _,(i,j,k) => (i,.inl j,.inl k)
  | .inr (.inl g),(i,z) => (i,loc g (arms z).1,loc g (arms z).2)
  | .inr (.inr p),i => (i,.inr p.val.1,.inr p.val.2)
def col {G : Type} : (s : Sector G) → Col s → CC G
  | .inl _,(t,h) => (.inl t,h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g),.inl (t,h) => (.inr (g,t),h.map id (Sum.map (loc g) (loc g)))
  | .inr (.inl g),.inr (t,false) => (.inl t,.inr (.inl (.inr g)))
  | .inr (.inl g),.inr (t,true) => (.inl t,.inr (.inr (.inr g)))
  | .inr (.inr p),.inl t => (.inr (p.val.1,t),.inr (.inr (.inr p.val.2)))
  | .inr (.inr p),.inr t => (.inr (p.val.2,t),.inr (.inl (.inr p.val.1)))
def lev {G : Type} : Sector G → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0
section
variable {G K : Type} [DecidableEq G] [CommSemiring K]
def A (x : V G → K) : Pt G → Fin 4 → K
  | .inl t,i => x (.inl (t,.inl i))
  | .inr (g,t),i => x (.inr (g,t,.inl i))
def tail (b : Fin 5 → Fin 3 → K) (B : G → Fin 2 → LocalAxis → K) : Pt G → Axis G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (some j)
  | .inr (g,t),.inr h => if h=g then B g t none else 0
def B (x : V G → K) := tail (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V G → K) := tail (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))
def tangent (x : V G → K) (r : RR G) : CC G → K
  | (t,.inl h) => if h=r.1 then B x t r.2.1 * Cc x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A x t r.1 * Cc x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A x t r.1 * B x t r.2.1 else 0
def full (x : V G → K) : Matrix (Σ s : Sector G, Row s) (Σ s : Sector G, Col s) K :=
  fun r c => tangent x (row r.1 r.2) (col c.1 c.2)
def block (x : V G → K) (s : Sector G) : Matrix (Row s) (Col s) K :=
  fun r c => tangent x (row s r) (col s c)
lemma tail_loc (b : Fin 5 → Fin 3 → K) (H : G → Fin 2 → LocalAxis → K) (g : G) (t : Fin 2) (j : LocalAxis) :
    tail b H (.inr (g,t)) (loc g j) = H g t j := by cases j <;> simp [tail,loc]
lemma base_loc (b : Fin 5 → Fin 3 → K) (H : G → Fin 2 → LocalAxis → K) (g : G) (t : Fin 5) (j : LocalAxis) :
    tail b H (.inl t) (loc g j) = j.elim 0 (b t) := by cases j <;> rfl
omit [DecidableEq G] in
lemma loc_eq (g : G) (j k : LocalAxis) : loc g j=loc g k ↔ j=k := by cases j <;> cases k <;> simp [loc]
private lemma tail_map {L : Type} [CommSemiring L] (fmap : K →+* L) (b : Fin 5 → Fin 3 → K)
    (H : G → Fin 2 → LocalAxis → K) (t : Pt G) (j : Axis G) :
    fmap (tail b H t j) = tail (fun t j => fmap (b t j)) (fun g t j => fmap (H g t j)) t j := by
  rcases t with t|⟨g,t⟩ <;> rcases j with j|h <;> simp only [tail,map_zero]
  by_cases he : h=g <;> simp [he]
lemma block_eval (x : V G → ℂ) (s : Sector G) :
    (block (MvPolynomial.X : V G → MvPolynomial (V G) ℂ) s).map (eval x) = block x s := by
  ext r j
  change eval x (tangent MvPolynomial.X (row s r) (col s j)) = tangent x (row s r) (col s j)
  generalize hc : col s j = z
  rcases z with ⟨t,h|h|h⟩ <;> rcases t with t|⟨g,t⟩ <;>
    simp only [tangent,A,B,Cc,apply_ite,tail_map,map_mul,map_zero,eval_X]
  all_goals split <;> simp_all
end
lemma row_surj {G : Type} [DecidableEq G] : Function.Surjective (fun z : Σ s : Sector G, Row s => row z.1 z.2) := by
  rintro ⟨i,j|j,k|k⟩
  · exact ⟨⟨.inl (),i,j,k⟩,rfl⟩
  · exact ⟨⟨.inr (.inl k),i,.inr (.inl j)⟩,rfl⟩
  · exact ⟨⟨.inr (.inl j),i,.inl k⟩,rfl⟩
  · by_cases h : j=k
    · subst k
      exact ⟨⟨.inr (.inl j),i,.inr (.inr ())⟩,rfl⟩
    · exact ⟨⟨.inr (.inr ⟨(j,k),h⟩),i⟩,rfl⟩
end ResearchVerification.Friedland.FourSliceReused.Grid
namespace ResearchVerification.Friedland.FourSliceReused.Grid
variable {G : Type} [DecidableEq G]
def param (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ)
    (A : G → Fin 2 → Fin 4 → ℂ) (B C : G → Fin 2 → LocalAxis → ℂ) : V G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k
lemma base_rank (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) (hb : Base a b c) :
    ∃ x : V G → ℂ, Function.Surjective (block x (.inl ())).mulVec := by
  classical
  let x : V G → ℂ := param a b c 0 0 0
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,hu⟩ := hb fun i j k => y (i,j,k)
  let z : Fin 5 × Dir (Fin 3) → ℂ := fun (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin 5 × Dir (Fin 3), tangent x (i,.inl j,.inl k) (col (.inl ()) s) * z s) = y (i,j,k)
  rw [hu,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq']
  ring
def target (y : Fin 4 × Arm → ℂ) (i : Fin 4) : LocalAxis → LocalAxis → ℂ
  | none,none => y (i,.inr (.inr ()))
  | none,some k => y (i,.inl k)
  | some j,none => y (i,.inr (.inl j))
  | some _,some _ => 0
lemma target_arms (y : Fin 4 × Arm → ℂ) (i : Fin 4) (r : Arm) :
    target y i (arms r).1 (arms r).2=y (i,r) := by rcases r with k|j|⟨⟩ <;> rfl
lemma arms_hit (r : Arm) : (arms r).1=none ∨ (arms r).2=none := by rcases r with k|j|u <;> simp [arms]
lemma border_rank (g : G) (aa : Fin 2 → Fin 4 → ℂ) (bb cc : Fin 2 → LocalAxis → ℂ)
    (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) (hr : Border aa bb cc a b c) :
    ∃ x : V G → ℂ, Function.Surjective (block x (.inr (.inl g))).mulVec := by
  classical
  let x : V G → ℂ := param a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (target y)
  let z : (Fin 2 × Dir LocalAxis) ⊕ (Fin 5 × Bool) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,false) => vb t
    | .inr (t,true) => wb t
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin 2 × Dir LocalAxis) ⊕ (Fin 5 × Bool),
    tangent x (i,loc g (arms r).1,loc g (arms r).2) (col (.inr (.inl g)) s) * z s) = y (i,r)
  rw [← target_arms y i r,hu i _ _ (arms_hit r),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,x,param,A,B,Cc,z,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_bool]
    rcases r with k|j|⟨⟩ <;> simp [tangent,col,x,param,A,B,Cc,tail,z,arms,loc] <;> ring
lemma cross_rank (p : Pair G) : ∃ x : V G → ℂ, Function.Surjective (block x (.inr (.inr p))).mulVec := by
  classical
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  let a (g : G) (t : Fin 2) (i : Fin 4) : ℂ :=
    if g=p.val.1 then (if e (.inl t)=i then 1 else 0) else (if e (.inr t)=i then 1 else 0)
  let x : V G → ℂ := param 0 0 0 a (fun _ _ _ => 1) (fun _ _ _ => 1)
  refine ⟨x,?_⟩
  intro y
  refine ⟨fun j => y (e j),?_⟩
  funext i
  change (∑ j : Fin 2 ⊕ Fin 2, tangent x (row (.inr (.inr p)) i) (col (.inr (.inr p)) j)*y (e j))=y i
  have he (j : Fin 2 ⊕ Fin 2) : tangent x (row (.inr (.inr p)) i) (col (.inr (.inr p)) j) =
      (if e j=i then 1 else 0) := by cases j <;> simp [row,col,tangent,x,param,A,B,Cc,tail,a,p.property.symm]
  simp_rw [he]
  have hh := e.sum_comp (fun k => (if k=i then (1:ℂ) else 0)*y k)
  refine hh.trans ?_
  simp only [ite_mul,one_mul,zero_mul]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (Fintype.sum_ite_eq' i (fun j : Fin 4 => y j))
  by_cases hij : j=i <;> simp [hij]
  · exact fun hi => (hi rfl).elim
  · exact fun h => (hij h).elim
end ResearchVerification.Friedland.FourSliceReused.Grid
namespace ResearchVerification.Friedland.FourSliceReused.Grid
variable {G : Type} [DecidableEq G] (x : V G → ℂ)
private lemma arm_base (g : G) (r : Row (.inr (.inl g))) (z : Col (G:=G) (.inl ())) :
    tangent x (row (.inr (.inl g)) r) (col (.inl ()) z)=0 := by
  rcases r with ⟨i,k|j|⟨⟩⟩ <;> rcases z with ⟨t,h|h|h⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail]
private lemma arm_other (g h : G) (gh : g ≠ h) (r : Row (.inr (.inl g))) (z : Col (.inr (.inl h))) :
    tangent x (row (.inr (.inl g)) r) (col (.inr (.inl h)) z)=0 := by
  rcases r with ⟨i,k|j|⟨⟩⟩ <;> rcases z with ⟨t,u|(_|u)|(_|u)⟩|⟨t,_|_⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail,gh,gh.symm]
private lemma pair_base (p : Pair G) (r : Fin 4) (z : Col (G:=G) (.inl ())) :
    tangent x (row (.inr (.inr p)) r) (col (.inl ()) z)=0 := by
  rcases z with ⟨t,h|h|h⟩ <;> simp [row,col,tangent,B,Cc,tail]
private lemma pair_arm (p : Pair G) (h : G) (r : Fin 4) (z : Col (.inr (.inl h))) :
    tangent x (row (.inr (.inr p)) r) (col (.inr (.inl h)) z)=0 := by
  rcases p with ⟨⟨g,k⟩,hg⟩
  change g≠k at hg
  rcases z with ⟨t,u|(_|u)|(_|u)⟩|⟨t,_|_⟩ <;>
    by_cases he : g=h <;> by_cases hf : k=h <;>
    simp_all [row,col,tangent,loc,B,Cc,tail]
  all_goals grind
private lemma pair_other (p q : Pair G) (hpq : p≠q) (r : Fin 4) (z : Fin 2 ⊕ Fin 2) :
    tangent x (row (.inr (.inr p)) r) (col (.inr (.inr q)) z)=0 := by
  rcases p with ⟨⟨a,b⟩,hab⟩
  rcases q with ⟨⟨c,d⟩,hcd⟩
  have h : a=c → b≠d := by rintro rfl rfl; exact (hpq rfl).elim
  cases z <;> by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp_all [row,col,tangent,B,Cc,tail,eq_comm]
lemma off (s t : Sector G) (h : s≠t) (hl : lev s≤lev t) (r : Row s) (z : Col t) :
    tangent x (row s r) (col t z)=0 := by
  rcases s with ⟨⟩|g|p <;> rcases t with ⟨⟩|h'|q
  · exact (h rfl).elim
  · exact (by decide : ¬((2:Fin 3)≤1)) hl |>.elim
  · exact (by decide : ¬((2:Fin 3)≤0)) hl |>.elim
  · exact arm_base x g r z
  · exact arm_other x g h' (fun e => h (e ▸ rfl)) r z
  · exact (by decide : ¬((1:Fin 3)≤0)) hl |>.elim
  · exact pair_base x p r z
  · exact pair_arm x p h' r z
  · exact pair_other x p q (fun e => h (e ▸ rfl)) r z
end ResearchVerification.Friedland.FourSliceReused.Grid
namespace ResearchVerification.Friedland.FourSliceReused.Grid
open MvPolynomial
variable {G : Type} [Fintype G] [DecidableEq G]
def actual (x : V G → ℂ) : Matrix (RR G) (CC G) ℂ := tangent x
lemma common (hb : ∃ a b c, Base a b c) (hr : ∃ a b c d e f, Border a b c d e f) :
    ∃ x : V G → ℂ, Function.Surjective (actual x).mulVec := by
  classical
  have each (s : Sector G) : ∃ x : V G → ℂ, Function.Surjective (block x s).mulVec := by
    rcases s with ⟨⟩|g|p
    · obtain ⟨a,b,c,h⟩ := hb
      exact base_rank a b c h
    · obtain ⟨a,b,c,d,e,f,h⟩ := hr
      exact border_rank g a b c d e f h
    · exact cross_rank p
  let M (s : Sector G) := block (MvPolynomial.X : V G → MvPolynomial (V G) ℂ) s
  have openSet (s : Sector G) : ∃ x : V G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    obtain ⟨x,h⟩ := each s
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  have hs (s : Sector G) : Function.Surjective (block x s).mulVec := by simpa only [M,block_eval] using hx s
  have hfull : Function.Surjective (full x).mulVec := by
    apply graded_surjective (fun r => r.1) (fun j => j.1) lev (full x)
    · rintro ⟨s,i⟩ ⟨t,j⟩ h ht
      exact off x s t h ht i j
    · intro s
      apply cover_matrix _ (block x s) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x,cover_matrix (actual x) (full x) (fun r => row r.1 r.2) (fun j => col j.1 j.2)
    row_surj (fun _ _ => rfl) hfull⟩
lemma action (x : V G → ℂ) (z : CC G → ℂ) (i : Fin 4) (j k : Axis G) :
    (actual x).mulVec z (i,j,k) = ∑ t : Pt G,
      (z (t,.inl i)*(B x t j*Cc x t k) + A x t i*(z (t,.inr (.inl j))*Cc x t k) +
      A x t i*(B x t j*z (t,.inr (.inr k)))) := by
  classical
  change (∑ w : CC G, tangent x (i,j,k) w*z w)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,ite_mul,Finset.sum_ite_eq']
  ring
end ResearchVerification.Friedland.FourSliceReused.Grid
namespace ResearchVerification.Friedland.FourSliceReused
open Grid
lemma spans_of_blocks (m : ℕ) (hm : 3 ≤ m) (hb : ∃ a b c, Base a b c)
    (hr : ∃ A B C a b c, Border A B C a b c) : Spans m := by
  classical
  let G := Fin (m-3)
  let e : Fin m ≃ Axis G := Fintype.equivOfCardEq (by simp [G,Axis]; omega)
  let p : Fin (2*m-1) ≃ Pt G := Fintype.equivOfCardEq (by simp [G,Pt]; omega)
  obtain ⟨x,hx⟩ := common (G:=G) hb hr
  refine ⟨fun t i => A x (p t) i,fun t j => B x (p t) (e j),fun t k => Cc x (p t) (e k),?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx fun r => T r.1 (e.symm r.2.1) (e.symm r.2.2)
  refine ⟨fun t i => z (p t,.inl i),fun t j => z (p t,.inr (.inl (e j))),
    fun t k => z (p t,.inr (.inr (e k))),?_⟩
  intro i j k
  have h := (congrFun hz (i,e j,e k)).symm
  simp only [Equiv.symm_apply_apply] at h
  rw [action] at h
  exact h.trans (p.sum_comp (fun t => z (t,Sum.inl i)*(B x t (e j)*Cc x t (e k)) +
    A x t i*(z (t,Sum.inr (Sum.inl (e j)))*Cc x t (e k)) +
    A x t i*(B x t (e j)*z (t,Sum.inr (Sum.inr (e k)))))).symm
end ResearchVerification.Friedland.FourSliceReused
namespace ResearchVerification.Friedland.FourSliceReused
open Set
open scoped Topology Nat
lemma ceiling (m : ℕ) (hm : 3 ≤ m) : 4*m^2 ⌈/⌉ (2*m+2) = 2*m-1 := by
  have hd : 0 < 2*m+2 := by omega
  have hprev : 2*m-2+2=2*m := by omega
  have num : 4*m^2=(2*m+2)*(2*m-2)+4 := by
    nlinarith [congrArg (fun x : ℕ => (2*m+2)*x) hprev]
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hd).mpr
    rw [num,show 2*m-1=2*m-2+1 by omega,Nat.mul_succ]
    omega
  · by_contra! h
    have hsmall : 4*m^2 ⌈/⌉ (2*m+2) ≤ 2*m-2 := by omega
    have hh := (ceilDiv_le_iff_le_mul hd).mp hsmall
    omega
end ResearchVerification.Friedland.FourSliceReused
namespace ResearchVerification.Friedland.FourSliceReused
theorem official_four (m : ℕ) (hm : 3 ≤ m) :
    SquareWidthAnchors.BoundedSquare 4 m := by
  apply GenericSquareGrowth.bounded_of_spans
  have hceil : SquareWidthAnchors.expected 4 m=2*m-1 := by
    unfold SquareWidthAnchors.expected
    rw [show 4*m*m=4*m^2 by ring,show 4+m+m-2=2*m+2 by omega]
    exact ceiling m hm
  rw [hceil]
  exact spans_of_blocks m hm base_witness border_witness
end ResearchVerification.Friedland.FourSliceReused
end

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.H1 := by
  intro a m _ hm _ he _ _ _ hs
  rcases hs with rfl | rfl
  · exact ResearchVerification.Friedland.ThreeSliceAllWidths.official_three m hm he
  · exact ResearchVerification.Friedland.FourSliceReused.official_four m (by omega)
