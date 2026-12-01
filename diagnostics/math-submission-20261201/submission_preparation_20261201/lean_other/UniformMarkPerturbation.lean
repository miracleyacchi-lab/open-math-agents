import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.ByContra

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Recovered nonzero polynomial specialization of a finite matrix.
Verification is recorded separately. This is not the full restricted tangent theorem. -/
namespace OMA.UniformMarkPerturbation
open MvPolynomial

/-- An injective specialization at zero gives an injective specialization away from zero. -/
theorem nonzero_specialization {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial Unit ℂ))
    (h0 : Function.Injective (M.map (eval (fun _ : Unit => (0 : ℂ)))).mulVec) :
    ∃ t : ℂ, t ≠ 0 ∧ Function.Injective (M.map (eval (fun _ : Unit => t))).mulVec := by
  classical
  let A := M.map (eval (fun _ : Unit => (0 : ℂ)))
  have hi : Function.Injective A.mulVecLin := h0
  have size := LinearMap.finrank_range_of_inj hi
  change A.rank = Module.finrank ℂ (J → ℂ) at size
  rw [← Matrix.rank_transpose] at size
  have onto : Function.Surjective A.transpose.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq size)
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  let N := M.transpose * B.map (C : ℂ →+* MvPolynomial Unit ℂ)
  have spec (p : Unit → ℂ) :
      eval p N.det = ((M.map (eval p)).transpose * B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial Unit ℂ)).map (eval p) = B := by
      ext i j
      simp [Matrix.map_apply]
    change eval p (M.transpose * B.map (C : ℂ →+* MvPolynomial Unit ℂ)).det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hb]
    rfl
  have nz : N.det ≠ 0 := by
    have hs := spec (fun _ : Unit => (0 : ℂ))
    change eval (fun _ : Unit => (0 : ℂ)) N.det = (A.transpose * B).det at hs
    rw [hB,Matrix.det_one] at hs
    intro hz
    rw [hz,map_zero] at hs
    exact zero_ne_one hs
  let P := X () * N.det
  have pNZ : P ≠ 0 := mul_ne_zero (X_ne_zero _) nz
  obtain ⟨p,hp⟩ : ∃ p : Unit → ℂ, eval p P ≠ 0 := by
    by_contra! hn
    exact pNZ (MvPolynomial.funext fun x => by rw [hn x,map_zero])
  have hp' : p () * eval p N.det ≠ 0 := by simpa [P] using hp
  have ht : p () ≠ 0 := (mul_ne_zero_iff.mp hp').1
  have hn : eval p N.det ≠ 0 := (mul_ne_zero_iff.mp hp').2
  rw [spec] at hn
  have onto' : Function.Surjective ((M.map (eval p)).transpose * B).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  have ontoT : Function.Surjective (M.map (eval p)).transpose.mulVec := by
    intro y
    obtain ⟨u,hu⟩ := onto' y
    exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩
  obtain ⟨D,hD⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp ontoT
  have hleft : D.transpose * (M.map (eval p)) = 1 := by
    have h := congrArg Matrix.transpose hD
    simpa [Matrix.transpose_mul] using h
  have hpconst : p = fun _ : Unit => p () := by
    funext x
    cases x
    rfl
  refine ⟨p (),ht,?_⟩
  rw [← hpconst]
  intro u v huv
  have h := congrArg D.transpose.mulVec huv
  simpa only [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec] using h

end OMA.UniformMarkPerturbation

#print axioms OMA.UniformMarkPerturbation.nonzero_specialization
