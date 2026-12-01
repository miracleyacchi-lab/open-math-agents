import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Exact 2×2×3 arm gadget over the integers. The rows are (k,i,j);
the columns are (U arm, i) followed by (V arm,j). -/
namespace OMA.UniformOddGrid

private def ub : Array (Array ℤ) := #[#[0,1],#[1,1],#[1,0]]
private def uc : Array (Array ℤ) := #[#[1,1,1],#[1,1,0],#[1,0,1]]
private def va : Array (Array ℤ) := #[#[1,0],#[1,1],#[0,1]]
private def vc : Array (Array ℤ) := #[#[0,0,1],#[0,1,0],#[1,0,0]]

def pairThreeA : Matrix (Fin 12) (Fin 12) ℤ := fun r s =>
  let k := r.val / 4
  let i := (r.val / 2) % 2
  let j := r.val % 2
  if s.val < 6 then
    if s.val % 2 = i then (ub[s.val/2]?.getD #[])[j]?.getD 0 *
      (uc[s.val/2]?.getD #[])[k]?.getD 0 else 0
  else
    if s.val % 2 = j then (va[(s.val-6)/2]?.getD #[])[i]?.getD 0 *
      (vc[(s.val-6)/2]?.getD #[])[k]?.getD 0 else 0

def pairThreeB : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0,0,0,0,-1,1,1,-1,0,0,0,1;
     0,0,0,0,0,0,0,0,0,0,0,1;
     0,1,0,0,1,-1,-1,1,0,0,0,-1;
     0,1,0,0,0,-1,0,1,0,0,0,-1;
     1,-1,0,0,-1,1,1,-1,0,0,0,1;
     0,0,0,0,0,0,0,0,0,0,1,0;
     -1,1,0,0,1,-1,-1,1,1,0,0,-1;
     0,0,0,0,1,-1,-1,1,0,1,0,-1;
     0,-1,0,0,0,1,1,-1,0,0,0,1;
     0,-1,0,0,0,1,0,0,0,0,0,0;
     0,-1,1,0,0,1,0,-1,0,0,-1,1;
     0,-1,0,1,0,1,0,-1,0,0,0,0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem pairThree_right_inverse : pairThreeA * pairThreeB = 1 := by
  have h : ∀ ij : Fin 12 × Fin 12, (pairThreeA * pairThreeB) ij.1 ij.2 =
      (1 : Matrix (Fin 12) (Fin 12) ℤ) ij.1 ij.2 := by
    decide +kernel
  exact Matrix.ext fun i j => h (i, j)

theorem pairThree_complex_surj :
    Function.Surjective (pairThreeA.map (Int.castRingHom ℂ)).mulVec := by
  have h : pairThreeA.map (Int.castRingHom ℂ) * pairThreeB.map (Int.castRingHom ℂ) = 1 := by
    rw [← Matrix.map_mul, pairThree_right_inverse]
    simp
  intro y
  refine ⟨(pairThreeB.map (Int.castRingHom ℂ)).mulVec y, ?_⟩
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

#print axioms pairThree_right_inverse
#print axioms pairThree_complex_surj

end OMA.UniformOddGrid
