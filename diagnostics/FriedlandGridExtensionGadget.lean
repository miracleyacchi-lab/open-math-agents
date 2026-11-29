import Mathlib

/-!
# A 16×16 exact GF(3) gadget for a uniform 4-plus-3 grid extension

The 16 new target rows have first two axes each of length two and
four fresh coordinates along the third axis. The columns consist of
four special intersection-point variations and three new grid groups,
each supplying two U and two V variation columns.

The rows are directly recomputed from the factors in the adjacent
pure-Python verifier; the finite matrix identity is checked by Lean.
-/

namespace OMA.FriedlandGridExtension

private def matrixRows : Array ℕ := #[1122095, 662667, 9638208, 9697293, 3367414, 1949349, 28875051, 29052945, 488, 39372, 4822596, 4822632, 4861, 2190, 14349159, 14351364]
private def inverseRows : Array ℕ := #[34963569, 35488449, 4481891, 4363793, 26874504, 24748092, 32794834, 24210090, 26874188, 27438102, 413388, 17518679, 4671803, 11952238, 2388932, 40114318]

private def ternary (A : Array ℕ) (i j : ℕ) : ZMod 3 :=
  ((A[i]?.getD 0 / (3^j)) % 3 : ZMod 3)

private def M : Matrix (Fin 16) (Fin 16) (ZMod 3) :=
  fun i j => ternary matrixRows i.val j.val

private def R : Matrix (Fin 16) (Fin 16) (ZMod 3) :=
  fun i j => ternary inverseRows i.val j.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact_gadget_inverse : M*R=1 := by
  decide +kernel

/-- An explicit nonzero determinant over GF(3) and hence full row rank
over the complex numbers is certified by the exact right inverse. -/
theorem gadget_surjective :
    Function.Surjective M.mulVec := by
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨R,exact_gadget_inverse⟩

#print axioms exact_gadget_inverse
#print axioms gadget_surjective

end OMA.FriedlandGridExtension
