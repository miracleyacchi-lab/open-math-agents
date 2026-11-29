import Mathlib

/-!
# Exact 27×27 modular grid-growth gadget

This fixed GF(3) right inverse is independently reconstructed from
four explicit new group vectors and the distinguished old point
A0=(0,2,2), B0=(2,2,2). It grows the already accepted
8×33×33 grid-cell proof by 3 new first-mode coordinates and four
new grid groups. The finite gadget theorem does NOT by itself
establish the all-t symbolic block induction.
-/

namespace OMA.FriedlandGridExtensionD3

private def matrixRows : Array ℕ := #[20935094679,
  14880348,
  10490113899,
  62805186405,
  43046748,
  31467153834,
  188415537939,
  129671658,
  94402522791,
  401887495,
  565649857173,
  31886469,
  1205369587,
  1696944788625,
  86095800,
  3616044931,
  5090835960111,
  261471249,
  21724599493,
  420901275,
  10484268057,
  65172919789,
  1248355155,
  31424113386,
  195518567881,
  3749848185,
  94281891741]
private def inverseRows : Array ℕ := #[4349852744050,
  5159671968716,
  1509275651699,
  5370695676679,
  7536754022705,
  1696012326099,
  3114244111308,
  1509156258917,
  1132817523698,
  5370695669642,
  3990709693122,
  3097699672520,
  3114244106745,
  3775800442676,
  6027646185776,
  5370695669652,
  3114244118672,
  3114244113748,
  4763503258490,
  6586818649029,
  2507280891435,
  12,
  5370695682096,
  5370695664276,
  4768152245306,
  1624989099708,
  5704485398586]

private def ternary (arr : Array ℕ) (i j : ℕ) : ZMod 3 :=
  (((arr[i]?.getD 0) / (3^j)) % 3 : ZMod 3)

private def M : Matrix (Fin 27) (Fin 27) (ZMod 3) :=
  fun i j => ternary matrixRows i.val j.val

private def R : Matrix (Fin 27) (Fin 27) (ZMod 3) :=
  fun i j => ternary inverseRows i.val j.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact_gadget_inverse : M*R=1 := by
  decide +kernel

theorem gadget_surjective :
    Function.Surjective M.mulVec := by
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨R,exact_gadget_inverse⟩

#print axioms exact_gadget_inverse
#print axioms gadget_surjective
end OMA.FriedlandGridExtensionD3
