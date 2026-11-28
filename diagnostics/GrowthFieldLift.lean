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
