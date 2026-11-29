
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


/-! Scratch-only integration audit: exact same private Spans, Border and grow
as the registered six-slice reduction. No upstream declarations are changed.
The finite hypotheses remain explicit until individually proved. -/
namespace SixSliceTensor

private def SevenRank (m : ℕ) := 7*m*m ⌈/⌉ (7+m+m-2)

private theorem rank_nine_range (t : ℕ) (ht : t < 3) :
    SevenRank (9+2*t) = 25+7*t := by
  interval_cases t <;> decide

private theorem rank_fifteen_range (t : ℕ) (ht : t < 35) :
    SevenRank (15+2*t) = 45+7*t := by
  interval_cases t <;> decide

theorem seven_square_spans_of_seeds
    (s7 : Spans 7 7 7 19) (s8 : Spans 7 8 8 22)
    (s9 : Spans 7 9 9 25) (b9 : Border 7 9 2 25 7)
    (s15 : Spans 7 15 15 45) (b15 : Border 7 15 2 45 7)
    (s85 : Spans 7 85 85 289) (b85 : Border 7 85 2 289 7)
    (s10 : Spans 7 10 10 28) (b10 : Border 7 10 2 28 7)
    (s28 : Spans 7 28 28 90) (b28 : Border 7 28 2 90 7)
    (m : ℕ) (hm : 7 ≤ m) : Spans 7 m m (SevenRank m) := by
  have hc : Cross 7 2 7 := OMA.CrossSmall.crossAll 7 (by decide)
  by_cases h7 : m = 7
  · subst m
    exact s7
  by_cases h8 : m = 8
  · subst m
    exact s8
  by_cases ho : m % 2 = 1
  · by_cases h15 : m < 15
    · let t := (m-9)/2
      have he : m = 9+2*t := by dsimp [t]; omega
      have ht : t < 3 := by omega
      rw [he,rank_nine_range t ht]
      exact grow 7 9 2 25 7 t s9 b9 hc
    · by_cases h85 : m < 85
      · let t := (m-15)/2
        have he : m = 15+2*t := by dsimp [t]; omega
        have ht : t < 35 := by omega
        rw [he,rank_fifteen_range t ht]
        exact grow 7 15 2 45 7 t s15 b15 hc
      · let t := (m-85)/2
        have he : m = 85+2*t := by dsimp [t]; omega
        rw [he]
        unfold SevenRank
        rw [OMA.GrowthFieldLift.odd_tail]
        exact grow 7 85 2 289 7 t s85 b85 hc
  · by_cases h28 : m < 28
    · let t := (m-10)/2
      have he : m = 10+2*t := by dsimp [t]; omega
      have ht : t < 9 := by omega
      rw [he]
      unfold SevenRank
      rw [OMA.GrowthFieldLift.even_midrange t ht]
      exact grow 7 10 2 28 7 t s10 b10 hc
    · let t := (m-28)/2
      have he : m = 28+2*t := by dsimp [t]; omega
      rw [he]
      unfold SevenRank
      rw [OMA.GrowthFieldLift.even_tail]
      exact grow 7 28 2 90 7 t s28 b28 hc

/-- The exact bounded integer witness appearing in the registered parent H1.
No finite seed or border is assumed proved by this conditional theorem. -/
theorem seven_square_bounded_of_seeds
    (s7 : Spans 7 7 7 19) (s8 : Spans 7 8 8 22)
    (s9 : Spans 7 9 9 25) (b9 : Border 7 9 2 25 7)
    (s15 : Spans 7 15 15 45) (b15 : Border 7 15 2 45 7)
    (s85 : Spans 7 85 85 289) (b85 : Border 7 85 2 289 7)
    (s10 : Spans 7 10 10 28) (b10 : Border 7 10 2 28 7)
    (s28 : Spans 7 28 28 90) (b28 : Border 7 28 2 90 7)
    (m : ℕ) (hm : 7 ≤ m) :
    let r := 7*m*m ⌈/⌉ (7+m+m-2)
    let D := 2*(7*m*m)+1
    ∃ x : Fin r → Fin 7 → Fin D, ∃ y z : Fin r → Fin m → Fin D,
      ∀ T : Fin 7 → Fin m → Fin m → ℂ, ∃ u : Fin r → Fin 7 → ℂ,
        ∃ v w : Fin r → Fin m → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ))+
              ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ))+
              ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  exact CriticalReduction.bounded_of_witness
    (seven_square_spans_of_seeds s7 s8 s9 b9 s15 b15 s85 b85 s10 b10 s28 b28 m hm)

#print axioms seven_square_spans_of_seeds
#print axioms seven_square_bounded_of_seeds
end SixSliceTensor
