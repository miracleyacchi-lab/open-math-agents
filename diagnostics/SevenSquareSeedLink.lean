/-!
Link the exactly unchanged seven-slice target of the new reduction to the
already kernel-verified conditional finite-seed closure. The twelve seed
hypotheses are EXPLICIT assumptions, not claimed results.
-/
namespace OMA.SevenSquareSeedLink

theorem seven_child_of_seeds
    (s7 : SixSliceTensor.Spans 7 7 7 19)
    (s8 : SixSliceTensor.Spans 7 8 8 22)
    (s9 : SixSliceTensor.Spans 7 9 9 25)
    (b9 : SixSliceTensor.Border 7 9 2 25 7)
    (s15 : SixSliceTensor.Spans 7 15 15 45)
    (b15 : SixSliceTensor.Border 7 15 2 45 7)
    (s85 : SixSliceTensor.Spans 7 85 85 289)
    (b85 : SixSliceTensor.Border 7 85 2 289 7)
    (s10 : SixSliceTensor.Spans 7 10 10 28)
    (b10 : SixSliceTensor.Border 7 10 2 28 7)
    (s28 : SixSliceTensor.Spans 7 28 28 90)
    (b28 : SixSliceTensor.Border 7 28 2 90 7) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H1 := by
  change ∀ m : ℕ, 7 ≤ m →
    let r := 7*m*m ⌈/⌉ (7+m+m-2)
    let D := 2*(7*m*m)+1
    ∃ x : Fin r → Fin 7 → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin 7 → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin 7 → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))
  exact SixSliceTensor.seven_square_bounded_of_seeds
    s7 s8 s9 b9 s15 b15 s85 b85 s10 b10 s28 b28

theorem remaining_square_target_of_seeds
    (s7 : SixSliceTensor.Spans 7 7 7 19)
    (s8 : SixSliceTensor.Spans 7 8 8 22)
    (s9 : SixSliceTensor.Spans 7 9 9 25)
    (b9 : SixSliceTensor.Border 7 9 2 25 7)
    (s15 : SixSliceTensor.Spans 7 15 15 45)
    (b15 : SixSliceTensor.Border 7 15 2 45 7)
    (s85 : SixSliceTensor.Spans 7 85 85 289)
    (b85 : SixSliceTensor.Border 7 85 2 289 7)
    (s10 : SixSliceTensor.Spans 7 10 10 28)
    (b10 : SixSliceTensor.Border 7 10 2 28 7)
    (s28 : SixSliceTensor.Spans 7 28 28 90)
    (b28 : SixSliceTensor.Border 7 28 2 90 7)
    (other : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1.H2 :=
  OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.main
    (seven_child_of_seeds s7 s8 s9 b9 s15 b15 s85 b85 s10 b10 s28 b28) other

#print axioms seven_child_of_seeds
#print axioms remaining_square_target_of_seeds
end OMA.SevenSquareSeedLink
