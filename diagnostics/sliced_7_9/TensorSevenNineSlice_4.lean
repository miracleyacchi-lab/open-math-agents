import TensorSevenNineCore

namespace OMA.TensorSevenNine

/-! All 81 rows with fixed first tensor index i=4. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem slice_column_4 :
    ∀ j k : Fin 9, ∀ col : Fin 625,
      tangent ((4 : Fin 7), j, k) (colEquiv.symm col) =
        intBit ((colWord col.val).testBit
          (rowEquiv ((4 : Fin 7),j,k)).val) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem slice_inverse_4 :
    ∀ j k : Fin 9,
      xorColumns colWord (rightMask (rowEquiv ((4 : Fin 7),j,k)).val) 625 =
        2 ^ (rowEquiv ((4 : Fin 7),j,k)).val := by
  decide +kernel

end OMA.TensorSevenNine
