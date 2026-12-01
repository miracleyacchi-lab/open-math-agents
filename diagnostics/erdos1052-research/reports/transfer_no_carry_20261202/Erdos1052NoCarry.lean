import Mathlib

/- Elementary candidates only; no Lean execution in this runtime. -/
namespace Erdos1052NoCarry

theorem floor_add_no_carry (x y : ℝ)
    (h : (x - (⌊x⌋ : ℝ)) + (y - (⌊y⌋ : ℝ)) < 1) :
    ⌊x+y⌋ = ⌊x⌋ + ⌊y⌋ := by
  apply Int.floor_eq_iff.mpr
  constructor
  · push_cast
    linarith [Int.floor_le x, Int.floor_le y]
  · push_cast
    linarith

theorem pure_gap_no_13 : (134217728 : ℚ)/107377515 < 2147483648/1718013133 := by norm_num

theorem pure_gap_with_31 : (16384 : ℚ)/13107 < 512/403 := by norm_num

theorem pure_gap_with_103_127 : (16384 : ℚ)/13107 < 16384/13081 := by norm_num

theorem pure_gap_with_103 : (524288 : ℚ)/420727 < 2147483648/1718013133 := by norm_num

theorem pure_gap_without_103 : (872415232 : ℚ)/701800275 < 2147483648/1718013133 := by norm_num

#print axioms floor_add_no_carry
#print axioms pure_gap_no_13
#print axioms pure_gap_with_31
#print axioms pure_gap_with_103_127
#print axioms pure_gap_with_103
#print axioms pure_gap_without_103
end Erdos1052NoCarry
