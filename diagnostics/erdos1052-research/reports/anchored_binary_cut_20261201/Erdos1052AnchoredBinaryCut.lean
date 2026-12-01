import Mathlib

/- Elementary arithmetic candidates only. Not yet kernel checked. -/
namespace Erdos1052AnchoredBinaryCut

theorem signed_anchor_step (M B : ℤ) (hM : 2 ≤ M) (hB : 3 ≤ |B|) :
    3 ≤ |M * B - 1| := by
  by_cases hb : 0 ≤ B
  · rw [abs_of_nonneg hb] at hB
    have hm : 2 * B ≤ M * B := mul_le_mul_of_nonneg_right hM hb
    have hp : 0 ≤ M * B - 1 := by linarith
    rw [abs_of_nonneg hp]
    linarith
  · have hb' : B ≤ 0 := le_of_lt (lt_of_not_ge hb)
    rw [abs_of_nonpos hb'] at hB
    have hm : M * B ≤ 2 * B := mul_le_mul_of_nonpos_right hM hb'
    have hp : M * B - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hp]
    linarith

theorem grouped_step (S K Y h m : ℕ) (hh : h ≤ Y + 1 + S + K) :
    S + m*h + (K+m) + Y + 2 ≤ (m+1)*(S+K+Y+2) := by
  have hs := Nat.mul_le_mul_left m hh
  calc
    _ ≤ S + m*(Y+1+S+K) + (K+m) + Y + 2 := by omega
    _ = _ := by ring

#print axioms signed_anchor_step
#print axioms grouped_step
end Erdos1052AnchoredBinaryCut
