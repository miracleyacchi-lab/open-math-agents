import Mathlib

/- Arithmetic candidates only. No kernel execution in this environment. -/
namespace Erdos1052ForestExpansionGap

theorem partial_nonzero (C z : ℤ) (hC : 2 ≤ C) : C * z - 1 ≠ 0 := by
  by_cases hz : z ≤ 0
  · have hh : C * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hz
    omega
  · have hz' : 1 ≤ z := by omega
    have hh : C * 1 ≤ C * z := mul_le_mul_of_nonneg_left hz' (by omega)
    rw [mul_one] at hh
    omega

theorem gap_power_le (b s d k n : ℕ) (hb : 0 < b) (hn : 0 < n)
    (hd : b ^ (s + d) ∣ n) (hu : n ≤ k * b ^ s) : b ^ d ≤ k := by
  have h := (Nat.le_of_dvd hn hd).trans hu
  rw [pow_add] at h
  have hp : 0 < b ^ s := pow_pos hb s
  by_contra! hnot
  have hlt := mul_lt_mul_of_pos_left hnot hp
  exact (not_lt_of_ge h) (by simpa [Nat.mul_comm] using hlt)

#print axioms partial_nonzero
#print axioms gap_power_le
end Erdos1052ForestExpansionGap
