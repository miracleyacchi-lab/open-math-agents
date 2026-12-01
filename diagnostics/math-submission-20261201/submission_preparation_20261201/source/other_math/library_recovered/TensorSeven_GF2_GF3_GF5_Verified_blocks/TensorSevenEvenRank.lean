import Mathlib

/-!
# Exact expected-rank formula for the even 7 x m x m family

For m = 2*k with k >= 14, the dimension-count ceiling is 7*k - 8.
This is a purely arithmetic ingredient for a possible two-coordinate
block-growth proof. It does not provide the tangent-space witnesses.
-/

namespace TensorSevenEvenRank

private theorem nat_formula (k : ℕ) (hk : 14 ≤ k) :
    7 * (2*k) * (2*k) ⌈/⌉ (7 + 2*k + 2*k - 2) = 7*k - 8 := by
  have hd : 7 + 2*k + 2*k - 2 = 4*k+5 := by omega
  rw [hd]
  have hp : 0 < 4*k+5 := by omega
  have he8 : (7*k-8)+8 = 7*k := by omega
  have he9 : (7*k-9)+9 = 7*k := by omega
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hp).mpr
    have hmul := congrArg (fun v : ℕ => v*(4*k+5)) he8
    nlinarith [hmul]
  · by_contra hn
    have hlt : (7*(2*k)*(2*k) ⌈/⌉ (4*k+5)) ≤ 7*k-9 := by omega
    have hmul := congrArg (fun v : ℕ => v*(4*k+5)) he9
    have hbound := (ceilDiv_le_iff_le_mul hp).mp hlt
    nlinarith [hmul]

/-- For every even m >= 28, adding two dimensions increases the expected
rank by exactly seven. -/
theorem even_increment (k : ℕ) (hk : 14 ≤ k) :
    7*(2*(k+1))*(2*(k+1)) ⌈/⌉ (7+2*(k+1)+2*(k+1)-2) =
      (7*(2*k)*(2*k) ⌈/⌉ (7+2*k+2*k-2)) + 7 := by
  rw [nat_formula (k+1) (by omega), nat_formula k hk]
  omega

end TensorSevenEvenRank
