import Mathlib

/-!
Arithmetic only: expected dimension-count rank of the odd seven-slice
square family, including the exceptional increase of six at m=83 -> 85.
This is a candidate Lean proof, not yet typechecked by the Lean kernel.
It does not establish tangent spanning.
-/

namespace TensorSevenOddRank

/-- For `m = 2*k+1`, the lower-range ceiling is `7*k-4`. -/
theorem before_transition (k : ℕ) (hk : 14 ≤ k) (hupper : k ≤ 41) :
    7*(2*k+1)*(2*k+1) ⌈/⌉ (7+(2*k+1)+(2*k+1)-2) = 7*k-4 := by
  have hd : 7+(2*k+1)+(2*k+1)-2 = 4*k+7 := by omega
  rw [hd]
  have hp : 0 < 4*k+7 := by omega
  have h4 : (7*k-4)+4 = 7*k := by omega
  have h5 : (7*k-5)+5 = 7*k := by omega
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hp).mpr
    have heq := congrArg (fun v : ℕ => (4*k+7)*v) h4
    nlinarith [heq]
  · by_contra hn
    have hsmall : 7*(2*k+1)*(2*k+1) ⌈/⌉ (4*k+7) ≤ 7*k-5 := by omega
    have hb := (ceilDiv_le_iff_le_mul hp).mp hsmall
    have heq := congrArg (fun v : ℕ => (4*k+7)*v) h5
    nlinarith [heq]

/-- From `m = 85` on, the ceiling is one less than the initial pattern. -/
theorem after_transition (k : ℕ) (hk : 42 ≤ k) :
    7*(2*k+1)*(2*k+1) ⌈/⌉ (7+(2*k+1)+(2*k+1)-2) = 7*k-5 := by
  have hd : 7+(2*k+1)+(2*k+1)-2 = 4*k+7 := by omega
  rw [hd]
  have hp : 0 < 4*k+7 := by omega
  have h5 : (7*k-5)+5 = 7*k := by omega
  have h6 : (7*k-6)+6 = 7*k := by omega
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hp).mpr
    have heq := congrArg (fun v : ℕ => (4*k+7)*v) h5
    nlinarith [heq]
  · by_contra hn
    have hsmall : 7*(2*k+1)*(2*k+1) ⌈/⌉ (4*k+7) ≤ 7*k-6 := by omega
    have hb := (ceilDiv_le_iff_le_mul hp).mp hsmall
    have heq := congrArg (fun v : ℕ => (4*k+7)*v) h6
    nlinarith [heq]

/-- Exactly at 83 -> 85 the expected rank increases by 6 rather than 7. -/
theorem exceptional_jump :
    7*85*85 ⌈/⌉ (7+85+85-2) =
      (7*83*83 ⌈/⌉ (7+83+83-2)) + 6 := by
  decide +kernel

end TensorSevenOddRank
