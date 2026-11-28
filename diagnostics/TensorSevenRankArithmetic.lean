import Mathlib

/-!
Critical dimension-count ceilings for 7×m×m.
These are arithmetic lemmas only; geometric tangent spanning is separate.
Lean kernel check is pending for this source.
-/

namespace TensorSevenRankArithmetic

/-- Even m=2k, k≥14: critical ceiling is exactly 7k−8. -/
theorem even_formula (k : ℕ) (hk : 14 ≤ k) :
    7*(2*k)*(2*k) ⌈/⌉ (7+2*k+2*k-2) = 7*k-8 := by
  have hd : 7+2*k+2*k-2 = 4*k+5 := by omega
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

/-- Odd m=2k+1 with 14≤k≤41: the critical ceiling is 7k−4. -/
theorem odd_before_85 (k : ℕ) (hk : 14 ≤ k) (hu : k ≤ 41) :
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

/-- Odd m=2k+1 with k≥42: the critical ceiling drops to 7k−5. -/
theorem odd_from_85 (k : ℕ) (hk : 42 ≤ k) :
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

/-- The rank ceiling increases by 6, not 7, from m=83 to m=85. -/
theorem exceptional_jump :
    7*85*85 ⌈/⌉ (7+85+85-2) =
      (7*83*83 ⌈/⌉ (7+83+83-2)) + 6 := by
  decide +kernel

end TensorSevenRankArithmetic
