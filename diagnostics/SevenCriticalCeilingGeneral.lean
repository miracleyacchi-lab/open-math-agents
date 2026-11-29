import Mathlib

/-!
# Eventually affine critical ceiling for every fixed number of tensor slices

The exact critical ceiling is eventually affine with slope a for each
parity class of the two equal dimensions, providing the arithmetic input
for width-two tensor-growth arguments. This file does not prove that the
required base or border tangent witnesses exist.
-/

namespace OMA.EventualCeiling

private lemma ceiling_between {n d q : ℕ}
    (hd : 0 < d) (hlo : d*q < n) (hhi : n ≤ d*(q+1)) :
    n ⌈/⌉ d = q+1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hhi) ?_
  by_contra! h
  have hq : n ⌈/⌉ d ≤ q := by omega
  exact (not_le_of_gt hlo) ((ceilDiv_le_iff_le_mul hd).mp hq)

/-- For sufficiently large m relative to a, critical rank is floor of
the affine part of the rational dimension count, plus one. -/
theorem eventual_ceil (a m : ℕ) (ha : 3 ≤ a) (ham : a ≤ m)
    (hlarge : a*(a-2)^2 < 2*m+(a-2)) :
    a*m*m ⌈/⌉ (a+2*m-2) =
      (a*(2*m-(a-2)))/4 + 1 := by
  let b := a-2
  let d := 2*m+b
  let n := a*(2*m-b)
  let q := n/4
  let s := n%4
  have hb : 0 < b := by dsimp [b]; omega
  have hmb : b ≤ 2*m := by dsimp [b]; omega
  have hdpos : 0 < d := by dsimp [d]; omega
  have hden : a+2*m-2 = d := by dsimp [d,b]; omega
  have hbound : a*b*b < d := by
    simpa [b,d,pow_two,mul_assoc] using hlarge
  have hn : n = 4*q+s := by
    dsimp [q,s]
    omega
  have hs3 : s ≤ 3 := by
    dsimp [s]
    omega
  have hpos : 0 < a*b*b := by positivity
  have hdexpr : 2*m+b = (2*m-b)+2*b := by omega
  have hid : 4*(a*m*m) = n*d + a*b*b := by
    dsimp [n,d]
    calc
      4*(a*m*m) = a*(2*m)*(2*m) := by ring
      _ = a*((2*m-b)+b)*((2*m-b)+b) := by
        simp [Nat.sub_add_cancel hmb]
      _ = a*(2*m-b)*((2*m-b)+2*b)+a*b*b := by ring
      _ = a*(2*m-b)*(2*m+b)+a*b*b := by rw [hdexpr]
  have hid2 : 4*(a*m*m) = (4*q+s)*d+a*b*b := by
    calc
      _ = n*d+a*b*b := hid
      _ = (4*q+s)*d+a*b*b := by rw [hn]
  have hlo : d*q < a*m*m := by
    have ht : 0 < s*d+a*b*b := by omega
    nlinarith [hid2]
  have hhi : a*m*m ≤ d*(q+1) := by
    have hsd : s*d ≤ 3*d := Nat.mul_le_mul_right d hs3
    have ht : s*d+a*b*b < 4*d := by omega
    nlinarith [hid2]
  rw [hden]
  change (a*m*m) ⌈/⌉ d = q+1
  exact ceiling_between hdpos hlo hhi

/-- For every a≥3 the critical dimension-count ceiling eventually
increases by exactly a when the equal dimensions increase by 2. -/
theorem eventual_step (a m : ℕ) (ha : 3 ≤ a) (ham : a ≤ m)
    (hlarge : a*(a-2)^2 < 2*m+(a-2)) :
    a*(m+2)*(m+2) ⌈/⌉ (a+2*(m+2)-2) =
      (a*m*m ⌈/⌉ (a+2*m-2)) + a := by
  have hlarge' : a*(a-2)^2 < 2*(m+2)+(a-2) := by omega
  rw [eventual_ceil a (m+2) ha (by omega) hlarge',
      eventual_ceil a m ha ham hlarge]
  have hk : 2*(m+2)-(a-2) = (2*m-(a-2))+4 := by omega
  rw [hk, Nat.mul_add]
  omega

/-- Once past the threshold, every further width-two step adds exactly a
to the dimension-count ceiling. The induction has no finite-case
exceptions or unproved tensor-witness hypotheses. -/
theorem eventual_iteration (a m t : ℕ) (ha : 3 ≤ a) (ham : a ≤ m)
    (hlarge : a*(a-2)^2 < 2*m+(a-2)) :
    a*(m+2*t)*(m+2*t) ⌈/⌉ (a+2*(m+2*t)-2) =
      (a*m*m ⌈/⌉ (a+2*m-2)) + a*t := by
  induction t with
  | zero =>
      simp
  | succ t ih =>
      have hmt : a ≤ m+2*t := by omega
      have hlarge_t : a*(a-2)^2 < 2*(m+2*t)+(a-2) := by omega
      have hs := eventual_step a (m+2*t) ha hmt hlarge_t
      have hshift : m+2*(t+1) = (m+2*t)+2 := by omega
      rw [hshift, hs, ih]
      ring

#print axioms OMA.EventualCeiling.eventual_ceil
#print axioms OMA.EventualCeiling.eventual_iteration
#print axioms OMA.EventualCeiling.eventual_step

end OMA.EventualCeiling
