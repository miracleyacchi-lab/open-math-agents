import Mathlib

/-!
# Exact critical-rank ceiling for all odd 7-slice squares m = 15 + 2*t

This is an arithmetic theorem, independent of tensor existence.
The first 35 odd square formats have the linear ceiling 45+7*t,
but from m=85 onward it is 44+7*t instead.
-/

namespace OMA.SevenOddCeiling

private theorem ceiling_from_bounds {n d q : ℕ}
    (hd : 0 < d) (hlo : d*q < n) (hhi : n ≤ d*(q+1)) :
    n ⌈/⌉ d = q+1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hhi) ?_
  by_contra hn
  have hq : n ⌈/⌉ d ≤ q := by omega
  exact (not_le_of_gt hlo) ((ceilDiv_le_iff_le_mul hd).mp hq)

/-- Up to 7×83×83, the dimension-count ceiling increases by exactly
seven for each two-coordinate extension starting at width fifteen. -/
theorem early (t : ℕ) (ht : t ≤ 34) :
    7*(15+2*t)*(15+2*t) ⌈/⌉ (7+2*(15+2*t)-2) = 45+7*t := by
  have hd : 0 < 35+4*t := by omega
  have hlo :
      (35+4*t)*(44+7*t) < 7*(15+2*t)*(15+2*t) := by
    nlinarith
  have hhi :
      7*(15+2*t)*(15+2*t) ≤ (35+4*t)*(45+7*t) := by
    nlinarith
  have eqd : 7+2*(15+2*t)-2=35+4*t := by omega
  rw [eqd]
  have hh := ceiling_from_bounds
    (n:=7*(15+2*t)*(15+2*t)) (d:=35+4*t) (q:=44+7*t)
    hd hlo (by
      have hs : 44+7*t+1 = 45+7*t := by omega
      simpa only [hs] using hhi)
  omega

/-- At width 85 and beyond the dimension-count ceiling is exactly one
smaller than the naive +7-per-two-axes construction from width fifteen. -/
theorem late (t : ℕ) (ht : 35 ≤ t) :
    7*(15+2*t)*(15+2*t) ⌈/⌉ (7+2*(15+2*t)-2) = 44+7*t := by
  have hd : 0 < 35+4*t := by omega
  have hlo :
      (35+4*t)*(43+7*t) < 7*(15+2*t)*(15+2*t) := by
    nlinarith
  have hhi :
      7*(15+2*t)*(15+2*t) ≤ (35+4*t)*(44+7*t) := by
    nlinarith
  have eqd : 7+2*(15+2*t)-2=35+4*t := by omega
  rw [eqd]
  have hh := ceiling_from_bounds
    (n:=7*(15+2*t)*(15+2*t)) (d:=35+4*t) (q:=43+7*t)
    hd hlo (by
      have hs : 43+7*t+1 = 44+7*t := by omega
      simpa only [hs] using hhi)
  omega

/-- Exact closed form, valid for all odd square side-lengths >= 15. -/
theorem full (t : ℕ) :
    7*(15+2*t)*(15+2*t) ⌈/⌉ (7+2*(15+2*t)-2) =
      if t ≤ 34 then 45+7*t else 44+7*t := by
  split_ifs with h
  · exact early t h
  · exact late t (by omega)

#print axioms OMA.SevenOddCeiling.early
#print axioms OMA.SevenOddCeiling.late
#print axioms OMA.SevenOddCeiling.full

end OMA.SevenOddCeiling
