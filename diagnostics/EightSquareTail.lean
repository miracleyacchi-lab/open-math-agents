
namespace SixSliceTensor

private lemma eight_ceiling_between {n d q : ℕ}
    (hd : 0 < d) (hlo : d*q < n) (hhi : n ≤ d*(q+1)) :
    n ⌈/⌉ d = q+1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hhi) ?_
  by_contra! h
  exact (not_le_of_gt hlo) ((ceilDiv_le_iff_le_mul hd).mp (show n ⌈/⌉ d ≤ q by omega))

theorem eight_odd_tail_rank (t : ℕ) :
    8*(33+2*t)*(33+2*t) ⌈/⌉ (8+(33+2*t)+(33+2*t)-2) = 121+8*t := by
  rw [show 8+(33+2*t)+(33+2*t)-2=72+4*t by omega]
  convert eight_ceiling_between (n:=8*(33+2*t)*(33+2*t)) (d:=72+4*t) (q:=120+8*t)
    (by omega) (by nlinarith) (by nlinarith) using 1 <;> omega

theorem eight_even_tail_rank (t : ℕ) :
    8*(34+2*t)*(34+2*t) ⌈/⌉ (8+(34+2*t)+(34+2*t)-2) = 125+8*t := by
  rw [show 8+(34+2*t)+(34+2*t)-2=74+4*t by omega]
  convert eight_ceiling_between (n:=8*(34+2*t)*(34+2*t)) (d:=74+4*t) (q:=124+8*t)
    (by omega) (by nlinarith) (by nlinarith) using 1 <;> omega

/-- Conditional tail: literal private growth theorem, no weakening of
the target. Seeds and borders still need to be supplied. -/
theorem eight_square_tail_of_seeds
    (s33 : Spans 8 33 33 121) (b33 : Border 8 33 2 121 8)
    (s34 : Spans 8 34 34 125) (b34 : Border 8 34 2 125 8)
    (m : ℕ) (hm : 33 ≤ m) :
    Spans 8 m m (8*m*m ⌈/⌉ (8+m+m-2)) := by
  have hc : Cross 8 2 8 := OMA.CrossSmall.crossAll 8 (by decide)
  by_cases ho : m % 2 = 1
  · let t := (m-33)/2
    have he : m=33+2*t := by dsimp [t]; omega
    rw [he,eight_odd_tail_rank]
    exact grow 8 33 2 121 8 t s33 b33 hc
  · let t := (m-34)/2
    have he : m=34+2*t := by dsimp [t]; omega
    rw [he,eight_even_tail_rank]
    exact grow 8 34 2 125 8 t s34 b34 hc

#print axioms eight_odd_tail_rank
#print axioms eight_even_tail_rank
#print axioms eight_square_tail_of_seeds
end SixSliceTensor
