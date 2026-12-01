/-!
# All even 3-slice squares follow from an exact 3×4 base and 3×4→6 border.

This is a CONDITIONAL implication in the original private SixSliceTensor
predicate, not an assumption that the two finite certificates passed Lean.
The (3,odd,odd) defective exceptions are deliberately not included.
-/
namespace SixSliceTensor

private theorem three_even_ceil_between {n d q : ℕ}
    (hd : 0 < d) (hl : d*q < n) (hu : n ≤ d*(q+1)) :
    n ⌈/⌉ d = q+1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hu) ?_
  by_contra h
  have hq : n ⌈/⌉ d ≤ q := by omega
  exact (not_le_of_gt hl) ((ceilDiv_le_iff_le_mul hd).mp hq)

/-- The exact dimension-count ceiling for all even square formats 3×m×m,
m≥4, not just a sample of finite dimensions. -/
theorem three_even_square_ceiling (t : ℕ) :
    3*(4+2*t)*(4+2*t) ⌈/⌉ (3+(4+2*t)+(4+2*t)-2) = 6+3*t := by
  rw [show 3+(4+2*t)+(4+2*t)-2=9+4*t by omega]
  have hd : 0 < 9+4*t := by omega
  have hl : (9+4*t)*(5+3*t) < 3*(4+2*t)*(4+2*t) := by nlinarith
  have hu : 3*(4+2*t)*(4+2*t) ≤ (9+4*t)*(6+3*t) := by nlinarith
  have h := three_even_ceil_between
    (n:=3*(4+2*t)*(4+2*t)) (d:=9+4*t) (q:=5+3*t)
    hd hl (by simpa only [show 5+3*t+1=6+3*t by omega] using hu)
  omega

/-- The original private growth construction proves the predicted rank
on *every* even square width from two explicit finite hypotheses. -/
theorem three_even_square_spans_of_seeds
    (base : Spans 3 4 4 6) (border : Border 3 4 2 6 3)
    (t : ℕ) :
    Spans 3 (4+2*t) (4+2*t) (6+3*t) := by
  have hc : Cross 3 2 3 := OMA.CrossSmall.crossAll 3 (by decide)
  exact grow 3 4 2 6 3 t base border hc

/-- Exact bounded integer-grid witness expected by the upstream Friedland
reduction, without using floating point or altering the rank bound. -/
theorem three_even_square_bounded_of_seeds
    (base : Spans 3 4 4 6) (border : Border 3 4 2 6 3)
    (t : ℕ) :
    let m := 4+2*t
    let r := 3*m*m ⌈/⌉ (3+m+m-2)
    let D := 2*(3*m*m)+1
    ∃ x : Fin r → Fin 3 → Fin D,
      ∃ y z : Fin r → Fin m → Fin D,
      ∀ T : Fin 3 → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin 3 → ℂ,
        ∃ v w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ s,
              (u s i * (((y s j).val : ℂ) * ((z s k).val : ℂ)) +
               ((x s i).val : ℂ) * (v s j * ((z s k).val : ℂ)) +
               ((x s i).val : ℂ) * (((y s j).val : ℂ) * w s k)) := by
  dsimp only
  rw [three_even_square_ceiling]
  exact CriticalReduction.bounded_of_witness
    (three_even_square_spans_of_seeds base border t)

/-- Entire even 3-slice square family, as the exact original
FormalConjectures IsGenericRank predicate. Finite hypotheses are explicit. -/
theorem three_even_square_generic_rank_of_seeds
    (base : Spans 3 4 4 6) (border : Border 3 4 2 6 3)
    (t : ℕ) :
    Arxiv.«0805.3777».IsGenericRank [3,4+2*t,4+2*t] (6+3*t) := by
  have hw := three_even_square_bounded_of_seeds base border t
  have hg := OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    3 (4+2*t) (4+2*t) (by decide) (by omega) (by omega) hw
  simpa only [three_even_square_ceiling] using hg

#print axioms three_even_square_ceiling
#print axioms three_even_square_spans_of_seeds
#print axioms three_even_square_bounded_of_seeds
#print axioms three_even_square_generic_rank_of_seeds
end SixSliceTensor
