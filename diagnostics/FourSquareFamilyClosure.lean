/-!
# Complete 4 x m x m square-family closure from four exact finite seeds

The four explicit finite certificates are independently reproducible in
certify_four_square_all_seeds.py. The general implication below uses the
UNMODIFIED private SixSliceTensor.Spans, Border and grow of upstream R1.H2.R2,
and the previously verified Cross(a,2,a) for a=4.

This module proves only a deduction from the four finite hypotheses.
Their integer-field computation is not treated as a Lean axiom.
-/

namespace SixSliceTensor

private lemma four_ceiling_between {n d q : ℕ}
    (hd : 0 < d) (hl : d*q < n) (hu : n ≤ d*(q+1)) :
    n ⌈/⌉ d = q+1 := by
  refine le_antisymm ((ceilDiv_le_iff_le_mul hd).mpr hu) ?_
  by_contra h
  have hq : n ⌈/⌉ d ≤ q := by omega
  exact (not_le_of_gt hl) ((ceilDiv_le_iff_le_mul hd).mp hq)

/-- For every m≥4, the critical four-slice square rank is 2*m-1.
This is a genuinely all-m arithmetic lemma, not finite enumeration. -/
theorem four_square_ceiling (m : ℕ) (hm : 4 ≤ m) :
    4*m*m ⌈/⌉ (4+m+m-2) = 2*m-1 := by
  have hd : 0 < 2*m+2 := by omega
  have hsub : (2*m-2)+2 = 2*m := by omega
  have hnum : (2*m+2)*(2*m-2)+4 = 4*m*m := by
    nlinarith [hsub]
  have hlo : (2*m+2)*(2*m-2) < 4*m*m := by omega
  have hhi : 4*m*m ≤ (2*m+2)*((2*m-2)+1) := by
    calc
      4*m*m = (2*m+2)*(2*m-2)+4 := hnum.symm
      _ ≤ (2*m+2)*(2*m-2)+(2*m+2) :=
        Nat.add_le_add_left (by omega : 4 ≤ 2*m+2) _
      _ = (2*m+2)*((2*m-2)+1) := by ring
  have hden : 4+m+m-2 = 2*m+2 := by omega
  rw [hden]
  have hceil := four_ceiling_between
    (n:=4*m*m) (d:=2*m+2) (q:=2*m-2) hd hlo hhi
  omega

/-- All even and odd square widths m≥4 are covered by the two seed
and boundary pairs, with exactly the dimension-count number of points. -/
theorem four_square_spans_of_seeds
    (s4 : Spans 4 4 4 7)
    (b4 : Border 4 4 2 7 4)
    (s5 : Spans 4 5 5 9)
    (b5 : Border 4 5 2 9 4)
    (m : ℕ) (hm : 4 ≤ m) :
    Spans 4 m m (4*m*m ⌈/⌉ (4+m+m-2)) := by
  have hc : Cross 4 2 4 := OMA.CrossSmall.crossAll 4 (by decide)
  by_cases heven : m % 2 = 0
  · let t := (m-4)/2
    have heq : m=4+2*t := by dsimp [t]; omega
    rw [heq, four_square_ceiling (4+2*t) (by omega)]
    have hr : 2*(4+2*t)-1 = 7+4*t := by omega
    rw [hr]
    exact grow 4 4 2 7 4 t s4 b4 hc
  · let t := (m-5)/2
    have heq : m=5+2*t := by dsimp [t]; omega
    rw [heq, four_square_ceiling (5+2*t) (by omega)]
    have hr : 2*(5+2*t)-1 = 9+4*t := by omega
    rw [hr]
    exact grow 4 5 2 9 4 t s5 b5 hc

/-- The original finite-integer-grid witness of Friedland's reduction
follows for every four-slice square format from the four seed statements. -/
theorem four_square_bounded_of_seeds
    (s4 : Spans 4 4 4 7)
    (b4 : Border 4 4 2 7 4)
    (s5 : Spans 4 5 5 9)
    (b5 : Border 4 5 2 9 4)
    (m : ℕ) (hm : 4 ≤ m) :
    let r := 4*m*m ⌈/⌉ (4+m+m-2)
    let D := 2*(4*m*m)+1
    ∃ x : Fin r → Fin 4 → Fin D,
      ∃ y z : Fin r → Fin m → Fin D,
      ∀ T : Fin 4 → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin 4 → ℂ,
        ∃ v w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t,
              (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
               ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
               ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  exact CriticalReduction.bounded_of_witness
    (four_square_spans_of_seeds s4 b4 s5 b5 m hm)

/-- The exact original FormalConjectures generic-rank predicate for every
4×m×m, m≥4, assuming only the four finite seed/border predicates. -/
theorem four_square_generic_rank_of_seeds
    (s4 : Spans 4 4 4 7)
    (b4 : Border 4 4 2 7 4)
    (s5 : Spans 4 5 5 9)
    (b5 : Border 4 5 2 9 4)
    (m : ℕ) (hm : 4 ≤ m) :
    Arxiv.«0805.3777».IsGenericRank [4,m,m] (2*m-1) := by
  have h := OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    4 m m (by decide) (by omega) (by omega)
      (four_square_bounded_of_seeds s4 b4 s5 b5 m hm)
  simpa only [four_square_ceiling m hm] using h

#print axioms SixSliceTensor.four_square_ceiling
#print axioms SixSliceTensor.four_square_spans_of_seeds
#print axioms SixSliceTensor.four_square_bounded_of_seeds
#print axioms SixSliceTensor.four_square_generic_rank_of_seeds

end SixSliceTensor
