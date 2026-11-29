/-!
# All 5×5×c with 5≤c≤16 from eight exactly stated tangent seeds

This deduction is independent of how each explicit GF(3) seed is proved.
No finite witness is assumed silently: each one is a named parameter.
Compile together with the UNMODIFIED upstream R1.H2.R2 private Spans
and the symbolic coordinate truncation lemma.
-/

namespace SixSliceTensor

theorem five_five_rectangular_spans_of_seeds
    (s5  : Spans 5 5 5 10)
    (s6  : Spans 5 5 6 11)
    (s7  : Spans 5 5 7 12)
    (s8  : Spans 5 5 8 13)
    (s10 : Spans 5 5 10 14)
    (s12 : Spans 5 5 12 15)
    (s14 : Spans 5 5 14 16)
    (s16 : Spans 5 5 16 17)
    (c : ℕ) (hc : 5 ≤ c) (hmax : c ≤ 16) :
    Spans 5 5 c (5*5*c ⌈/⌉ (5+5+c-2)) := by
  interval_cases c
  · simpa only [show 5*5*5 ⌈/⌉ (5+5+5-2) = 10 by decide] using s5
  · simpa only [show 5*5*6 ⌈/⌉ (5+5+6-2) = 11 by decide] using s6
  · simpa only [show 5*5*7 ⌈/⌉ (5+5+7-2) = 12 by decide] using s7
  · simpa only [show 5*5*8 ⌈/⌉ (5+5+8-2) = 13 by decide] using s8
  · have hs := spans_drop_last_third (a:=5) (b:=5) (c:=9) (r:=14) s10
    simpa only [show 5*5*9 ⌈/⌉ (5+5+9-2) = 14 by decide] using hs
  · simpa only [show 5*5*10 ⌈/⌉ (5+5+10-2) = 14 by decide] using s10
  · have hs := spans_drop_last_third (a:=5) (b:=5) (c:=11) (r:=15) s12
    simpa only [show 5*5*11 ⌈/⌉ (5+5+11-2) = 15 by decide] using hs
  · simpa only [show 5*5*12 ⌈/⌉ (5+5+12-2) = 15 by decide] using s12
  · have hs := spans_drop_last_third (a:=5) (b:=5) (c:=13) (r:=16) s14
    simpa only [show 5*5*13 ⌈/⌉ (5+5+13-2) = 16 by decide] using hs
  · simpa only [show 5*5*14 ⌈/⌉ (5+5+14-2) = 16 by decide] using s14
  · have hs := spans_drop_last_third (a:=5) (b:=5) (c:=15) (r:=17) s16
    simpa only [show 5*5*15 ⌈/⌉ (5+5+15-2) = 17 by decide] using hs
  · simpa only [show 5*5*16 ⌈/⌉ (5+5+16-2) = 17 by decide] using s16

/-- The exact original FormalConjectures predicate (not merely an upper bound),
for every five-by-five format in the admissible critical range. -/
theorem five_five_rectangular_generic_rank_of_seeds
    (s5  : Spans 5 5 5 10)
    (s6  : Spans 5 5 6 11)
    (s7  : Spans 5 5 7 12)
    (s8  : Spans 5 5 8 13)
    (s10 : Spans 5 5 10 14)
    (s12 : Spans 5 5 12 15)
    (s14 : Spans 5 5 14 16)
    (s16 : Spans 5 5 16 17)
    (c : ℕ) (hc : 5 ≤ c) (hmax : c ≤ 16) :
    Arxiv.«0805.3777».IsGenericRank [5,5,c]
      (5*5*c ⌈/⌉ (5+5+c-2)) := by
  have hs := five_five_rectangular_spans_of_seeds
    s5 s6 s7 s8 s10 s12 s14 s16 c hc hmax
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    5 5 c (by decide) (by decide) hc
    (CriticalReduction.bounded_of_witness hs)

#print axioms five_five_rectangular_spans_of_seeds
#print axioms five_five_rectangular_generic_rank_of_seeds
end SixSliceTensor
