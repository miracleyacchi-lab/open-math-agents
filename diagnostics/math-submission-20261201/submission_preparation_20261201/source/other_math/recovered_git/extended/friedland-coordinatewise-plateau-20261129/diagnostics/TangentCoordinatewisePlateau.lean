/-!
# Coordinatewise restriction of tangent-surjective tensor configurations

A single rank-sharp tangent witness for a larger A×B×C tensor gives a
witness on every smaller a×b×c coordinatewise, whenever the expected
ranks agree. This is an exact mathematical implication in the original
SixSliceTensor.Spans and FormalConjectures.IsGenericRank types.
Append after the unmodified upstream R1.H2.R2 reduction.
-/
namespace SixSliceTensor

/-- Restrict ALL three tensor axes at once, without changing the number
of rank-one summands. In particular, this works for rectangles that are
not on a one-dimensional rank plateau. -/
theorem spans_restrict_all_axes
    {a b c A B C r : ℕ}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hs : Spans A B C r) :
    Spans a b c r := by
  obtain ⟨x,y,z,hspan⟩ := hs
  refine ⟨(fun t i => x t (i.castLE ha)),
          (fun t j => y t (j.castLE hb)),
          (fun t k => z t (k.castLE hc)), ?_⟩
  intro T
  let T' : Fin A → Fin B → Fin C → ℂ := fun i j k =>
    if hi : i.val < a then
      if hj : j.val < b then
        if hk : k.val < c then
          T ⟨i.val,hi⟩ ⟨j.val,hj⟩ ⟨k.val,hk⟩
        else 0
      else 0
    else 0
  obtain ⟨u,v,w,hw⟩ := hspan T'
  refine ⟨(fun t i => u t (i.castLE ha)),
          (fun t j => v t (j.castLE hb)),
          (fun t k => w t (k.castLE hc)), ?_⟩
  intro i j k
  have hT : T' (i.castLE ha) (j.castLE hb)
      (k.castLE hc) = T i j k := by
    simp [T', Fin.ext_iff]
  have he := hw (i.castLE ha) (j.castLE hb) (k.castLE hc)
  simpa only [hT] using he

/-- A coordinatewise larger dimension with the identical critical
rank supplies the exact original generic-rank conclusion at a smaller
ordered format. The larger geometry remains an EXPLICIT hypothesis. -/
theorem generic_rank_of_coordinatewise_plateau
    (a b c A B C : ℕ)
    (hmin : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hrank :
      a*b*c ⌈/⌉ (a+b+c-2) =
      A*B*C ⌈/⌉ (A+B+C-2))
    (hbig : Spans A B C
      (A*B*C ⌈/⌉ (A+B+C-2))) :
    Arxiv.«0805.3777».IsGenericRank [a,b,c]
      (a*b*c ⌈/⌉ (a+b+c-2)) := by
  have hs : Spans a b c
      (a*b*c ⌈/⌉ (a+b+c-2)) := by
    rw [hrank]
    exact spans_restrict_all_axes ha hb hc hbig
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    a b c hmin hab hbc (CriticalReduction.bounded_of_witness hs)

#print axioms spans_restrict_all_axes
#print axioms generic_rank_of_coordinatewise_plateau
end SixSliceTensor
