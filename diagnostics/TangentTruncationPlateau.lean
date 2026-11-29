/-!
# Exact one-axis truncation and critical-rank plateaus

Append this file after the UNMODIFIED upstream
reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean,
with its original R1 module available. No new axioms or weaker targets.

The theorem drops the last tensor axis of a surjective tangent
configuration; it does not assert that the required longer
configuration exists for arbitrary a,b,c.
-/

namespace SixSliceTensor

/-- Restrict the third factor and project the tensor target from c+1
coordinates to c. This preserves tangent-space spanning with the SAME
number r of rank-one summands. -/
theorem spans_drop_last_third {a b c r : ℕ}
    (hs : Spans a b (c+1) r) : Spans a b c r := by
  obtain ⟨x,y,z,hspan⟩ := hs
  refine ⟨x,y,(fun t k => z t k.castSucc),?_⟩
  intro T
  let T' : Fin a → Fin b → Fin (c+1) → ℂ := fun i j k =>
    if h : k.val < c then T i j ⟨k.val,h⟩ else 0
  obtain ⟨u,v,w,hw⟩ := hspan T'
  refine ⟨u,v,(fun t k => w t k.castSucc),?_⟩
  intro i j k
  have hT : T' i j k.castSucc = T i j k := by
    simp only [T', Fin.val_castSucc, dif_pos k.isLt]
    congr 1
    apply Fin.ext
    rfl
  have hk := hw i j k.castSucc
  simpa only [hT] using hk

/-- The second factor can be truncated analogously. -/
theorem spans_drop_last_second {a b c r : ℕ}
    (hs : Spans a (b+1) c r) : Spans a b c r := by
  obtain ⟨x,y,z,hspan⟩ := hs
  refine ⟨x,(fun t j => y t j.castSucc),z,?_⟩
  intro T
  let T' : Fin a → Fin (b+1) → Fin c → ℂ := fun i j k =>
    if h : j.val < b then T i ⟨j.val,h⟩ k else 0
  obtain ⟨u,v,w,hw⟩ := hspan T'
  refine ⟨u,(fun t j => v t j.castSucc),w,?_⟩
  intro i j k
  have hT : T' i j.castSucc k = T i j k := by
    simp only [T', Fin.val_castSucc, dif_pos j.isLt]
    congr 1
    apply Fin.ext
    rfl
  have hj := hw i j.castSucc k
  simpa only [hT] using hj

/-- If the dimension-count ceiling does not change between c and c+1,
the next-width tangent spanning hypothesis proves the ORIGINAL
Friedland IsGenericRank statement at width c. -/
theorem generic_rank_of_third_axis_plateau
    (a b c : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hplateau :
      a*b*c ⌈/⌉ (a+b+c-2) =
      a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2))
    (hnext : Spans a b (c+1)
      (a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2))) :
    Arxiv.«0805.3777».IsGenericRank [a,b,c]
      (a*b*c ⌈/⌉ (a+b+c-2)) := by
  have hcurrent : Spans a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
    simpa only [hplateau] using spans_drop_last_third hnext
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    a b c ha hab hbc (CriticalReduction.bounded_of_witness hcurrent)

/-- More generally, a witness at the right endpoint of a constant-rank
interval proves each interior format by repeated coordinate truncation. -/
theorem spans_drop_many_third {a b c d r : ℕ}
    (hcd : c ≤ d) (hs : Spans a b d r) :
    Spans a b c r := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hcd
  induction t with
  | zero =>
      simpa only [Nat.add_zero] using hs
  | succ t ih =>
      have hnext : Spans a b (c+t) r :=
        spans_drop_last_third (c:=c+t) (by
          simpa only [Nat.add_succ] using hs)
      exact ih hnext

#print axioms SixSliceTensor.spans_drop_last_third
#print axioms SixSliceTensor.spans_drop_last_second
#print axioms SixSliceTensor.generic_rank_of_third_axis_plateau
#print axioms SixSliceTensor.spans_drop_many_third

end SixSliceTensor
