/-!
# Uniform near-critical rectangular family, not merely finitely many cases.

Append after the original R1.H2.R2 reduction, then the independent
BoundedToPrivateSpans and TangentTruncationPlateau lemmas. The upstream
private boundary_witness has not been modified or re-axiomatized.
-/

namespace SixSliceTensor

/-- Algebraic heart of the critical-neighborhood argument.
If B=c+d and B>d*(s+1), then the dimension-count critical rank
of the tensor with ab=B+s+1 is exactly B+1. -/
theorem ceiling_in_near_critical_band
    (B c d s : ℕ) (hpos : 0 < c+s)
    (hcs : c+d=B) (hband : d*(s+1)<B) :
    (B+s+1)*c ⌈/⌉ (c+s) = B+1 := by
  have hlow : d*s < c := by
    nlinarith [hcs,hband]
  have hbs : B*s = (c+d)*s :=
    congrArg (fun n : ℕ => n*s) hcs.symm
  have hl : (c+s)*B < (B+s+1)*c := by
    nlinarith [hlow,hbs]
  have hcb : c≤B := by omega
  have hsc : s*c ≤ s*B := Nat.mul_le_mul_left s hcb
  have hu : (B+s+1)*c ≤ (c+s)*(B+1) := by
    nlinarith [hsc]
  refine le_antisymm ((ceilDiv_le_iff_le_mul hpos).mpr hu) ?_
  by_contra h
  have hq : (B+s+1)*c ⌈/⌉ (c+s) ≤ B := by omega
  exact (not_le_of_gt hl) ((ceilDiv_le_iff_le_mul hpos).mp hq)

/-- The entire near-critical strip has the SAME predicted rank as its
known extreme boundary, for *every* ordered a,b,c satisfying the
explicit numerical band condition. -/
theorem critical_ceiling_near_boundary
    (a b c : ℕ) (ha : 3≤a) (hab : a≤b)
    (hbc : b≤c) (hc : c≤(a-1)*(b-1))
    (hband :
      ((a-1)*(b-1)-c)*(a+b-1)<(a-1)*(b-1)) :
    a*b*c ⌈/⌉ (a+b+c-2) = (a-1)*(b-1)+1 := by
  let B : ℕ := (a-1)*(b-1)
  let d : ℕ := B-c
  let s : ℕ := a+b-2
  have ha1 : a-1+1=a := by omega
  have hb1 : b-1+1=b := by omega
  have hprod : a*b=B+s+1 := by
    dsimp [B,s]
    calc
      a*b = ((a-1)+1)*((b-1)+1) := by rw [ha1,hb1]
      _ = (a-1)*(b-1)+(a-1)+(b-1)+1 := by ring
      _ = (a-1)*(b-1)+(a+b-2)+1 := by omega
  have hcs : c+d=B := by dsimp [d]; omega
  have hden : a+b+c-2=c+s := by dsimp [s]; omega
  have hpos : 0<c+s := by omega
  have hbnd : d*(s+1)<B := by
    dsimp [d,s,B]
    have hsum : (a+b-2)+1=a+b-1 := by omega
    simpa only [hsum] using hband
  rw [hprod,hden]
  exact ceiling_in_near_critical_band B c d s hpos hcs hbnd

/-- The exact unchanged upstream boundary witness and projection give
the original FormalConjectures generic-rank equality in an INFINITE
near-critical subfamily, not merely a finite list of examples. -/
theorem generic_rank_near_critical
    (a b c : ℕ) (ha : 3≤a) (hab : a≤b)
    (hbc : b≤c) (hc : c≤(a-1)*(b-1))
    (hband :
      ((a-1)*(b-1)-c)*(a+b-1)<(a-1)*(b-1)) :
    Arxiv.«0805.3777».IsGenericRank [a,b,c]
      (a*b*c ⌈/⌉ (a+b+c-2)) := by
  let B : ℕ := (a-1)*(b-1)
  have hb : 3≤b := by omega
  have hBpos : 0<B := by
    dsimp [B]
    exact Nat.mul_pos (by omega) (by omega)
  have hb0 : (B-B)*(a+b-1)<B := by simpa using hBpos
  have hbrank : a*b*B ⌈/⌉ (a+b+B-2)=B+1 :=
    critical_ceiling_near_boundary a b B ha hab (by omega) (by omega) hb0
  have hcrank : a*b*c ⌈/⌉ (a+b+c-2)=B+1 :=
    critical_ceiling_near_boundary a b c ha hab hbc hc hband
  have hBounded := SixSliceBoundary.boundary_witness
    (a:=a) (b:=b) (c:=B) ha hb (by rfl)
  have hBoundary : Spans a b B
      (a*b*B ⌈/⌉ (a+b+B-2)) :=
    spans_of_bounded_witness hBounded
  have hshort : Spans a b c (B+1) := by
    have hs := spans_drop_many_third (a:=a) (b:=b)
      (c:=c) (d:=B) hc hBoundary
    simpa only [hbrank] using hs
  have hs : Spans a b c
      (a*b*c ⌈/⌉ (a+b+c-2)) := by
    simpa only [hcrank] using hshort
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    a b c ha hab hbc (CriticalReduction.bounded_of_witness hs)

#print axioms SixSliceTensor.ceiling_in_near_critical_band
#print axioms SixSliceTensor.critical_ceiling_near_boundary
#print axioms SixSliceTensor.generic_rank_near_critical
end SixSliceTensor
