import Mathlib

/-!
# Exact critical rank staircase, without any geometric assumptions

This file proves the universal arithmetic formula
  r0(a,b,c) = B+1-floor(s*(B+1-c)/(c+s))
in the precise ordered critical range, where
  B=(a-1)*(b-1), s=a+b-2.
This is NOT a proof of the generic-rank conjecture.
-/
namespace OMA.FriedlandStaircase

private theorem ceiling_complement
    (B c s : ℕ) (hc : c ≤ B) (hpos : 0 < c) (hs : 0 < s) :
    (B+s+1)*c ⌈/⌉ (c+s) =
      B+1-(((B+1-c)*s)/(c+s)) := by
  let D : ℕ := c+s
  let X : ℕ := (B+1-c)*s
  let N : ℕ := (B+s+1)*c
  let q : ℕ := X/D
  have hD : 0 < D := by dsimp [D]; omega
  have hN : 0 < N := by
    dsimp [N]
    positivity
  have hsum : (B+1-c)+c=B+1 := by omega
  have hmul : X+c*s=(B+1)*s := by
    dsimp [X]
    calc
      (B+1-c)*s+c*s = ((B+1-c)+c)*s := by ring
      _ = (B+1)*s := congrArg (fun t : ℕ => t*s) hsum
  have htotal : N+X=(B+1)*D := by
    dsimp [N,D]
    nlinarith [hmul]
  have hqlo : q*D ≤ X := Nat.div_mul_le_self X D
  have hqhi : X < (q+1)*D :=
    (Nat.div_lt_iff_lt_mul hD).mp (by dsimp [q]; omega)
  have hqB : q ≤ B := by
    by_contra h
    have hge : B+1 ≤ q := by omega
    have hm := Nat.mul_le_mul_right D hge
    omega
  let r : ℕ := B+1-q
  have hqr : r+q=B+1 := by dsimp [r]; omega
  have hrpos : 0 < r := by dsimp [r]; omega
  have hupper : N ≤ D*r := by
    have heq := congrArg (fun t : ℕ => t*D) hqr
    nlinarith [htotal,hqlo,heq]
  have hrlast : (r-1)+q+1=B+1 := by omega
  have hlower : D*(r-1) < N := by
    have heq := congrArg (fun t : ℕ => t*D) hrlast
    nlinarith [htotal,hqhi,heq]
  have hu : N ⌈/⌉ D ≤ r :=
    (ceilDiv_le_iff_le_mul hD).mpr hupper
  have hl : r ≤ N ⌈/⌉ D := by
    by_contra h
    have hsmall : N ⌈/⌉ D ≤ r-1 := by omega
    have bound := (ceilDiv_le_iff_le_mul hD).mp hsmall
    omega
  change N ⌈/⌉ D = r
  exact le_antisymm hu hl

/-- The exact parameter-count staircase for every ordered critical
Friedland tensor format. Completely general in a,b,c. -/
theorem critical_rank_staircase
    (a b c : ℕ)
    (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ (a-1)*(b-1)) :
    a*b*c ⌈/⌉ (a+b+c-2) =
      (a-1)*(b-1)+1-
        ((((a-1)*(b-1)+1-c)*(a+b-2))/(a+b+c-2)) := by
  let B : ℕ := (a-1)*(b-1)
  let s : ℕ := a+b-2
  have ha1 : a-1+1=a := by omega
  have hb1 : b-1+1=b := by omega
  have hnum : a*b=B+s+1 := by
    dsimp [B,s]
    calc
      a*b = ((a-1)+1)*((b-1)+1) := by rw [ha1,hb1]
      _ = (a-1)*(b-1)+(a-1)+(b-1)+1 := by ring
      _ = (a-1)*(b-1)+(a+b-2)+1 := by omega
  have hden : a+b+c-2=c+s := by dsimp [s]; omega
  have hc' : c≤B := hc
  have hpos : 0<c := by omega
  have hs : 0<s := by dsimp [s]; omega
  rw [hnum,hden]
  exact ceiling_complement B c s hc' hpos hs

#print axioms critical_rank_staircase
end OMA.FriedlandStaircase
