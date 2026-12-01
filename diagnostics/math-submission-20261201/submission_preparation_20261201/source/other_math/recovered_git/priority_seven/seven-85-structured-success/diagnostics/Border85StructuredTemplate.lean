/-! The generated exact GF(11) data checks for the boundary quotient.
Append to Border85BlockAssembly.lean in a scratch file. -/
namespace OMA.Border85Blocks

-- DATA

private def get (a : Array ℕ) (i j : ℕ) : ℕ :=
  (Nat.shiftRight (a[i]?.getD 0) (4*j)) % 16

private def slope (g i : ℕ) : ℕ :=
  (if g<17 then slopeY else slopeZ)[i]?.getD 0
private def oldPoint (g c : ℕ) : ℕ :=
  if g<17 then (c%17)*17+g else (g-17)*17+(c%17)
private def oldAxis (g t k : ℕ) : ℕ :=
  get (if g<17 then oldZ else oldY) t k
private def newAxis (g t k : ℕ) : ℕ :=
  get (if g<17 then newZ else newY) t (5*(g%17)+k)

private def rawM (g r c : ℕ) : ℕ :=
  let t := oldPoint g c
  let i := r/5
  (get oldX t i * oldAxis g t (r%5) *
    (if c<17 then 11-slope g i else 1)) % 11

private def rawAug (g r c : ℕ) : ℕ :=
  if c=0 then if r = complement[g]?.getD 0 then 1 else 0
  else rawM g r (c-1)

private def rawE (g r c : ℕ) : ℕ :=
  let i := r/5
  let t := c/11
  let q := c%11
  let v := newAxis g t (r%5)
  (if q=i then (11+slope g t-slope g i)*v
   else if t=i ∧ q=(if g<17 then 7 else 9) then (11-slope g i)*v
   else if t=i ∧ q=(if g<17 then 8 else 10) then v else 0) % 11

private def rawH (r c : ℕ) : ℕ :=
  let i := r/4
  let j := (r/2)%2
  let k := r%2
  let t := c/11
  let q := c%11
  let y := if j=0 then 1 else slopeY[t]?.getD 0
  let z := if k=0 then 1 else slopeZ[t]?.getD 0
  (if q=i then y*z
    else if t=i ∧ q=7+j then z
    else if t=i ∧ q=9+k then y else 0) % 11

private def rawL (g r c : ℕ) : ℕ := get inverse (35*g+r) c
private def rawS (r c : ℕ) : ℕ :=
  if r<34 then get resData r c else rawH (r-34) c
private def rawT (r c : ℕ) : ℕ := get resInverse r c

private def natDot (n : ℕ) (f g : ℕ → ℕ) : ℕ :=
  ((List.range n).map (fun k => f k * g k)).sum

private theorem list_range_sum_fin (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.val_castSucc, Fin.val_last, ih]

private theorem dot_cast (n : ℕ) (f g : ℕ → ℕ) :
    (natDot n f g : F) = ∑ i : Fin n, (f i.val : F) * (g i.val : F) := by
  rw [natDot, list_range_sum_fin]
  simp only [Nat.cast_sum, Nat.cast_mul]

private def matrixOf (m n : ℕ) (A : ℕ → ℕ → ℕ) : Matrix (Fin m) (Fin n) F :=
  fun i j => (A i.val j.val : F)

private theorem mul_one_of_check (m n : ℕ) (A B : ℕ → ℕ → ℕ)
    (h : ∀ i j : Fin m, natDot n (A i.val) (fun k => B k j.val) % 11 =
      (if i=j then 1 else 0)) :
    matrixOf m n A * matrixOf n m B = 1 := by
  ext i j
  have hh := congrArg (fun x : ℕ => (x : F)) (h i j)
  rw [ZMod.natCast_mod, dot_cast] at hh
  simpa [matrixOf, Matrix.mul_apply, Matrix.one_apply, apply_ite] using hh

-- CHECKS

private def A (g : Group) : Matrix LocalRow LocalRow F := matrixOf 35 35 (rawAug g.val)
private def L (g : Group) : Matrix LocalRow LocalRow F := matrixOf 35 35 (rawL g.val)
private def E (g : Group) : Matrix LocalRow New F := matrixOf 35 77 (rawE g.val)
private def H : Matrix Center New F := matrixOf 28 77 rawH
private def S : Matrix Residual New F := matrixOf 62 77 rawS
private def T : Matrix New Residual F := matrixOf 77 62 rawT

theorem augmented_local_inverses (g : Group) : A g * L g = 1 :=
  mul_one_of_check 35 35 (rawAug g.val) (rawL g.val) (blockChecks g)

theorem residual_inverse : S * T = 1 :=
  mul_one_of_check 62 77 rawS rawT resInvChecks

theorem residual_matches : residual L E H = S := by
  ext r j
  by_cases h : r.val < 34
  · let g : Group := ⟨r.val,h⟩
    have hh := congrArg (fun x : ℕ => (x : F)) (residualChecks g j)
    rw [ZMod.natCast_mod, dot_cast] at hh
    simpa [residual,h,S,matrixOf,rawS,g,Matrix.mul_apply,L,E] using hh
  · simp [residual,h,S,matrixOf,rawS,H]

theorem structured_quotient_surjective (b : Group → LocalRow → F) (c : Center → F) :
    ∃ u : Group → LocalOld → F, ∃ z : New → F,
      (∀ g, (A g).mulVec (Fin.cases 0 (u g)) + (E g).mulVec z = b g) ∧ H.mulVec z = c := by
  apply solve_blocks A L E H augmented_local_inverses
  rw [residual_matches]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨T,residual_inverse⟩

#print axioms augmented_local_inverses
#print axioms residual_inverse
#print axioms residual_matches
#print axioms structured_quotient_surjective
end OMA.Border85Blocks
