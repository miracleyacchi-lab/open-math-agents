import Mathlib

/-! Solve a 34-block boundary quotient by a 62-row residual map.
The first coordinate of each augmented local solve must vanish. -/
namespace OMA.Border85Blocks
abbrev F := ZMod 11
abbrev Group := Fin 34
abbrev LocalRow := Fin 35
abbrev LocalOld := Fin 34
abbrev New := Fin 77
abbrev Center := Fin 28
abbrev Residual := Fin 62

def residual (L : Group → Matrix LocalRow LocalRow F)
    (E : Group → Matrix LocalRow New F) (H : Matrix Center New F) :
    Matrix Residual New F :=
  fun r j => if h : r.val < 34 then (L ⟨r.val,h⟩ * E ⟨r.val,h⟩) 0 j
    else H ⟨r.val-34, by omega⟩ j

theorem solve_blocks
    (A L : Group → Matrix LocalRow LocalRow F)
    (E : Group → Matrix LocalRow New F) (H : Matrix Center New F)
    (hA : ∀ g, A g * L g = 1)
    (hs : Function.Surjective (residual L E H).mulVec)
    (b : Group → LocalRow → F) (c : Center → F) :
    ∃ u : Group → LocalOld → F, ∃ z : New → F,
      (∀ g, (A g).mulVec (Fin.cases 0 (u g)) + (E g).mulVec z = b g) ∧
      H.mulVec z = c := by
  let target : Residual → F := fun r =>
    if h : r.val < 34 then (L ⟨r.val,h⟩).mulVec (b ⟨r.val,h⟩) 0
    else c ⟨r.val-34,by omega⟩
  obtain ⟨z,hz⟩ := hs target
  have hz0 (g : Group) : ((L g * E g).mulVec z) 0 = (L g).mulVec (b g) 0 := by
    have hv := congrFun hz (⟨g.val,by omega⟩ : Residual)
    simpa [Matrix.mulVec, dotProduct, residual, target, g.isLt] using hv
  have hzc : H.mulVec z = c := by
    funext i
    have hi : ¬ 34+i.val < 34 := by omega
    have he : 34+i.val-34 = i.val := by omega
    have hv := congrFun hz (⟨34+i.val,by omega⟩ : Residual)
    simpa [Matrix.mulVec, dotProduct, residual, target, hi, he] using hv
  let w (g : Group) := (L g).mulVec (b g - (E g).mulVec z)
  have hw0 (g : Group) : w g 0 = 0 := by
    have hh : w g = (L g).mulVec (b g) - (L g).mulVec ((E g).mulVec z) := by
      funext i
      change (∑ j, L g i j * (b g j - (E g).mulVec z j)) =
        (∑ j, L g i j * b g j) - (∑ j, L g i j * (E g).mulVec z j)
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hh, Pi.sub_apply, Matrix.mulVec_mulVec, hz0, sub_self]
  have hw (g : Group) : (A g).mulVec (w g) = b g - (E g).mulVec z := by
    change (A g).mulVec ((L g).mulVec (b g - (E g).mulVec z)) = _
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  refine ⟨fun g i => w g i.succ, z, ?_, hzc⟩
  intro g
  have he : (Fin.cases 0 (fun i : LocalOld => w g i.succ) : LocalRow → F) = w g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hw0]
    · simp
  rw [he, hw, sub_add_cancel]

#print axioms solve_blocks

/-- Restore the eliminated short-coordinate-zero arm using its independent
long-axis variation. No rank assumption beyond the stated quotient identity. -/
theorem restore_arms
    (P0 P1 : Group → LocalOld → LocalRow → F)
    (Q0 Q1 : Group → New → LocalRow → F)
    (s : Group → LocalRow → F)
    (H : Matrix Center New F)
    (hq : ∀ b : Group → LocalRow → F, ∀ c : Center → F,
      ∃ u : Group → LocalOld → F, ∃ z : New → F,
        (∀ g r, (∑ j, (P1 g j r - s g r * P0 g j r) * u g j) +
          (∑ j, (Q1 g j r - s g r * Q0 g j r) * z j) = b g r) ∧
        H.mulVec z = c)
    (b0 b1 : Group → LocalRow → F) (c : Center → F) :
    ∃ u : Group → LocalOld → F, ∃ z : New → F, ∃ w : Group → LocalRow → F,
      (∀ g r, (∑ j, P0 g j r * u g j) + (∑ j, Q0 g j r * z j) +
        w g r = b0 g r) ∧
      (∀ g r, (∑ j, P1 g j r * u g j) + (∑ j, Q1 g j r * z j) +
        s g r * w g r = b1 g r) ∧ H.mulVec z = c := by
  obtain ⟨u,z,hu,hz⟩ := hq (fun g r => b1 g r - s g r * b0 g r) c
  let w : Group → LocalRow → F := fun g r =>
    b0 g r - ((∑ j, P0 g j r * u g j) + (∑ j, Q0 g j r * z j))
  refine ⟨u,z,w,?_,?_,hz⟩
  · intro g r
    dsimp [w]
    ring
  · intro g r
    have h := hu g r
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
    dsimp [w]
    linear_combination h

#print axioms restore_arms

end OMA.Border85Blocks
