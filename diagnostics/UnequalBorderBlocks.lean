import Mathlib

/-! Generic unequal-block quotient assembly. The finite hypotheses are
explicit: the local row transformations must be injective, selected old
columns must map to an inclusion, and the residual map must be onto.
No finite certificate is assumed to be proved here. -/
namespace OMA.UnequalBorderBlocks

variable {F : Type*} [Field F]
variable {G : Type*} {D O : G → Type*} {N C : Type*}
variable [∀ g, Fintype (D g)] [∀ g, Fintype (O g)] [Fintype N]

theorem solve_blocks
    (P : ∀ g, Matrix (D g ⊕ O g) (O g) F)
    (L : ∀ g, Matrix (D g ⊕ O g) (D g ⊕ O g) F)
    (E : ∀ g, Matrix (D g ⊕ O g) N F)
    (H : Matrix C N F)
    (hL : ∀ g, Function.Injective (L g).mulVec)
    (hP : ∀ g u, (L g).mulVec ((P g).mulVec u) =
      Sum.elim (fun _ : D g => 0) u)
    (hs : ∀ (b : ∀ g, D g → F) (c : C → F), ∃ z : N → F,
      (∀ g d, ((L g * E g).mulVec z) (.inl d) = b g d) ∧
      H.mulVec z = c)
    (b : ∀ g, (D g ⊕ O g) → F) (c : C → F) :
    ∃ u : ∀ g, O g → F, ∃ z : N → F,
      (∀ g, (P g).mulVec (u g) + (E g).mulVec z = b g) ∧
      H.mulVec z = c := by
  obtain ⟨z,hz,hc⟩ := hs (fun g d => (L g).mulVec (b g) (.inl d)) c
  let w (g : G) := (L g).mulVec (b g - (E g).mulVec z)
  have hdiff (g : G) :
      w g = (L g).mulVec (b g) - (L g).mulVec ((E g).mulVec z) := by
    funext i
    change (∑ j, L g i j * (b g j - (E g).mulVec z j)) =
      (∑ j, L g i j * b g j) - (∑ j, L g i j * (E g).mulVec z j)
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hw0 (g : G) (d : D g) : w g (.inl d) = 0 := by
    rw [hdiff, Pi.sub_apply, Matrix.mulVec_mulVec, hz, sub_self]
  refine ⟨fun g o => w g (.inr o), z, ?_, hc⟩
  intro g
  have he : (P g).mulVec (fun o => w g (.inr o)) = b g - (E g).mulVec z := by
    apply hL g
    rw [hP]
    change Sum.elim (fun _ : D g => 0) (fun o => w g (.inr o)) = w g
    funext i
    rcases i with d | o
    · exact (hw0 g d).symm
    · rfl
  rw [he, sub_add_cancel]

/-- A single residual matrix encodes the deficits, even when block sizes
and ranks differ. The center uses the same shared unknowns. -/
def residual
    (L : ∀ g, Matrix (D g ⊕ O g) (D g ⊕ O g) F)
    (E : ∀ g, Matrix (D g ⊕ O g) N F)
    (H : Matrix C N F) :
    Matrix ((Σ g, D g) ⊕ C) N F :=
  fun r j => match r with
    | .inl ⟨g,d⟩ => (L g * E g) (.inl d) j
    | .inr c => H c j

theorem residual_solves
    (L : ∀ g, Matrix (D g ⊕ O g) (D g ⊕ O g) F)
    (E : ∀ g, Matrix (D g ⊕ O g) N F)
    (H : Matrix C N F)
    (hs : Function.Surjective (residual L E H).mulVec)
    (b : ∀ g, D g → F) (c : C → F) :
    ∃ z : N → F,
      (∀ g d, ((L g * E g).mulVec z) (.inl d) = b g d) ∧
      H.mulVec z = c := by
  let target : ((Σ g, D g) ⊕ C) → F :=
    fun r => match r with
      | .inl ⟨g,d⟩ => b g d
      | .inr i => c i
  obtain ⟨z,hz⟩ := hs target
  refine ⟨z,?_,?_⟩
  · intro g d
    have h := congrFun hz (.inl ⟨g,d⟩)
    simpa [residual, target, Matrix.mulVec, dotProduct] using h
  · funext i
    have h := congrFun hz (.inr i)
    simpa [residual, target, Matrix.mulVec, dotProduct] using h

#print axioms solve_blocks
#print axioms residual_solves
end OMA.UnequalBorderBlocks
