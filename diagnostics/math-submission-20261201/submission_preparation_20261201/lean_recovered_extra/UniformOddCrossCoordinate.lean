import Mathlib.Data.Complex.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The cross sector of the odd-width construction.
This proves the explicit sparse coordinate action before its remaining
finite-index reindexing into the original ArmSpan polynomial matrix. -/
namespace OMA.UniformOddGrid

abbrev Long (H : Type) := H ⊕ (H ⊕ Unit)
abbrev Side (H : Type) := H ⊕ Unit
abbrev PairArm {H : Type} (i : H) :=
  {z : Bool × Side H // z ≠ (false, Sum.inl i)}

def sideX {H : Type} : Side H → Long H
  | .inl x => .inl x
  | .inr z => .inr (.inr z)

def central {H : Type} (w : Long H → ℂ) (b : Bool) (k : Long H) : ℂ :=
  if b = false then w k else 0

def armValue {H : Type} [DecidableEq H] (i : H)
    (v : PairArm i → ℂ) (b : Bool) (k : Side H) : ℂ :=
  if h : (b,k) ≠ (false, Sum.inl i) then v ⟨(b,k),h⟩ else 0

def leftArm {H : Type} [DecidableEq H] (i : H)
    (u : Bool → H → ℂ) (v : PairArm i → ℂ) (b : Bool) : Long H → ℂ
  | .inl x => u b x
  | .inr y => armValue i v b y

def rightArm {H : Type} [DecidableEq H] (j : H)
    (u : PairArm j → ℂ) (v : Bool → H → ℂ) (b : Bool) : Long H → ℂ
  | .inl x => armValue j u b (.inl x)
  | .inr (.inl y) => v b y
  | .inr (.inr z) => armValue j u b (.inr z)

def singleArm {H : Type} (u v : H → ℂ) : Long H → ℂ
  | .inl x => u x
  | .inr (.inl y) => v y
  | .inr (.inr _) => 0

/-- Each arm-supported row can be filled independently. The one missing row
in each mixed cell and in the singleton cell is filled by a different
coordinate of the same central long-axis variation. No dimension counting
or genericity argument is required for this cross-sector witness. -/
theorem cross_coordinate_action {H : Type} [DecidableEq H]
    (TA TB : H → Bool → Long H → ℂ) (TS : Long H → ℂ) :
    ∃ w : Long H → ℂ,
    ∃ uA : H → Bool → H → ℂ, ∃ vA : ∀ i : H, PairArm i → ℂ,
    ∃ uB : ∀ j : H, PairArm j → ℂ, ∃ vB : H → Bool → H → ℂ,
    ∃ uS vS : H → ℂ,
      (∀ i b k, TA i b k = leftArm i (uA i) (vA i) b k + central w b k) ∧
      (∀ j b k, TB j b k = rightArm j (uB j) (vB j) b k + central w b k) ∧
      (∀ k, TS k = singleArm uS vS k + w k) := by
  let w : Long H → ℂ := fun
    | .inl j => TB j false (.inl j)
    | .inr (.inl i) => TA i false (.inr (.inl i))
    | .inr (.inr z) => TS (.inr (.inr z))
  let RA := fun i b k => TA i b k - central w b k
  let RB := fun j b k => TB j b k - central w b k
  refine ⟨w, fun i b x => RA i b (.inl x),
    fun i z => RA i z.val.1 (.inr z.val.2),
    fun j z => RB j z.val.1 (sideX z.val.2),
    fun j b y => RB j b (.inr (.inl y)),
    fun x => TS (.inl x) - w (.inl x),
    fun y => TS (.inr (.inl y)) - w (.inr (.inl y)), ?_, ?_, ?_⟩
  · intro i b k
    cases k with
    | inl x => simp [leftArm, RA]
    | inr y =>
      by_cases h : (b,y) ≠ (false, Sum.inl i)
      · simp [leftArm, armValue, h, RA]
      · have he : (b,y) = (false, Sum.inl i) := not_ne_iff.mp h
        have hb : b = false := congrArg Prod.fst he
        have hy : y = Sum.inl i := congrArg Prod.snd he
        subst b
        subst y
        simp [leftArm, armValue, central, w]
  · intro j b k
    cases k with
    | inl x =>
      by_cases h : (b, (Sum.inl x : Side H)) ≠ (false, Sum.inl j)
      · simp [rightArm, armValue, h, sideX, RB]
      · have he : (b, (Sum.inl x : Side H)) = (false, Sum.inl j) := not_ne_iff.mp h
        have hb : b = false := congrArg Prod.fst he
        have hx : x = j := Sum.inl.inj (congrArg Prod.snd he)
        subst b
        subst x
        simp [rightArm, armValue, central, w]
    | inr z =>
      cases z with
      | inl y => simp [rightArm, RB]
      | inr t => simp [rightArm, armValue, sideX, RB]
  · intro k
    cases k with
    | inl x => simp [singleArm]
    | inr z =>
      cases z with
      | inl y => simp [singleArm]
      | inr t => simp [singleArm, w]

#print axioms cross_coordinate_action
end OMA.UniformOddGrid
