import Mathlib

/-! Research candidate. All fixed factors below are actual tangent factors.
The common centre is the constant-one vector on each short axis. -/
namespace OMA.RectangularGridArms

def ArmSpan {I J W U V : Type} [Fintype U] [Fintype V]
    (p : I → ℂ) (q : J → ℂ) (b : U → J → ℂ) (c : U → W → ℂ)
    (a : V → I → ℂ) (z : V → W → ℂ) : Prop :=
  ∀ T : I → J → W → ℂ, ∃ u : U → I → ℂ, ∃ v : V → J → ℂ,
    ∃ w : W → ℂ, ∀ i j k, T i j k =
      (∑ t, u t i * (b t j * c t k)) +
      (∑ t, a t i * (v t j * z t k)) + p i * (q j * w k)

def longSum {X Y W Z : Type} (x : X → W → ℂ) (y : Y → Z → ℂ) :
    (X ⊕ Y) → (W ⊕ Z) → ℂ
  | .inl u, .inl k => x u k
  | .inr u, .inr k => y u k
  | _, _ => 0

/-- Actual long-coordinate block sum. The central variation splits independently. -/
theorem armSpan_sum {I J W Z U₁ U₂ V₁ V₂ : Type}
    [Fintype U₁] [Fintype U₂] [Fintype V₁] [Fintype V₂]
    {p : I → ℂ} {q : J → ℂ}
    {b₁ : U₁ → J → ℂ} {c₁ : U₁ → W → ℂ}
    {a₁ : V₁ → I → ℂ} {z₁ : V₁ → W → ℂ}
    {b₂ : U₂ → J → ℂ} {c₂ : U₂ → Z → ℂ}
    {a₂ : V₂ → I → ℂ} {z₂ : V₂ → Z → ℂ}
    (h₁ : ArmSpan p q b₁ c₁ a₁ z₁) (h₂ : ArmSpan p q b₂ c₂ a₂ z₂) :
    ArmSpan p q (Sum.elim b₁ b₂) (longSum c₁ c₂)
      (Sum.elim a₁ a₂) (longSum z₁ z₂) := by
  intro T
  obtain ⟨u₁,v₁,w₁,hT₁⟩ := h₁ (fun i j k => T i j (.inl k))
  obtain ⟨u₂,v₂,w₂,hT₂⟩ := h₂ (fun i j k => T i j (.inr k))
  refine ⟨Sum.elim u₁ u₂, Sum.elim v₁ v₂, Sum.elim w₁ w₂, ?_⟩
  intro i j k
  cases k with
  | inl k => simpa [Fintype.sum_sum_type, longSum] using hT₁ i j k
  | inr k => simpa [Fintype.sum_sum_type, longSum] using hT₂ i j k

def basis {I : Type} [DecidableEq I] (x i : I) : ℂ := if x = i then 1 else 0
abbrev Off (e : ℕ) := {t : Fin e × Fin e // t.1 ≠ t.2}
abbrev Nonzero (d : ℕ) [NeZero d] := {i : Fin d // i ≠ 0}

/-- Extreme increment: e long coordinates, e(e-1) U-arms, d-1 V-arms.
An explicit preimage for every tensor, for every d,e, not a finite computation. -/
theorem extreme (d e : ℕ) [NeZero d] :
    ArmSpan (fun _ : Fin d => 1) (fun _ : Fin e => 1)
      (fun (t : Off e) j => basis t.val.1 j)
      (fun (t : Off e) k => basis t.val.2 k)
      (fun (t : Nonzero d) i => basis t.val i)
      (fun (_ : Nonzero d) (_ : Fin e) => 1) := by
  classical
  intro T
  let delta (i : Fin d) (j : Fin e) : ℂ :=
    if i = 0 then 0 else T i j j - T 0 j j
  let u (t : Off e) (i : Fin d) :=
    T i t.val.1 t.val.2 - delta i t.val.1 - T 0 t.val.2 t.val.2
  let v (t : Nonzero d) (j : Fin e) := T t.val j j - T 0 j j
  refine ⟨u,v,fun k => T 0 k k,?_⟩
  intro i j k
  have hU : (∑ t : Off e, u t i * (basis t.val.1 j * basis t.val.2 k)) =
      if h : j = k then 0 else u ⟨(j,k),h⟩ i := by
    by_cases h : j = k
    · subst k
      rw [dif_pos rfl]
      apply Finset.sum_eq_zero
      intro t _
      by_cases h₁ : t.val.1 = j
      · have h₂ : t.val.2 ≠ j := fun h₂ => t.property (h₁.trans h₂.symm)
        simp [basis,h₁,h₂]
      · simp [basis,h₁]
    · rw [dif_neg h]
      let t₀ : Off e := ⟨(j,k),h⟩
      rw [Finset.sum_eq_single t₀]
      · simp [t₀,basis]
      · intro t _ ht
        by_cases h₁ : t.val.1 = j
        · have h₂ : t.val.2 ≠ k := by
            intro h₂
            apply ht
            apply Subtype.ext
            exact Prod.ext h₁ h₂
          simp [basis,h₁,h₂]
        · simp [basis,h₁]
      · simp
  have hV : (∑ t : Nonzero d, basis t.val i * (v t j * 1)) = delta i j := by
    by_cases hi : i = 0
    · subst i
      have hz : (∑ t : Nonzero d, basis t.val 0 * (v t j * 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        simp [basis,t.property]
      simpa [delta] using hz
    · let t₀ : Nonzero d := ⟨i,hi⟩
      rw [Finset.sum_eq_single t₀]
      · simp [t₀,basis,v,delta,hi]
      · intro t _ ht
        have ht' : t.val ≠ i := by
          intro eq
          apply ht
          exact Subtype.ext eq
        simp [basis,ht']
      · simp
  change T i j k = (∑ t : Off e, u t i * (basis t.val.1 j * basis t.val.2 k)) +
    (∑ t : Nonzero d, basis t.val i * (v t j * 1)) + 1 * (1 * T 0 k k)
  rw [hU,hV]
  by_cases h : j = k
  · subst k
    by_cases hi : i = 0
    · subst i
      simp [delta]
    · simp [delta,hi] <;> ring
  · simp [h,u] <;> ring

/-- Transposing the two short axes swaps the arm lists. -/
theorem transpose {I J W U V : Type} [Fintype U] [Fintype V]
    {p : I → ℂ} {q : J → ℂ} {b : U → J → ℂ} {c : U → W → ℂ}
    {a : V → I → ℂ} {z : V → W → ℂ} (h : ArmSpan p q b c a z) :
    ArmSpan q p a z b c := by
  intro T
  obtain ⟨u,v,w,hT⟩ := h (fun i j k => T j i k)
  refine ⟨v,u,w,?_⟩
  intro j i k
  rw [hT i j k]
  have h₁ : (∑ t, u t i * (b t j * c t k)) =
      ∑ t, b t j * (u t i * c t k) := by
    apply Finset.sum_congr rfl
    intro t _
    ring
  have h₂ : (∑ t, a t i * (v t j * z t k)) =
      ∑ t, v t j * (a t i * z t k) := by
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [h₁,h₂]
  ring

end OMA.RectangularGridArms

#print axioms OMA.RectangularGridArms.armSpan_sum
#print axioms OMA.RectangularGridArms.extreme
#print axioms OMA.RectangularGridArms.transpose
