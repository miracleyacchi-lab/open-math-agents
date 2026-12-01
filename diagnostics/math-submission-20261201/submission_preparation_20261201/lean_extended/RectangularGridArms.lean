import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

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
    · simp [delta,hi]
  · simp [h,u]
    ring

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


/-- The two-dimensional distinguished-centre base. All factors are binary.
A direct coordinate solution avoids any additional change-of-basis theorem. -/
def baseShort (n : ℕ) [NeZero n] (t j : Fin n) : ℂ :=
  if t = 0 then 1 else basis t j
def baseULong (n : ℕ) [NeZero n] (t : Fin n) (k : Fin 2) : ℂ :=
  if t = 0 then basis (0 : Fin 2) k else basis (1 : Fin 2) k
def baseVLong (n : ℕ) [NeZero n] (t : Fin n) (k : Fin 2) : ℂ :=
  if t = 0 then basis (0 : Fin 2) k else 1

private lemma sum_nonzero_diagonal {n : ℕ} [NeZero n] (f : Fin n → ℂ) (i : Fin n) :
    (∑ t, if t = 0 then 0 else basis t i * f t) =
      if i = 0 then 0 else f i := by
  classical
  by_cases hi : i = 0
  · subst i
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t = 0 <;> simp [ht,basis]
  · rw [if_neg hi, Finset.sum_eq_single i]
    · simp [hi,basis]
    · intro t _ ht
      by_cases hz : t = 0 <;> simp [hz,basis,ht]
    · simp

private lemma sum_centre_diagonal {n : ℕ} [NeZero n] (f : Fin n → ℂ) (i : Fin n) :
    (∑ t, if t = 0 then f t else basis t i * f t) =
      f 0 + (if i = 0 then 0 else f i) := by
  classical
  calc
    _ = ∑ t, ((if t = 0 then f t else 0) +
        (if t = 0 then 0 else basis t i * f t)) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t = 0 <;> simp [ht]
    _ = _ := by
      rw [Finset.sum_add_distrib,sum_nonzero_diagonal]
      simp [Finset.sum_ite_eq']

theorem base (d e : ℕ) [NeZero d] [NeZero e] :
    ArmSpan (fun _ : Fin d => 1) (fun _ : Fin e => 1)
      (baseShort e) (baseULong e) (baseShort d) (baseVLong d) := by
  classical
  intro T
  let u₀ (i : Fin d) := T i 0 0 - (T i 0 1 - T 0 0 1) - T 0 0 0
  let v₀ (j : Fin e) := T 0 j 0 - T 0 0 0
  let delta (i : Fin d) (j : Fin e) :=
    if i = 0 then 0 else T i j 0 - u₀ i - v₀ j - T 0 0 0
  let u (t : Fin e) (i : Fin d) :=
    if t = 0 then u₀ i else T i t 1 - delta i t - T 0 0 1
  let v (t : Fin d) (j : Fin e) := if t = 0 then v₀ j else delta t j
  refine ⟨u,v,fun k => T 0 0 k,?_⟩
  intro i j k
  have hU₀ : (∑ t : Fin e, u t i * (baseShort e t j * baseULong e t 0)) =
      u 0 i := by
    calc
      _ = ∑ t : Fin e, if t = 0 then u t i else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t = 0 <;> simp [baseShort,baseULong,basis,ht]
      _ = _ := by simp [Finset.sum_ite_eq']
  have hV₀ : (∑ t : Fin d, baseShort d t i * (v t j * baseVLong d t 0)) =
      v 0 j + (if i = 0 then 0 else v i j) := by
    calc
      _ = ∑ t : Fin d, if t = 0 then v t j else basis t i * v t j := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t = 0 <;> simp [baseShort,baseVLong,basis,ht]
      _ = _ := sum_centre_diagonal (fun t => v t j) i
  have hU₁ : (∑ t : Fin e, u t i * (baseShort e t j * baseULong e t 1)) =
      if j = 0 then 0 else u j i := by
    calc
      _ = ∑ t : Fin e, if t = 0 then 0 else basis t j * u t i := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t = 0 <;> simp [baseShort,baseULong,basis,ht,mul_comm]
      _ = _ := sum_nonzero_diagonal (fun t => u t i) j
  have hV₁ : (∑ t : Fin d, baseShort d t i * (v t j * baseVLong d t 1)) =
      if i = 0 then 0 else v i j := by
    calc
      _ = ∑ t : Fin d, if t = 0 then 0 else basis t i * v t j := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t = 0 <;> simp [baseShort,baseVLong,basis,ht]
      _ = _ := sum_nonzero_diagonal (fun t => v t j) i
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with hk | hk
  · subst k
    change T i j 0 = _ + _ + 1 * (1 * T 0 0 0)
    rw [hU₀,hV₀]
    by_cases hi : i = 0
    · subst i
      simp [u,v,u₀,v₀,delta]
    · simp [u,v,u₀,v₀,delta,hi]
      ring
  · subst k
    change T i j 1 = _ + _ + 1 * (1 * T 0 0 1)
    rw [hU₁,hV₁]
    by_cases hj : j = 0
    · subst j
      by_cases hi : i = 0
      · subst i
        simp [u,v]
      · simp [u,v,u₀,v₀,delta,hi]
        ring
    · by_cases hi : i = 0
      · subst i
        simp [u,v,u₀,v₀,delta,hj]
      · simp [u,v,u₀,v₀,delta,hi,hj]
        ring

/-- The centre of the two lists really is the same long vector. -/
theorem base_centre (d e : ℕ) [NeZero d] [NeZero e] :
    baseULong e 0 = baseVLong d 0 := by
  funext k
  simp [baseULong,baseVLong]

end OMA.RectangularGridArms

#print axioms OMA.RectangularGridArms.armSpan_sum
#print axioms OMA.RectangularGridArms.extreme
#print axioms OMA.RectangularGridArms.transpose

#print axioms OMA.RectangularGridArms.base
#print axioms OMA.RectangularGridArms.base_centre
