import Mathlib

/-! Research candidate, not yet kernel checked. The circuit lemma is the
primal gluing step for a group of n+1 rank-one points with independent
quotient tangent normals. The scalar identity is the actual grid
annihilator calculation. No change to the upstream private definitions. -/
namespace OMA.DeficitOneCircuit

/-- If the n+1 normal evaluations are jointly onto, the n ordinary
hyperplanes plus the last hyperplane repeated across all n slices
span the entire n-slice target. -/
theorem circuit_primal {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (φ : Option (Fin n) → V →ₗ[ℂ] ℂ)
    (h : Function.Surjective (fun v : V => fun i => φ i v))
    (T : Fin n → V) :
    ∃ g : V, φ none g = 0 ∧
      ∃ v : Fin n → V, (∀ i, φ (some i) (v i) = 0) ∧
        ∀ i, T i = v i + g := by
  obtain ⟨g, hg⟩ := h (fun i => i.elim 0 (fun j => φ (some j) (T j)))
  refine ⟨g, ?_, fun i => T i - g, ?_, ?_⟩
  · exact congrFun hg none
  · intro i
    rw [map_sub]
    have hi : φ (some i) g = φ (some i) (T i) := congrFun hg (some i)
    rw [hi, sub_self]
  · intro i
    exact (sub_add_cancel (T i) g).symm

/-- The dual version: independence is expressed as the exact finite sum
condition, so the statement does not depend on a choice of basis. -/
theorem circuit_dual_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (normal : Option (Fin n) → V)
    (indep : ∀ c : Option (Fin n) → ℂ, (∑ i, c i • normal i) = 0 →
      ∀ i, c i = 0)
    (f : Fin n → V)
    (h : ∀ i, ∃ c : ℂ, f i = c • normal (some i))
    (hs : ∃ c : ℂ, (∑ i, f i) = c • normal none) :
    ∀ i, f i = 0 := by
  classical
  choose c hc using h
  obtain ⟨d, hd⟩ := hs
  let w : Option (Fin n) → ℂ := fun i => i.elim (-d) c
  have hz : (∑ i, w i • normal i) = 0 := by
    rw [Fintype.sum_option]
    change (-d) • normal none + (∑ i, c i • normal (some i)) = 0
    have he : (∑ i, c i • normal (some i)) = ∑ i, f i := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hc i).symm
    rw [he, hd, neg_smul, neg_add_cancel]
  intro i
  have hi := indep w hz (some i)
  change c i = 0 at hi
  rw [hc i, hi, zero_smul]

/-- Substituting the annihilator equation for a grid point into a
tangent condition yields the cross-coordinate equation. -/
theorem cross_entry (α α' β' m m0j mi0 m00 : ℂ)
    (hm : m = -α' * m0j - β' * mi0 - α' * β' * m00)
    (hi : mi0 = -α * m00) :
    m + α * m0j = (α - α') * (m0j + β' * m00) := by
  rw [hm, hi]
  ring

theorem cross_coordinate (α α' β' m m0j mi0 m00 : ℂ)
    (hm : m = -α' * m0j - β' * mi0 - α' * β' * m00)
    (hi : mi0 = -α * m00) (hne : α ≠ α')
    (hz : m + α * m0j = 0) :
    m0j = -β' * m00 := by
  rw [cross_entry α α' β' m m0j mi0 m00 hm hi] at hz
  have h := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  exact eq_neg_of_add_eq_zero_left h

end OMA.DeficitOneCircuit

#print axioms OMA.DeficitOneCircuit.circuit_primal
#print axioms OMA.DeficitOneCircuit.circuit_dual_zero
#print axioms OMA.DeficitOneCircuit.cross_entry
#print axioms OMA.DeficitOneCircuit.cross_coordinate
