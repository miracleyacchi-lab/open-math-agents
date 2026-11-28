import Mathlib

/-!
# Direct-sum closure for tensor cross-block tangent witnesses

A Cross witness needs only variations in the two length-2 axes; every
first-axis coordinate is indexed by the same set as the summand positions.
This file proves a general gluing lemma *without assuming* any new axiom.
Two explicit finite witnesses (sizes 2 and 3) will later yield all a >= 2.
-/

namespace OMA.CrossAll

/-- Tensor cross-block spanning with one point per first-axis index. -/
def Cross (I : Type*) [Fintype I] : Prop :=
  ∃ x1 x2 : I → I → ℂ,
  ∃ y z : I → Fin 2 → ℂ,
    ∀ T : I → Fin 2 → Fin 2 → ℂ,
      ∃ v w : I → Fin 2 → ℂ,
        ∀ i j k, T i j k = ∑ t,
          (x2 t i * (v t j * z t k) +
           x1 t i * (y t j * w t k))

private def blockX {A B : Type*}
    (u : A → A → ℂ) (v : B → B → ℂ) :
    (A ⊕ B) → (A ⊕ B) → ℂ
  | .inl t, .inl i => u t i
  | .inr t, .inr i => v t i
  | _, _ => 0

/-- Direct sums of two cross-block witnesses are cross-block witnesses. -/
theorem cross_sum {A B : Type*} [Fintype A] [Fintype B]
    (hA : Cross A) (hB : Cross B) : Cross (A ⊕ B) := by
  obtain ⟨xa1, xa2, ya, za, hwa⟩ := hA
  obtain ⟨xb1, xb2, yb, zb, hwb⟩ := hB
  refine ⟨blockX xa1 xb1, blockX xa2 xb2,
    Sum.elim ya yb, Sum.elim za zb, ?_⟩
  intro T
  obtain ⟨va, wa, hva⟩ := hwa (fun i j k => T (.inl i) j k)
  obtain ⟨vb, wb, hvb⟩ := hwb (fun i j k => T (.inr i) j k)
  refine ⟨Sum.elim va vb, Sum.elim wa wb, ?_⟩
  intro i j k
  cases i with
  | inl i =>
      simpa [blockX, Fintype.sum_sum_type] using hva i j k
  | inr i =>
      simpa [blockX, Fintype.sum_sum_type] using hvb i j k

/-- Cross witnesses are preserved by a reindexing equivalence. -/
theorem cross_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (h : Cross A) : Cross B := by
  obtain ⟨x1, x2, y, z, hx⟩ := h
  refine ⟨(fun t i => x1 (e.symm t) (e.symm i)),
    (fun t i => x2 (e.symm t) (e.symm i)),
    (fun t j => y (e.symm t) j), (fun t k => z (e.symm t) k), ?_⟩
  intro T
  obtain ⟨v, w, hvw⟩ := hx (fun i j k => T (e i) j k)
  refine ⟨(fun t j => v (e.symm t) j),
    (fun t k => w (e.symm t) k), ?_⟩
  intro i j k
  let f : A → ℂ := fun t =>
    x2 t (e.symm i) * (v t j * z t k) +
    x1 t (e.symm i) * (y t j * w t k)
  calc
    T i j k = ∑ t : A, f t := by
      simpa [f] using hvw (e.symm i) j k
    _ = ∑ t : B, f (e.symm t) := (e.symm.sum_comp f).symm
    _ = _ := rfl

/-- Finite coordinate sums preserve cross-block spanning. -/
theorem cross_fin_add (a b : ℕ)
    (ha : Cross (Fin a)) (hb : Cross (Fin b)) :
    Cross (Fin (a+b)) :=
  cross_equiv (finSumFinEquiv : (Fin a ⊕ Fin b) ≃ Fin (a+b))
    (cross_sum ha hb)

/-- Once the two- and three-coordinate constructions are established,
Cross(a,2,a) holds for every a≥2. This is a conditional deduction
rather than an assumption that those finite certificates exist. -/
theorem cross_all_of_two_three
    (h2 : Cross (Fin 2)) (h3 : Cross (Fin 3)) :
    ∀ a : ℕ, 2 ≤ a → Cross (Fin a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases h2n : n = 2
      · subst n
        exact h2
      by_cases h3n : n = 3
      · subst n
        exact h3
      have hn4 : 4 ≤ n := by omega
      have hlt : n-2 < n := by omega
      have hs : 2 ≤ n-2 := by omega
      have heq : n = (n-2)+2 := by omega
      rw [heq]
      exact cross_fin_add (n-2) 2 (ih (n-2) hlt hs) h2

#print axioms OMA.CrossAll.cross_all_of_two_three

end OMA.CrossAll
