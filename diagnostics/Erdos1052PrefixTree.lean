import Mathlib

namespace Erdos1052PrefixTree

/-- For nonnegative increments of total mass less than one, a finite
product is bounded by the inverse remaining mass. Cross-multiplied form. -/
theorem product_mass_bound {ι : Type*} (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hs : ∑ i ∈ s, x i < 1) :
    (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
    have hsmall : ∑ i ∈ s, x i < 1 := by linarith
    have hprod : 0 ≤ ∏ i ∈ s, (1 + x i) := by
      apply Finset.prod_nonneg
      intro i hi
      linarith [hxs i hi]
    have hstep : (1 + x a) * (1 - (x a + ∑ i ∈ s, x i)) ≤
        1 - ∑ i ∈ s, x i := by
      nlinarith [sq_nonneg (x a), mul_nonneg hxa hsum]
    calc
      _ = (∏ i ∈ s, (1 + x i)) * ((1 + x a) * (1 - (x a + ∑ i ∈ s, x i))) := by ring
      _ ≤ (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) :=
        mul_le_mul_of_nonneg_left hstep hprod
      _ ≤ 1 := ih hxs hsmall

/-- A strict universal upper estimate below two forces a finite next-prime
candidate. The actual arithmetic upper estimate remains a separate obligation. -/
theorem next_prime_forced {P S : Finset ℕ} {N : ℕ} {U : ℚ}
    (hU : U < 2)
    (hbound : (∀ p ∈ P \ S, N < p) → (2 : ℚ) ≤ U) :
    ∃ p ∈ P \ S, p ≤ N := by
  classical
  by_contra h
  apply (not_le_of_gt hU)
  apply hbound
  intro p hp
  exact lt_of_not_ge (fun hle => h ⟨p, hp, hle⟩)

#print axioms product_mass_bound
#print axioms next_prime_forced
end Erdos1052PrefixTree
