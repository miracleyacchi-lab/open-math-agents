import Mathlib

/-! Conditional supporting lemmas for a finite packing relaxation.
No assertion that the full original H2 has been established. -/
namespace Erdos1052PackingDual

/-- A rational nonnegative dual certificate yields a valid lower cost bound. -/
theorem dual_lower_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℚ) (b y : ι → ℚ) (c x : κ → ℚ)
    (hx : ∀ j ∈ J, 0 ≤ x j) (hy : ∀ i ∈ I, 0 ≤ y i)
    (hrow : ∀ i ∈ I, (∑ j ∈ J, A i j * x j) ≤ b i)
    (hdual : ∀ j ∈ J, 0 ≤ c j + ∑ i ∈ I, y i * A i j) :
    -(∑ i ∈ I, y i * b i) ≤ ∑ j ∈ J, c j * x j := by
  classical
  have h₁ : (∑ j ∈ J, -(∑ i ∈ I, y i * A i j) * x j) ≤
      ∑ j ∈ J, c j * x j := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (by linarith [hdual j hj]) (hx j hj)
  have h₂ : (∑ i ∈ I, y i * (∑ j ∈ J, A i j * x j)) ≤
      ∑ i ∈ I, y i * b i := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hrow i hi) (hy i hi)
  have hswap : (∑ j ∈ J, (∑ i ∈ I, y i * A i j) * x j) =
      ∑ i ∈ I, y i * (∑ j ∈ J, A i j * x j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp only [neg_mul, Finset.sum_neg_distrib, hswap] at h₁
  linarith

/-- The two-adic weight bound is a lower bound, not the target upper bound. -/
theorem vtwo_ge_154 (a k : ℕ) (ha : a % 4 = 2)
    (h : 98 + k ≤ a) (hk : 53 ≤ k) : 154 ≤ a := by omega

theorem certificate_comparisons :
    (52 : ℚ) < 13181851652808878743319614515529 / 250000000000000000000000000000 ∧
    (15 : ℚ) < 7613173901914503282126524301053 / 500000000000000000000000000000 := by
  norm_num

#print axioms dual_lower_bound
#print axioms vtwo_ge_154
#print axioms certificate_comparisons
end Erdos1052PackingDual
