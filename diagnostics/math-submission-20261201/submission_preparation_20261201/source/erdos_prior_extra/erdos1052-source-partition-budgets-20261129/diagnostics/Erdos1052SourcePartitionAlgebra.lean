import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Algebraic consequences of the two source partitions

These are auxiliary implications from the two explicitly stated source-product
identities.  They are not a formal proof that an arbitrary unitary-perfect
number admits those identities: that finite-forest construction is proved in
the accompanying mathematical note.  No uniform upper bound on the original
exponent a, and no proof of the official H2 target, is asserted here.
-/

namespace Erdos1052SourcePartition

/-- Each source contributes its own factor strictly greater than one. -/
theorem augmented_product_gt_one (z F : ℚ) (hz : 0 < z) (hF : 1 ≤ F) :
    1 < (1 + z) * F := by
  nlinarith

/-- The exact source identities force the transfer powers into one dyadic interval. -/
theorem transfer_power_band
    (a e b d : ℕ) (F₂ F₅ : ℚ)
    (h₂ : 1 ≤ F₂) (h₅ : 1 ≤ F₅)
    (E₂ : (1 + 1 / (2 : ℚ)^a) * F₂ = (5 : ℚ)^d / (2 : ℚ)^b)
    (E₅ : (1 + 1 / (5 : ℚ)^e) * F₅ = (2 : ℚ)^(b+1) / (5 : ℚ)^d) :
    (2 : ℕ)^b < 5^d ∧ 5^d < 2^(b+1) := by
  have htwo : (0 : ℚ) < (2 : ℚ)^b := by positivity
  have hfive : (0 : ℚ) < (5 : ℚ)^d := by positivity
  have hleft : (1 : ℚ) < (5 : ℚ)^d / (2 : ℚ)^b := by
    rw [← E₂]
    exact augmented_product_gt_one _ _ (by positivity) h₂
  have hright : (1 : ℚ) < (2 : ℚ)^(b+1) / (5 : ℚ)^d := by
    rw [← E₅]
    exact augmented_product_gt_one _ _ (by positivity) h₅
  have hleft' : (2 : ℚ)^b < (5 : ℚ)^d := by
    simpa only [one_mul] using (lt_div_iff₀ htwo).mp hleft
  have hright' : (5 : ℚ)^d < (2 : ℚ)^(b+1) := by
    simpa only [one_mul] using (lt_div_iff₀ hfive).mp hright
  exact ⟨by exact_mod_cast hleft', by exact_mod_cast hright'⟩

/-- The transfer is positive, including when the two-source part is empty. -/
theorem transfer_positive (b d : ℕ) (h : 2^b < 5^d) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  have htwo : 0 < (2 : ℕ)^b := by positivity
  simp only [hd0, pow_zero] at h
  omega

/-- The first dyadic source budget is at least two. -/
theorem five_source_budget_at_least_two (b d : ℕ)
    (hl : 2^b < 5^d) (hu : 5^d < 2^(b+1)) : 2 ≤ b := by
  have hd : 0 < d := transfer_positive b d hl
  have hfive : 5 ≤ (5 : ℕ)^d := by
    exact Nat.le_self_pow (by omega) 5
  by_contra hb
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl <;> norm_num at hu <;> omega

/-- An already forced subtree sharpens the transfer interval uniformly. -/
theorem transfer_upper_of_forced_product
    (e b d : ℕ) (F₅ L : ℚ) (hL : 0 < L) (hF : L ≤ F₅)
    (E₅ : (1 + 1 / (5 : ℚ)^e) * F₅ = (2 : ℚ)^(b+1) / (5 : ℚ)^d) :
    L * (5 : ℚ)^d < (2 : ℚ)^(b+1) := by
  have hz : (0 : ℚ) < 1 / (5 : ℚ)^e := by positivity
  have hFpos : 0 < F₅ := lt_of_lt_of_le hL hF
  have hprod : L < (1 + 1 / (5 : ℚ)^e) * F₅ := by nlinarith
  rw [E₅] at hprod
  exact (lt_div_iff₀ (by positivity : (0 : ℚ) < (5 : ℚ)^d)).mp hprod

#print axioms augmented_product_gt_one
#print axioms transfer_power_band
#print axioms transfer_positive
#print axioms five_source_budget_at_least_two
#print axioms transfer_upper_of_forced_product

end Erdos1052SourcePartition
