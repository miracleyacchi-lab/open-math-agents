/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional quantitative closure of a single-solution budget argument

These are elementary real inequalities only. In particular, this file does
not prove a compression estimate for prime forests, does not assume that such
an estimate has been proved, and does not prove the original Erdős 1052 H2.

The main theorem records the exact strength a missing estimate would need:
if `a = r^12`, a cubic leaf bound and the conditional cost bound
`W ≤ C * (L + 1) * r^3` imply `a < (6*C)^12`.
-/

namespace Erdos1052ConditionalCompression

/-- The exchanged source budgets force the weighted binary budget to exceed
half of `a`, once the source's direct five-adic charge is at most `a/12`. -/
theorem half_lt_weighted_budget {a H Y c T : ℝ}
    (hH : 0 ≤ H) (ha : a = H + Y)
    (hY : Y < 3 * (c + T)) (hc : 12 * c ≤ a) :
    a / 2 < H + 2 * T := by
  linarith

/-- The ordinary two-source lower exchange estimate gives the opposite
weighted-budget inequality. -/
theorem weighted_budget_le_total {a H Y T : ℝ}
    (ha : a = H + Y) (hT : 2 * T ≤ Y) :
    H + 2 * T ≤ a := by
  linarith

/-- Both comparisons are explicit hypotheses-driven arithmetic conclusions. -/
theorem weighted_budget_interval {a H Y c T : ℝ}
    (hH : 0 ≤ H) (ha : a = H + Y)
    (hY : Y < 3 * (c + T)) (hc : 12 * c ≤ a)
    (hT : 2 * T ≤ Y) :
    a / 2 < H + 2 * T ∧ H + 2 * T ≤ a := by
  exact ⟨half_lt_weighted_budget hH ha hY hc,
    weighted_budget_le_total ha hT⟩

/-- A cubic leaf estimate gives the leaf scale in the twelfth-root variable. -/
theorem conditional_leaf_bound {a r L : ℝ}
    (hr : 1 ≤ r) (ha : a = r ^ 12)
    (hleaf : L ^ 3 ≤ 8 * a ^ 2) :
    L ≤ 2 * r ^ 8 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
  calc
    L ^ 3 ≤ 8 * a ^ 2 := hleaf
    _ = (2 * r ^ 8) ^ 3 := by rw [ha]; ring

/-- Conditional closure only: the prime-forest compression inequality is an
explicit unproved input, not a result asserted by this file. -/
theorem conditional_compression_implies_absolute_bound {a r L C W : ℝ}
    (hr : 1 ≤ r) (ha : a = r ^ 12)
    (_hL : 0 ≤ L) (hC : 0 ≤ C)
    (hhalf : a / 2 < W)
    (hleaf : L ^ 3 ≤ 8 * a ^ 2)
    (hcompression : W ≤ C * (L + 1) * r ^ 3) :
    a < (6 * C) ^ 12 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hL : L ≤ 2 * r ^ 8 := conditional_leaf_bound hr ha hleaf
  have hLone : L + 1 ≤ 3 * r ^ 8 := by
    have hpow : 1 ≤ r ^ 8 := one_le_pow₀ hr
    linarith
  have hW : W ≤ 3 * C * r ^ 11 := by
    calc
      W ≤ C * (L + 1) * r ^ 3 := hcompression
      _ ≤ C * (3 * r ^ 8) * r ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLone hC) (by positivity)
      _ = 3 * C * r ^ 11 := by ring
  have hpowlt : r ^ 12 < 6 * C * r ^ 11 := by
    rw [ha] at hhalf
    linarith
  have hrC : r < 6 * C := by
    have hmul : r * r ^ 11 < (6 * C) * r ^ 11 := by
      calc
        r * r ^ 11 = r ^ 12 := by ring
        _ < 6 * C * r ^ 11 := hpowlt
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  rw [ha]
  exact pow_lt_pow_left₀ hrC (le_of_lt hr0) (by norm_num)

#print axioms half_lt_weighted_budget
#print axioms weighted_budget_le_total
#print axioms weighted_budget_interval
#print axioms conditional_leaf_bound
#print axioms conditional_compression_implies_absolute_bound

end Erdos1052ConditionalCompression
