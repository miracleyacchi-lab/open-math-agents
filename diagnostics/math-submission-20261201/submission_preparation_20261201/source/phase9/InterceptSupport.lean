/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The four-term full-source intercept equation is nondegenerate

This module proves the elementary interface for the paper application of
Evertse--Schlickewei--Schmidt. It does not state or assume the S-unit theorem.
The full-source quotient and unary affine representation are explicit
hypotheses. No conclusion about general branching forests is asserted.
-/

open scoped BigOperators

namespace Erdos1052Phase7.InterceptSupport

/-- The top-down affine intercept for a finite multiplier word. -/
def intercept : List ℕ → ℕ
  | [] => 0
  | m :: ms => 1 + m * intercept ms

/-- Internal steps only; the final smooth value of a leaf is separate. -/
def exceptionCount : List ℕ → ℕ
  | [] => 0
  | m :: ms => if m = 2 then exceptionCount ms else exceptionCount ms + 1

theorem intercept_cons_pos (m : ℕ) (ms : List ℕ) :
    0 < intercept (m :: ms) := by
  simp [intercept]

theorem intercept_cons_odd {m : ℕ} (ms : List ℕ) (hm : Even m) :
    Odd (intercept (m :: ms)) := by
  unfold intercept
  exact (show Odd (1 : ℕ) by decide).add_even (Nat.even_mul.mpr (Or.inl hm))

theorem intercept_lt_product : ∀ ms : List ℕ,
    (∀ m ∈ ms, 2 ≤ m) → intercept ms < ms.prod := by
  intro ms
  induction ms with
  | nil => intros; simp [intercept]
  | cons m ms ih =>
    intro hm
    have hm2 := hm m (by simp)
    have ht := ih (fun x hx => hm x (by simp [hx]))
    simp only [intercept, List.prod_cons]
    have ht' : intercept ms + 1 ≤ ms.prod := by omega
    nlinarith

theorem four_pow_exception_le_intercept : ∀ ms : List ℕ,
    (∀ m ∈ ms, m = 2 ∨ 4 ≤ m) →
      4 ^ exceptionCount ms ≤ 3 * intercept ms + 1 := by
  intro ms
  induction ms with
  | nil => intros; simp [intercept, exceptionCount]
  | cons m ms ih =>
    intro hm
    have ht := ih (fun x hx => hm x (by simp [hx]))
    have hm' := hm m (by simp)
    by_cases htwo : m = 2
    · simp only [intercept, exceptionCount, htwo, if_true]
      nlinarith
    · have hfour : 4 ≤ m := hm'.resolve_left htwo
      simp only [intercept, exceptionCount, htwo, if_false, pow_succ]
      nlinarith

/-- If exactly one summand may be positive and the total is positive,
every nonempty subsum is nonzero. -/
theorem dominant_positive_nondegenerate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℚ) (i₀ : ι)
    (hneg : ∀ i, i ≠ i₀ → f i < 0)
    (hwhole : 0 < ∑ i, f i)
    (s : Finset ι) (hs : s.Nonempty) :
    (∑ i ∈ s, f i) ≠ 0 := by
  by_cases hi : i₀ ∈ s
  · have hrest : (∑ i ∈ Finset.univ \ s, f i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hmem
      have hn : i ∉ s := (Finset.mem_sdiff.mp hmem).2
      exact (hneg i (by intro heq; subst i; contradiction)).le
    have hsplit := Finset.sum_sdiff (f := f) (Finset.subset_univ s)
    have hpos : 0 < ∑ i ∈ s, f i := by linarith
    exact ne_of_gt hpos
  · have hsum : (∑ i ∈ s, f i) < 0 := by
      apply Finset.sum_neg _ hs
      intro i hmem
      exact hneg i (by intro heq; subst i; contradiction)
    exact ne_of_lt hsum

def fourTerms (D A W β E : ℚ) : Fin 4 → ℚ :=
  ![D*A*W, -D*A, -D*β, -E]

theorem quotient_four_term_identity {D A W β E : ℚ}
    (hsource : D*(A*(W-1)-β) = E+1) :
    (∑ i, fourTerms D A W β E i) = 1 := by
  simp [fourTerms, Fin.sum_univ_succ]
  nlinarith [hsource]

/-- The fixed four-variable equation is nondegenerate without a bound
on the number of exceptional steps. The missing paper hypothesis for
S-unit finiteness is fixed multiplicative support of the intercept β. -/
theorem quotient_four_term_nondegenerate {D A W β E : ℚ}
    (hD : 0 < D) (hA : 0 < A) (hβ : 0 < β) (hE : 0 < E)
    (hsource : D*(A*(W-1)-β) = E+1)
    (s : Finset (Fin 4)) (hs : s.Nonempty) :
    (∑ i ∈ s, fourTerms D A W β E i) ≠ 0 := by
  apply dominant_positive_nondegenerate (fourTerms D A W β E) 0 _ _ s hs
  · intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · change -D*A < 0
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hD) hA
    · change -D*β < 0
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hD) hβ
    · simpa [fourTerms] using (neg_neg_of_pos hE)
  · rw [quotient_four_term_identity hsource]
    norm_num

#print axioms intercept_cons_odd
#print axioms intercept_lt_product
#print axioms four_pow_exception_le_intercept
#print axioms dominant_positive_nondegenerate
#print axioms quotient_four_term_identity
#print axioms quotient_four_term_nondegenerate

end Erdos1052Phase7.InterceptSupport
