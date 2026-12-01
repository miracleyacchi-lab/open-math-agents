import Mathlib

namespace Erdos1052FrontierCutoff

-- Candidate, not kernel-checked in this environment.
-- The graph construction and exact numerical certificates are separate.
theorem path_step (p q : ℚ) (hq : 1 < q) (hp : 2*q-1 ≤ p) :
    (q+1)/q * ((p+1)/(p-1)) ≤ (q+1)/(q-1) := by
  have hp1 : 0 < p-1 := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hq0 : 0 < q := by linarith
  have h : (p+1)/(p-1) ≤ q/(q-1) := by
    apply (div_le_div_iff₀ hp1 hq1).2
    nlinarith
  calc
    _ ≤ (q+1)/q * (q/(q-1)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

theorem smooth_tail_step (m N : ℚ) (hN : 0 < N) (hm : N+2 ≤ m) :
    2/(m-2) ≤ (2*(N+2)/N)/m := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m-2 := by linarith
  rw [div_div]
  apply (div_le_div_iff₀ hm2 (mul_pos hN hm0)).2
  nlinarith

theorem pair_clauses_at_least_two (A B C : Prop)
    (hab : A ∨ B) (hac : A ∨ C) (hbc : B ∨ C) :
    (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C) := by
  tauto

#print axioms path_step
#print axioms smooth_tail_step
#print axioms pair_clauses_at_least_two
end Erdos1052FrontierCutoff
