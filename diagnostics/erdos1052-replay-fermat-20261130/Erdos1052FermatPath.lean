import Mathlib

namespace Erdos1052FermatPath

/-- The one-step telescoping majorant, with the actual growth hypothesis. -/
theorem chain_step (p q : ℚ) (hp : 1 < p) (hq : 2*p-1 ≤ q) :
    ((p+1)/p)*((q+1)/(q-1)) ≤ (p+1)/(p-1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hq1 : 0 < q-1 := by linarith
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hp0 hq1) hp1).2
  have hh : 0 ≤ (p+1)*(q-2*p+1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [hh]

/-- If a successor multiplier is at least C, its entire chain is bounded
by the telescoping bound at the smallest possible successor. -/
theorem high_multiplier (p q C : ℚ) (hCp : 2 < C*p)
    (hq : C*p-1 ≤ q) : (q+1)/(q-1) ≤ C*p/(C*p-2) := by
  have hq1 : 0 < q-1 := by linarith
  have hc : 0 < C*p-2 := by linarith
  apply (div_le_div_iff₀ hq1 hc).2
  nlinarith only [hq]

#print axioms chain_step
#print axioms high_multiplier
end Erdos1052FermatPath
