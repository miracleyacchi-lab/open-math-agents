import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.LeafPath

/-- The elementary rational bound that pays for the entire ancestor path. -/
theorem path_step {q p : ℚ} (hq : 1 < q) (hp : 2*q-1 ≤ p) :
    ((q+1)/q)*((p+1)/(p-1)) ≤ (q+1)/(q-1) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hp1 : 0 < p-1 := by linarith
  have h : (p+1)/(p-1) ≤ q/(q-1) := by
    apply (div_le_div_iff₀ hp1 hq1).2
    nlinarith
  calc
    ((q+1)/q)*((p+1)/(p-1)) ≤ ((q+1)/q)*(q/(q-1)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (q+1)/(q-1) := by
      field_simp [ne_of_gt hq0, ne_of_gt hq1] <;> ring

def AscendingPath : ℚ → List ℚ → Prop
  | q, [] => 1 < q
  | q, p :: ps => 1 < q ∧ 2*q-1 ≤ p ∧ AscendingPath p ps

def pathProduct : ℚ → List ℚ → ℚ
  | q, [] => (q+1)/q
  | q, p :: ps => ((q+1)/q)*pathProduct p ps

/-- Arbitrary finite paths, with no bound on their length or entries. -/
theorem path_budget (q : ℚ) (ps : List ℚ) (h : AscendingPath q ps) :
    pathProduct q ps ≤ (q+1)/(q-1) := by
  induction ps generalizing q with
  | nil =>
    change 1 < q at h
    change (q+1)/q ≤ (q+1)/(q-1)
    apply (div_le_div_iff₀ (by linarith : 0 < q) (by linarith : 0 < q-1)).2
    nlinarith
  | cons p ps ih =>
    change 1 < q ∧ 2*q-1 ≤ p ∧ AscendingPath p ps at h
    change ((q+1)/q)*pathProduct p ps ≤ (q+1)/(q-1)
    have hq := h.1
    exact le_trans (mul_le_mul_of_nonneg_left (ih p h.2.2) (by positivity))
      (path_step h.1 h.2.1)

/-- Pure arithmetic tail majorant for a smooth leaf q = M-1. -/
theorem smooth_leaf_increment {M : ℚ} (hM : 4 ≤ M) :
    2/(M-2) ≤ 4/M := by
  apply (div_le_div_iff₀ (by linarith : 0 < M-2) (by linarith : 0 < M)).2
  linarith

/-- Numerical part of the generic global bound. The enumeration of the
21 leaves, path cover, and geometric infinite tail are separate obligations. -/
theorem generic_rational_certificate :
    ((128000000 : ℚ)/127913683) *
    (((7:ℚ)+1)/(7-1)) * (20/18) * (32/30) * (80/78) *
    (128/126) * (200/198) * (500/498) * (1250/1248) *
    (1280/1278) * (2000/1998) * (5000/4998) * (5120/5118) *
    (8192/8190) * (12800/12798) * (20480/20478) *
    (31250/31248) * (50000/49998) * (51200/51198) *
    (80000/79998) * (200000/199998) * (800000/799998) < 7/4 := by
  norm_num

#print axioms path_step
#print axioms path_budget
#print axioms smooth_leaf_increment
#print axioms generic_rational_certificate

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.LeafPath
