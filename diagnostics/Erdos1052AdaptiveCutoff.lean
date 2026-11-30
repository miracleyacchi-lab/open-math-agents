import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace AdaptiveCutoff

theorem cutoff {B p : ℚ} (hB : 0 < B) (hB2 : B < 2) (hp : 0 < p)
    (h : B * ((p+1)/p) < 2) : B/(2-B) < p := by
  have h' := (div_lt_iff₀ hp).mp (show B*(p+1)/p < 2 by
    simpa only [mul_div_assoc] using h)
  apply (div_lt_iff₀ (by linarith : 0 < 2-B)).mpr
  nlinarith

theorem second_child_le {q r k p N M : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hk : r ∣ k) (he : p+1 = 2*q*k) (hp : p ≤ M)
    (hM : M+1 ≤ 2*q*N) : r ≤ N := by
  have hk0 : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    simp [this] at he
  have hkr : r ≤ k := Nat.le_of_dvd hk0 hk
  have hmul : 2*q*k ≤ 2*q*N := by omega
  have hkN : k ≤ N := by
    by_contra h
    have hlt : N < k := by omega
    have ht := Nat.mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2*q)
    omega
  exact hkr.trans hkN

#print axioms cutoff
#print axioms second_child_le
end AdaptiveCutoff
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
