import Mathlib

/-! Uncompiled research candidate, only arithmetic. -/
namespace GaleQRowCapacity

theorem exact_when_residue_one (q h m : ℕ) (hq : 0 < q) :
    (h*(q*m+1))/q = h*m+h/q := by
  have e : h*(q*m+1) = (h*m)*q+h := by ring
  have he := Nat.mod_add_div h q
  have hr : h%q < q := Nat.mod_lt h hq
  have hl : (h*m+h/q)*q ≤ h*(q*m+1) := by
    rw [e]
    calc
      (h*m+h/q)*q = (h*m)*q+q*(h/q) := by ring
      _ ≤ (h*m)*q+h := by omega
  have hu : h*(q*m+1) < (h*m+h/q+1)*q := by
    rw [e]
    calc
      (h*m)*q+h < (h*m)*q+q*(h/q)+q := by omega
      _ = (h*m+h/q+1)*q := by ring
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).2 hu)
  · exact (Nat.le_div_iff_mul_le hq).2 hl

theorem three_rows_residue_two (h : ℕ) :
    2*(h/3)+(h%3)/2 = (2*h)/3 := by omega

end GaleQRowCapacity
