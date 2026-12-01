import Mathlib

/- Arithmetic candidate only. The Matveev gap is not asserted as an axiom. -/
namespace Erdos1052SourceCount

theorem recurrence_bound (D : ℕ) (H : ℕ → ℕ)
    (h0 : H 0 = 0) (hstep : ∀ j, H (j+1)+1 ≤ D*(H j+1)) :
    ∀ j, H j+1 ≤ D^j := by
  intro j
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    calc
      H (j+1)+1 ≤ D*(H j+1) := hstep j
      _ ≤ D*D^j := Nat.mul_le_mul_left D ih
      _ = D^(j+1) := by rw [pow_succ]; exact Nat.mul_comm _ _

theorem exponent_bound_of_gap (m C D N : ℕ) (H : ℕ → ℕ)
    (h0 : H 0 = 0) (hstep : ∀ j, H (j+1)+1 ≤ D*(H j+1))
    (hC : C < D) (hgap : m < C*(H N+1)) : m < D^(N+1) := by
  have hh := recurrence_bound D H h0 hstep N
  have hle := Nat.mul_le_mul (Nat.le_of_lt hC) hh
  rw [pow_succ, Nat.mul_comm (D^N) D]
  exact lt_of_lt_of_le hgap hle

#print axioms recurrence_bound
#print axioms exponent_bound_of_gap
end Erdos1052SourceCount
