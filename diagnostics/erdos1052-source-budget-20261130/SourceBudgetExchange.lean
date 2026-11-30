import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exchange between the two source budgets

For the ordinary descendant forests of 2^a+1 and 5^e+1, write H2,H5 for
their two-adic successor budgets, T5 for the five-adic budget in the five
forest, and X=e-T5. The ordinary-prime product telescopes in each forest.
Since its abundance product is at least one, this gives the `binary` and
`five` inequalities below. This file formally checks the ensuing exact
power bracket and discrete logarithm identity. The graph decomposition
and its telescoping identities are separate mathematical inputs here.
-/

namespace Erdos1052SourceBudget

theorem source_budget_exchange {a e H2 H5 X T5 : ℕ}
    (twoSplit : a = H2+H5) (fiveSplit : e = X+T5)
    (binary : 2^a+1 ≤ 2^H2*5^X)
    (five : 5^e+1 ≤ 2^(H5+1)*5^T5) :
    2^H5 < 5^X ∧ 5^X < 2^(H5+1) := by
  constructor
  · have bound : 2^H2*2^H5 < 2^H2*5^X := by
      calc
        _ = 2^a := by rw [twoSplit, pow_add]
        _ < 2^a+1 := Nat.lt_succ_self _
        _ ≤ _ := binary
    exact Nat.lt_of_mul_lt_mul_left bound
  · have bound : 5^T5*5^X < 5^T5*2^(H5+1) := by
      calc
        _ = 5^e := by rw [fiveSplit, pow_add]; ring
        _ < 5^e+1 := Nat.lt_succ_self _
        _ ≤ 2^(H5+1)*5^T5 := five
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left bound

/-- `Nat.log` is the integer floor of the logarithm to base 2. -/
theorem source_budget_discrete_log {a e H2 H5 X T5 : ℕ}
    (twoSplit : a = H2+H5) (fiveSplit : e = X+T5)
    (binary : 2^a+1 ≤ 2^H2*5^X)
    (five : 5^e+1 ≤ 2^(H5+1)*5^T5) :
    H5 = Nat.log 2 (5^X) := by
  obtain ⟨lo, hi⟩ := source_budget_exchange twoSplit fiveSplit binary five
  exact (Nat.log_eq_of_pow_le_of_lt_pow lo.le hi).symm

/-- A forced lower abundance u/v in the five forest sharpens the upper bracket.
For the three H2 exponent layers, take (u,v)=(4,3),(16,13),(320,313). -/
theorem forced_five_abundance_cap {e H5 X T5 u v : ℕ}
    (fiveSplit : e = X+T5) (up : 0 < u)
    (forced : u*(5^e+1) ≤ v*2^(H5+1)*5^T5) :
    u*5^X < v*2^(H5+1) := by
  have bound : 5^T5*(u*5^X) < 5^T5*(v*2^(H5+1)) := by
    calc
      _ = u*5^e := by rw [fiveSplit, pow_add]; ring
      _ < u*(5^e+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) up
      _ ≤ v*2^(H5+1)*5^T5 := forced
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left bound

/-- Integer consequences of the exact exchange bracket. -/
theorem exchange_parameter_bounds {X Y : ℕ}
    (lo : 2^Y < 5^X) (hi : 5^X < 2^(Y+1)) :
    0 < X ∧ 2*X ≤ Y ∧ Y < 3*X := by
  have xp : 0 < X := by
    by_contra hn
    have xz : X = 0 := by omega
    have pos : 0 < (2 : ℕ)^Y := Nat.pow_pos (by decide)
    simp only [xz, pow_zero] at lo
    omega
  refine ⟨xp, ?_, ?_⟩
  · have power : (2 : ℕ)^(2*X) < 2^(Y+1) := by
      calc
        _ = 4^X := by rw [pow_mul]; rfl
        _ < 5^X := Nat.pow_lt_pow_left (by decide) xp.ne'
        _ < _ := hi
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp power
    omega
  · have power : (2 : ℕ)^Y < 2^(3*X) := by
      calc
        _ < 5^X := lo
        _ < 8^X := Nat.pow_lt_pow_left (by decide) xp.ne'
        _ = _ := by rw [pow_mul]; rfl
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp power

/-- This implication isolates the additional quantitative input: the rational
support argument must separately provide `e ≤ 2*X*2^Y`. -/
theorem five_exponent_bound_of_cross_quantity {a e X Y : ℕ}
    (lo : 2^Y < 5^X) (hi : 5^X < 2^(Y+1)) (twoBudget : Y ≤ a)
    (quantity : e ≤ 2*X*2^Y) : e ≤ a*2^a := by
  have bounds := exchange_parameter_bounds lo hi
  calc
    e ≤ 2*X*2^Y := quantity
    _ ≤ Y*2^Y := Nat.mul_le_mul_right _ bounds.2.1
    _ ≤ a*2^a := Nat.mul_le_mul twoBudget
      (Nat.pow_le_pow_right (by decide) twoBudget)

/-- The binary forest's two- and five-budgets have a uniform quadratic product cap. -/
theorem binary_budget_product_bound {a H2 Y T2 : ℕ}
    (twoSplit : a = H2+Y) (transfer : 2*T2 ≤ Y) :
    8*H2*T2 ≤ a^2 := by
  have hi : (a : ℤ) = (H2 : ℤ)+(Y : ℤ) := by exact_mod_cast twoSplit
  have ht : 2*(T2 : ℤ) ≤ (Y : ℤ) := by exact_mod_cast transfer
  have hp : 0 ≤ 4*(H2 : ℤ) := by omega
  have multiplied := mul_le_mul_of_nonneg_left ht hp
  have bound : 8*(H2 : ℤ)*(T2 : ℤ) ≤ (a : ℤ)^2 := by
    nlinarith [sq_nonneg ((H2 : ℤ)-(Y : ℤ))]
  exact_mod_cast bound

/-- The finite lattice-count argument for distinct mixed leaves is a separate
input here; this lemma formally checks its conversion to a bound using a alone. -/
theorem binary_mixed_leaf_budget {a H2 Y T2 r : ℕ}
    (twoSplit : a = H2+Y) (transfer : 2*T2 ≤ Y)
    (lattice : r^3 ≤ 27*H2*T2) : 8*r^3 ≤ 27*a^2 := by
  have product := binary_budget_product_bound twoSplit transfer
  nlinarith

#print axioms source_budget_exchange
#print axioms source_budget_discrete_log
#print axioms forced_five_abundance_cap
#print axioms exchange_parameter_bounds
#print axioms five_exponent_bound_of_cross_quantity
#print axioms binary_budget_product_bound
#print axioms binary_mixed_leaf_budget

end Erdos1052SourceBudget
