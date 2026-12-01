import RationalProductBound
import SourceBudgetExchange

/-!
# Explicit exponent bound from the five-source rational support

For an actual source forest, S consists of its ordinary vertices together with
the component 5^e. The source graph and telescoping construction of this set
are mathematical inputs here: the theorem explicitly assumes its positivity,
cardinality bound, membership of 5^e, and exact rational product equation.
From those inputs, the full quantitative estimate e <= 2*X*2^Y is checked.
-/

namespace Erdos1052FiveSourceExponent

theorem parameter_envelope_base {X : ℕ} (hX : 1 ≤ X) :
    3*X*(5^X+1)+1 ≤ 5^(2*X) := by
  induction X, hX using Nat.le_induction with
  | base => norm_num
  | succ X hX ih =>
    have hpow : (5 : ℕ)^(2*(X+1)) = 25*5^(2*X) := by
      rw [show 2*(X+1) = 2*X+2 by ring, pow_add]
      norm_num
      ring
    rw [hpow, pow_succ]
    have multiplied := Nat.mul_le_mul_left (5^X) hX
    have growth : 3*(X+1)*(5^X*5+1)+1 ≤ 25*(3*X*(5^X+1)+1) := by
      nlinarith only [hX, multiplied, Nat.zero_le (5^X)]
    exact growth.trans (Nat.mul_le_mul_left 25 ih)

/-- The explicit estimate uses only a finite rational-product representation. -/
theorem five_source_exponent_bound {S : Finset ℕ} {e X Y : ℕ}
    (positive : ∀ x ∈ S, 0 < x) (card : S.card ≤ Y+1)
    (five : 5^e ∈ S)
    (balance : 5^X * (∏ x ∈ S, (x+1)) = 2^(Y+1) * ∏ x ∈ S, x)
    (hX : 0 < X) (hY : Y < 3*X) (hi : 5^X < 2^(Y+1)) :
    e ≤ 2*X*2^Y := by
  have component := Erdos1052RationalProduct.component_bound
    (show 0 < (5 : ℕ)^X from Nat.pow_pos (by decide)) hi positive balance five
  have base : S.card*(5^X+1)+1 ≤ 5^(2*X) := by
    calc
      _ ≤ (Y+1)*(5^X+1)+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ card) _
      _ ≤ (3*X)*(5^X+1)+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : Y+1 ≤ 3*X)) _
      _ ≤ 5^(2*X) := parameter_envelope_base (by omega)
  have exp : 2^(S.card-1) ≤ (2 : ℕ)^Y :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have bound : (5 : ℕ)^e ≤ 5^(2*X*2^Y) := by
    calc
      _ ≤ (S.card*(5^X+1)+1)^(2^(S.card-1)) := component
      _ ≤ (5^(2*X))^(2^(S.card-1)) := Nat.pow_le_pow_left base _
      _ ≤ (5^(2*X))^(2^Y) :=
        Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) exp
      _ = 5^(2*X*2^Y) := by rw [← pow_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (5 : ℕ))).mp bound

theorem five_source_exponent_bound_of_bracket {S : Finset ℕ} {e X Y : ℕ}
    (positive : ∀ x ∈ S, 0 < x) (card : S.card ≤ Y+1)
    (five : 5^e ∈ S)
    (balance : 5^X * (∏ x ∈ S, (x+1)) = 2^(Y+1) * ∏ x ∈ S, x)
    (lo : 2^Y < 5^X) (hi : 5^X < 2^(Y+1)) :
    e ≤ 2*X*2^Y ∧ e < 2*X*5^X := by
  obtain ⟨xp, _, yu⟩ := Erdos1052SourceBudget.exchange_parameter_bounds lo hi
  have quantity := five_source_exponent_bound positive card five balance xp yu hi
  refine ⟨quantity, quantity.trans_lt ?_⟩
  exact Nat.mul_lt_mul_of_pos_left lo (by omega : 0 < 2*X)

/-- The graph remains an explicit input through the rational support data;
the formerly separate quantitative estimate is now proved inside this file. -/
theorem five_exponent_bound_by_a {S : Finset ℕ} {a e X Y : ℕ}
    (positive : ∀ x ∈ S, 0 < x) (card : S.card ≤ Y+1)
    (five : 5^e ∈ S)
    (balance : 5^X * (∏ x ∈ S, (x+1)) = 2^(Y+1) * ∏ x ∈ S, x)
    (lo : 2^Y < 5^X) (hi : 5^X < 2^(Y+1)) (twoBudget : Y ≤ a) :
    e ≤ a*2^a := by
  have quantity := (five_source_exponent_bound_of_bracket positive card five balance lo hi).1
  exact Erdos1052SourceBudget.five_exponent_bound_of_cross_quantity lo hi twoBudget quantity

#print axioms parameter_envelope_base
#print axioms five_source_exponent_bound
#print axioms five_exponent_bound_by_a

end Erdos1052FiveSourceExponent
