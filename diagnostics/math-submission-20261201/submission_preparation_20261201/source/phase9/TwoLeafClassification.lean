/- SPDX-License-Identifier: Apache-2.0 -/
import AurifeuilleSource
import OddSource
import FourDivSource

/-!
# Complete binary sources with at most two leaves

This theorem quantifies over every positive exponent and an actual finite
decreasing forest with unique parents, prime ordinary nodes, and exact
source/successor factorizations. The forest definitions are in BinarySource.
Leaf cardinality is computed from the child sets. No boundedness or
classification conclusion is assumed in a structure field.
-/

namespace Erdos1052Phase3.BinarySource

/-- Every collision-free complete ordinary binary source with at most two
leaves has exponent 1, 2, 6 or 10. -/
theorem two_leaf_classification {a : ℕ} (F : BinarySource a)
    (ha : 0 < a) (hleaves : F.leaves.card ≤ 2) :
    a = 1 ∨ a = 2 ∨ a = 6 ∨ a = 10 := by
  by_cases hodd : Odd a
  · exact Or.inl (F.odd_exponent_eq_one_of_leaves_card_le_two hodd hleaves)
  · have heven : a % 2 = 0 := by
      simpa only [Nat.not_odd_iff_even, Nat.even_iff] using hodd
    have hcases : a % 4 = 0 ∨ a % 4 = 2 := by omega
    rcases hcases with hzero | htwo
    · exact False.elim (F.four_dvd_exponent_impossible_of_leaves_card_le_two
        ha (Nat.dvd_of_mod_eq_zero hzero) hleaves)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, a=4*m+2 := by
        refine ⟨a/4, ?_⟩
        have h := Nat.mod_add_div a 4
        omega
      by_cases hm : m ≤ 2
      · omega
      · exact False.elim (F.large_four_m_two_impossible (by omega) hleaves)

#print axioms two_leaf_classification

end Erdos1052Phase3.BinarySource

