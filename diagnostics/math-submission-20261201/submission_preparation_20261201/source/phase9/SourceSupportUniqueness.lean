/- SPDX-License-Identifier: Apache-2.0 -/
import ExactFiveForest

/-!
# Complete-source reachability determines the supported primes

These are finite consequences of the already proved complete-source
partition. They do not add a finiteness theorem for the source exponents.
-/

namespace Erdos1052Phase3.ExactData

variable {a a' e e' : ℕ} {P Q : Finset ℕ}

theorem mem_iff_complete_source_reach (E : ExactData a e P) {p : ℕ} :
    p ∈ P ↔ SourceReach a p ∨ FiveReach e p := by
  rw [← E.D2_union_D5, Finset.mem_union, E.mem_D2_iff_reach,
    E.mem_D5_iff_reach]

/-- Once both source exponents are fixed, the actual support is unique. -/
theorem support_unique (E : ExactData a e P) (E' : ExactData a e Q) :
    P = Q := by
  ext p
  rw [E.mem_iff_complete_source_reach, E'.mem_iff_complete_source_reach]

/-- The binary component depends only on its own complete source. -/
theorem binary_component_source_unique
    (E : ExactData a e P) (E' : ExactData a e' Q) : E.D2 = E'.D2 := by
  ext p
  rw [E.mem_D2_iff_reach, E'.mem_D2_iff_reach]

/-- The five component depends only on its own complete source. -/
theorem five_component_source_unique
    (E : ExactData a e P) (E' : ExactData a' e Q) : E.D5 = E'.D5 := by
  ext p
  rw [E.mem_D5_iff_reach, E'.mem_D5_iff_reach]

end Erdos1052Phase3.ExactData

#print axioms Erdos1052Phase3.ExactData.mem_iff_complete_source_reach
#print axioms Erdos1052Phase3.ExactData.support_unique
#print axioms Erdos1052Phase3.ExactData.binary_component_source_unique
#print axioms Erdos1052Phase3.ExactData.five_component_source_unique
