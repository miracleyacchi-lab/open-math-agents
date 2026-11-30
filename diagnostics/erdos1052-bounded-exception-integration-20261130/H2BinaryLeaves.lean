/- SPDX-License-Identifier: Apache-2.0 -/
import ExactBinaryForest
import SmallExponentExclusion
import BinarySourceWitnesses

/-!
# At least three leaves in the actual binary forest

The only mathematical inputs are the exact balance identity, a finite set
of distinct primes different from 2 and 5, and the displayed exponent
conditions. The forest, its roots, and its leaves are constructed from
these inputs in ExactBinaryForest. No leaf bound, source classification,
graph decomposition, or upper bound on an exponent is assumed.

This proves a structural consequence of H2, not the existential absolute
bound which is the original H2 target.
-/

namespace Erdos1052Phase3.ExactData

variable {a e : ℕ} {P : Finset ℕ}

/-- The binary-source leaf bound, under hypotheses weaker than H2. -/
theorem three_le_binary_leaves (E : ExactData a e P)
    (ha : 0 < a) (he : 2 ≤ e) (h8 : ¬ 8 ∣ e) : 3 ≤ E.L2 := by
  by_contra h
  have hc := E.two_leaf_classification ha (by omega)
  obtain ⟨h1, h2, h6, h10⟩ := E.excludes_small_binary_exponents he h8
  omega

/-- The leaf-bound consequence with the original H2 five-exponent cutoff. -/
theorem H2_three_le_binary_leaves (E : ExactData a e P)
    (ha : 0 < a) (he : 41 ≤ e) (h8 : ¬ 8 ∣ e) : 3 ≤ E.L2 :=
  E.three_le_binary_leaves ha (by omega) h8

#print three_le_binary_leaves
#print H2_three_le_binary_leaves
#print axioms three_le_binary_leaves
#print axioms H2_three_le_binary_leaves
#print axioms Erdos1052Phase3.BinarySource.two_leaf_classification
#print axioms Erdos1052Phase3.BinarySource.exists_two_leaf_source_iff

end Erdos1052Phase3.ExactData
