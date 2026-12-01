/- SPDX-License-Identifier: Apache-2.0 -/
import PureForestQuotientObstruction

/-!
# Complete source components must contain a non-multiplier-two edge

The hypothesis below constrains internal edges only. Leaves may initially
have arbitrary two- and five-adic costs. The complete quotient is 1 mod 5;
this residue propagates through every multiplier-two edge, forcing every
smooth terminal successor to have five-adic cost zero. Thus the previous
pure-component obstruction applies without a terminal-cost assumption.
-/

namespace Erdos1052Phase5.PureFiveChain

open Erdos1052Forest Erdos1052Phase3

def AllInternalMultiplierTwo (F : NatForest) (Q : ℕ) : Prop :=
  ∀ p, F.Desc Q p → ∀ q ∈ F.children p, p+1 = 2*q

theorem complete_quotient_mod_five {b p Q : ℕ}
    (hb : 0 < b) (hp : 0 < p)
    (hquot : Q*(5^b+1) = 5^(b*p)+1) : Q % 5 = 1 := by
  have hbm : 5^b % 5 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 5 hb.ne')
  have hbpm : 5^(b*p) % 5 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 5 (Nat.mul_pos hb hp).ne')
  have hmod := congrArg (fun n : ℕ => n % 5) hquot
  simpa [Nat.mul_mod, Nat.add_mod, hbm, hbpm] using hmod

theorem descendant_mod_five_of_all_internal_two (F : NatForest) {Q q : ℕ}
    (hQ : Q % 5 = 1) (htwo : AllInternalMultiplierTwo F Q)
    (hq : F.Desc Q q) : q % 5 = 1 := by
  induction hq with
  | refl _ => exact hQ
  | @step r s hp hs ih =>
    have hstep := htwo r hp s hs
    omega

/-- The mod-5 invariant removes any initially allowed terminal power of 5. -/
theorem pure_component_of_all_internal_two (F : NatForest) {Q : ℕ}
    (hQ : Q % 5 = 1)
    (hsmooth : ∀ p, F.Desc Q p → F.children p = ∅ →
      ∃ r t : ℕ, p+1 = 2^r*5^t)
    (htwo : AllInternalMultiplierTwo F Q) : PureMultiplierTwoComponent F Q := by
  refine ⟨?_, htwo⟩
  intro p hp hleaf
  obtain ⟨r, t, heq⟩ := hsmooth p hp hleaf
  have hpm := descendant_mod_five_of_all_internal_two F hQ htwo hp
  have htzero : t = 0 := by
    by_contra ht
    have hdiv : 5 ∣ p+1 := by
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_pow_self 5 ht) _
    have hz := Nat.dvd_iff_mod_eq_zero.mp hdiv
    rw [Nat.add_mod, hpm] at hz
    norm_num at hz
  exact ⟨r, by simpa [htzero] using heq⟩

theorem no_complete_quotient_all_internal_two (F : NatForest)
    {b p Q : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 4)
    (hpodd : Odd p) (hp : 1 < p)
    (hquot : Q*(5^b+1) = 5^(b*p)+1)
    (hQ : Q ∈ F.nodes)
    (hpositive : ∀ q, F.Desc Q q → 1 ≤ q)
    (hsmooth : ∀ q, F.Desc Q q → F.children q = ∅ →
      ∃ r t : ℕ, q+1 = 2^r*5^t) :
    ¬ AllInternalMultiplierTwo F Q := by
  intro htwo
  have hQmod := complete_quotient_mod_five (by omega : 0 < b) (by omega) hquot
  exact no_complete_quotient_pure_component F hb hpodd hp hquot hQ hpositive
    (pure_component_of_all_internal_two F hQmod hsmooth htwo)

/-- Smoothness of a leaf in the actual forest follows from its complete
ordinary successor factorization; no smooth-leaf premise is supplied. -/
theorem actual_five_leaf_smooth {a e Q q : ℕ} {P : Finset ℕ}
    (E : ExactData a e P) (hq : E.fiveForest.Desc Q q)
    (hleaf : E.fiveForest.children q = ∅) :
    ∃ r t : ℕ, q+1 = 2^r*5^t := by
  refine ⟨(q+1).factorization 2, (q+1).factorization 5, ?_⟩
  have hsplit := ordinary_factorization_split (Nat.succ_ne_zero q)
    (fun r hr => E.ordinary_not_sq_successor (E.D5_subset hq.target_mem) hr)
  have hempty : ordinaryFactors (q+1) = ∅ := hleaf
  simpa [hempty] using hsplit

/-- Every actual quotient component has a non-multiplier-two internal edge,
even when mixed terminal successors were initially allowed. -/
theorem actual_five_component_not_all_internal_two {a e b p Q : ℕ}
    {P : Finset ℕ} (E : ExactData a e P)
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hpodd : Odd p) (hp : 1 < p)
    (hquot : Q*(5^b+1) = 5^(b*p)+1) (hQ : Q ∈ E.D5) :
    ¬ AllInternalMultiplierTwo E.fiveForest Q := by
  apply no_complete_quotient_all_internal_two E.fiveForest hb hpodd hp hquot hQ
  · intro q hq
    exact (E.ordinary q (E.D5_subset hq.target_mem)).1.one_lt.le
  · intro q hq hleaf
    exact actual_five_leaf_smooth E hq hleaf

theorem actual_complete_quotient_not_all_internal_two {a e b p Q : ℕ}
    {P : Finset ℕ} (E : ExactData a e P)
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hpodd : Odd p) (hp : 1 < p)
    (he : e = b*p) (hquot : Q*(5^b+1) = 5^(b*p)+1) (hQo : Ordinary Q) :
    ¬ AllInternalMultiplierTwo E.fiveForest Q := by
  apply actual_five_component_not_all_internal_two E hb hpodd hp hquot
  apply E.mem_D5_iff_reach.mpr
  apply FiveReach.source hQo
  rw [he]
  exact ⟨5^b+1, hquot.symm⟩

/-- A concrete witness: some actual descendant edge has ratio other than 2.
In a unary component this is an exceptional internal multiplier. -/
theorem actual_complete_quotient_has_non_two_edge {a e b p Q : ℕ}
    {P : Finset ℕ} (E : ExactData a e P)
    (hb : b = 1 ∨ b = 2 ∨ b = 4) (hpodd : Odd p) (hp : 1 < p)
    (he : e = b*p) (hquot : Q*(5^b+1) = 5^(b*p)+1) (hQo : Ordinary Q) :
    ∃ q, E.fiveForest.Desc Q q ∧
      ∃ z ∈ E.fiveForest.children q, q+1 ≠ 2*z := by
  classical
  have hnot := actual_complete_quotient_not_all_internal_two E hb hpodd hp he hquot hQo
  unfold AllInternalMultiplierTwo at hnot
  obtain ⟨q, hq⟩ := not_forall.mp hnot
  obtain ⟨hdesc, hq⟩ := Classical.not_imp.mp hq
  obtain ⟨z, hz⟩ := not_forall.mp hq
  obtain ⟨hchild, hneq⟩ := Classical.not_imp.mp hz
  exact ⟨q, hdesc, z, hchild, hneq⟩

#print axioms pure_component_of_all_internal_two
#print axioms actual_five_component_not_all_internal_two
#print axioms actual_complete_quotient_not_all_internal_two
#print axioms actual_complete_quotient_has_non_two_edge

end Erdos1052Phase5.PureFiveChain
