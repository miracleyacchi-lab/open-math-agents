/- SPDX-License-Identifier: Apache-2.0 -/
import CompleteQuotientPureObstruction
import ExactFiveForest

/-!
# From an actual descendant component to the pure quotient obstruction

Purity is expressed by local child and leaf relations in the existing
finite decreasing forest.  The normal-form equation is a conclusion,
not an assumption in the forest obstruction.
-/

namespace Erdos1052Phase5.PureFiveChain

open Erdos1052Forest Erdos1052Phase3

/-- Every edge has multiplier two, and every terminal vertex has a
power-of-two successor.  This concerns all actual descendants of Q. -/
def PureMultiplierTwoComponent (F : NatForest) (Q : ℕ) : Prop :=
  (∀ p, F.Desc Q p → F.children p = ∅ → ∃ r : ℕ, p+1 = 2^r) ∧
  (∀ p, F.Desc Q p → ∀ q ∈ F.children p, p+1 = 2*q)

/-- Local pure-component relations imply the arithmetic normal form.
No assumption on primality, root status, or the normal form is used. -/
theorem pure_component_normal_form (F : NatForest) {Q : ℕ}
    (hQ : Q ∈ F.nodes)
    (hpositive : ∀ p, F.Desc Q p → 1 ≤ p)
    (hpure : PureMultiplierTwoComponent F Q) :
    ∃ h R : ℕ, Q-1 = 2^h*(2^R-1) := by
  classical
  have hall : ∀ p, F.Desc Q p → ∃ h R : ℕ, p-1 = 2^h*(2^R-1) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases hempty : F.children p = ∅
      · obtain ⟨r, hr⟩ := hpure.1 p hp hempty
        have hrpos : 0 < r := by
          by_contra h
          have hrzero : r = 0 := by omega
          have hpp := hpositive p hp
          simp only [hrzero, pow_zero] at hr
          omega
        have hrsub : (r-1)+1 = r := Nat.sub_add_cancel hrpos
        have hpower : 2^r = 2^(r-1)*2 := by
          conv_lhs => rw [← hrsub, pow_succ]
        have hone : 1 ≤ 2^(r-1) := Nat.one_le_pow _ _ (by decide)
        refine ⟨1, r-1, ?_⟩
        norm_num only [pow_one]
        rw [hpower] at hr
        omega
      · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hdesc : F.Desc Q q := NatForest.Desc.step hp hq
        obtain ⟨h, R, hform⟩ := ih q (F.child_lt hp.target_mem hq) hdesc
        have hstep := hpure.2 p hp q hq
        have hpp := hpositive p hp
        have hqp := hpositive q hdesc
        have hsub : p-1 = 2*(q-1) := by omega
        refine ⟨h+1, R, ?_⟩
        rw [hsub, hform, pow_succ]
        ring
  exact hall Q (NatForest.Desc.refl hQ)

/-- A complete five-source quotient cannot label a positive pure
multiplier-two component in any decreasing forest. -/
theorem no_complete_quotient_pure_component (F : NatForest)
    {b p Q : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 4)
    (hpodd : Odd p) (hp : 1 < p)
    (hquot : Q*(5^b+1) = 5^(b*p)+1)
    (hQ : Q ∈ F.nodes)
    (hpositive : ∀ q, F.Desc Q q → 1 ≤ q) :
    ¬ PureMultiplierTwoComponent F Q := by
  intro hpure
  obtain ⟨h, R, hform⟩ := pure_component_normal_form F hQ hpositive hpure
  exact no_complete_quotient_pure_tail hb hpodd hp hquot hform

/-- The obstruction instantiated on the actual five-source forest
constructed from ExactBalance. No chosen-factor forest is substituted. -/
theorem actual_five_component_not_pure {a e b p Q : ℕ} {P : Finset ℕ}
    (E : ExactData a e P) (hb : b = 1 ∨ b = 2 ∨ b = 4)
    (hpodd : Odd p) (hp : 1 < p)
    (hquot : Q*(5^b+1) = 5^(b*p)+1)
    (hQ : Q ∈ E.D5) :
    ¬ PureMultiplierTwoComponent E.fiveForest Q := by
  apply no_complete_quotient_pure_component E.fiveForest hb hpodd hp hquot hQ
  intro q hq
  exact (E.ordinary q (E.D5_subset hq.target_mem)).1.one_lt.le

/-- When Q is an ordinary prime equal to the complete quotient, actual
five-forest membership follows from the source equality itself. -/
theorem actual_complete_quotient_not_pure {a e b p Q : ℕ} {P : Finset ℕ}
    (E : ExactData a e P) (hb : b = 1 ∨ b = 2 ∨ b = 4)
    (hpodd : Odd p) (hp : 1 < p) (he : e = b*p)
    (hquot : Q*(5^b+1) = 5^(b*p)+1) (hQo : Ordinary Q) :
    ¬ PureMultiplierTwoComponent E.fiveForest Q := by
  apply actual_five_component_not_pure E hb hpodd hp hquot
  apply E.mem_D5_iff_reach.mpr
  apply FiveReach.source hQo
  rw [he]
  exact ⟨5^b+1, hquot.symm⟩

#print axioms pure_component_normal_form
#print axioms no_complete_quotient_pure_component
#print axioms actual_five_component_not_pure
#print axioms actual_complete_quotient_not_pure

end Erdos1052Phase5.PureFiveChain
