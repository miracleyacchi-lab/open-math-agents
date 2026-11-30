/- SPDX-License-Identifier: Apache-2.0 -/
import ExactExplicitBound
import UnitaryNormalization

/-!
# Explicit bounded-complexity bounds for the original integer n

The literal upstream unitary-perfect predicate and unique repeated odd
prime hypothesis normalize to ExactData by the unchanged prior theorem.
The bounds on actual leaves and actual internal exceptions remain
explicit hypotheses. This file does not assert the original open H2.
-/

open Erdos1052Phase3
open Erdos1052Phase7.FiniteThreshold

namespace Erdos1052Phase3.UnitaryNormalization

/-- Actual internal exceptional vertices, defined directly from n. Leaves
are excluded even when their smooth multiplier is different from two. -/
noncomputable def actualInternalExceptions (n : ℕ) : Finset ℕ :=
  (ordinaryFactors n).filter (fun p =>
    ordinaryFactors (p+1) ≠ ∅ ∧ ExactData.smoothMultiplier p ≠ 2)

theorem normalized_internalExceptions_eq {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    (exactData hn hr).internalExceptions = actualInternalExceptions n := by
  ext p
  simp only [ExactData.internalExceptions, actualInternalExceptions,
    Finset.mem_filter, Erdos1052Forest.NatForest.mem_nonLeaves,
    ExactData.allForest_nodes, ExactData.allForest_children]
  tauto

theorem normalized_five_exponent (n : ℕ) :
    n.factorization 5 = padicValNat 5 n :=
  Nat.factorization_def n (show Nat.Prime 5 by decide)

/-- A fully checked n-level version of the explicit conditional bound.
The structural bounds are hypotheses on n's actual full two-source forest. -/
theorem upstream_bounded_complexity_exponents {n L0 K0 : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hL : (actualLeaves n).card ≤ L0)
    (hK : (actualInternalExceptions n).card ≤ K0) :
    max (padicValNat 2 n) (padicValNat 5 n) ≤ exponentCap L0 K0 := by
  have hL' : (exactData hn hr).Ltotal ≤ L0 := hL
  have hK' : (exactData hn hr).Ktotal ≤ K0 := by
    simpa only [ExactData.Ktotal, normalized_internalExceptions_eq hn hr] using hK
  have h := (exactData hn hr).explicit_max_bound hL' hK'
  simpa only [normalized_dyadic_exponent, normalized_five_exponent] using h

theorem upstream_bounded_complexity_dyadic {n L0 K0 : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hL : (actualLeaves n).card ≤ L0)
    (hK : (actualInternalExceptions n).card ≤ K0) :
    padicValNat 2 n ≤ exponentCap L0 K0 :=
  (le_max_left _ _).trans (upstream_bounded_complexity_exponents hn hr hL hK)

/-- Effective escape, without claiming that either alternative is impossible. -/
theorem upstream_complexity_escape {n L0 K0 : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hx : exponentCap L0 K0 < max (padicValNat 2 n) (padicValNat 5 n)) :
    L0 < (actualLeaves n).card ∨ K0 < (actualInternalExceptions n).card := by
  by_contra h
  have hL : (actualLeaves n).card ≤ L0 := by omega
  have hK : (actualInternalExceptions n).card ≤ K0 := by omega
  have := upstream_bounded_complexity_exponents hn hr hL hK
  omega

#print axioms normalized_internalExceptions_eq
#print axioms upstream_bounded_complexity_exponents
#print axioms upstream_bounded_complexity_dyadic
#print axioms upstream_complexity_escape

end Erdos1052Phase3.UnitaryNormalization
