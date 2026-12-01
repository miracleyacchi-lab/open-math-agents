import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
  Coin arithmetic for OEIS A153330 conjecture 3.
  This is a universally valid elementary auxiliary lemma, not a proof
  about Collatz stopping-time differences.
  This copy narrows imports and checks the original two theorem statements.
-/

namespace OMA.Oeis153330

/-- Frobenius coin bound for 5 and 8: every natural n >= 28 is representable.
    Five residue classes modulo 5 give y = 0,2,4,1,3 respectively. -/
theorem five_eight_representable_of_ge (n : ℕ) (hn : 28 ≤ n) :
    ∃ x y : ℕ, n = 5*x + 8*y := by
  have hmod : n % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases hr : n % 5
  · refine ⟨n/5, 0, ?_⟩
    omega
  · refine ⟨(n-16)/5, 2, ?_⟩
    omega
  · refine ⟨(n-32)/5, 4, ?_⟩
    omega
  · refine ⟨(n-8)/5, 1, ?_⟩
    omega
  · refine ⟨(n-24)/5, 3, ?_⟩
    omega

/-- Any absolute value not represented by 5*x + 8*y is less than 28.
This theorem does not identify those values or prove their exclusion from
a Collatz step-difference sequence. -/
theorem only_small_obstruction (v : ℤ)
    (hneg : ¬ ∃ x y : ℕ, v.natAbs = 5*x + 8*y) :
    v.natAbs < 28 := by
  by_contra h
  have hv : 28 ≤ v.natAbs := by omega
  exact hneg (five_eight_representable_of_ge v.natAbs hv)

#print axioms OMA.Oeis153330.five_eight_representable_of_ge
#print axioms OMA.Oeis153330.only_small_obstruction
end OMA.Oeis153330
