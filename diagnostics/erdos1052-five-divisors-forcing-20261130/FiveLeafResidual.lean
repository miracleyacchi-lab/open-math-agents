/- SPDX-License-Identifier: Apache-2.0 -/
import FiveDivisorCount

/-!
# The residual odd exponent in a five-source forest with at most two leaves

The complete cyclotomic-packet theorem gives `v.divisors.card <= L5`.
For v > 1, a divisor set with at most two elements forces v to be prime.
No source-root count or primality of a quotient is assumed here.
-/

namespace Erdos1052Phase4

theorem prime_of_one_lt_card_divisors_le_two {v : ℕ}
    (hv : 1 < v) (hcard : v.divisors.card ≤ 2) : Nat.Prime v := by
  have hv0 : v ≠ 0 := by omega
  have hv1 : v ≠ 1 := by omega
  have hsubset : ({1, v} : Finset ℕ) ⊆ v.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨one_dvd v, hv0⟩
    · have heq : d = v := Finset.mem_singleton.mp hd
      subst d
      exact Nat.mem_divisors.mpr ⟨dvd_refl v, hv0⟩
  have heq : ({1, v} : Finset ℕ) = v.divisors :=
    Finset.eq_of_subset_of_card_le hsubset (by simpa [hv1.symm] using hcard)
  apply Nat.prime_def_lt.mpr
  refine ⟨by omega, ?_⟩
  intro d hd hdiv
  have hmem : d ∈ ({1, v} : Finset ℕ) := by
    rw [heq]
    exact Nat.mem_divisors.mpr ⟨hdiv, hv0⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | hV
  · exact h1
  · omega

theorem three_le_card_divisors_of_one_lt_not_prime {v : ℕ}
    (hv : 1 < v) (hnp : ¬ Nat.Prime v) : 3 ≤ v.divisors.card := by
  by_contra h
  exact hnp (prime_of_one_lt_card_divisors_le_two hv (by omega))

end Erdos1052Phase4

namespace Erdos1052Phase3.ExactData

open Erdos1052Phase4

variable {a e v s : ℕ} {P : Finset ℕ}

/-- With at most two actual five-source leaves, a nontrivial odd part
of the exponent must be prime. This holds for every dyadic exponent s. -/
theorem prime_odd_part_of_five_leaves_le_two (E : ExactData a e P)
    (hL : E.L5 ≤ 2) (hv : Odd v) (hv1 : 1 < v) (he : e = 2^s*v) :
    Nat.Prime v :=
  prime_of_one_lt_card_divisors_le_two hv1
    ((E.odd_part_divisor_count_le_five_leaves hv he).trans hL)

theorem three_le_five_leaves_of_composite_odd_part (E : ExactData a e P)
    (hv : Odd v) (hv1 : 1 < v) (hnp : ¬ Nat.Prime v) (he : e = 2^s*v) :
    3 ≤ E.L5 :=
  (three_le_card_divisors_of_one_lt_not_prime hv1 hnp).trans
    (E.odd_part_divisor_count_le_five_leaves hv he)

theorem six_le_total_leaves_of_composite_odd_part (E : ExactData a e P)
    (ha : 0 < a) (he2 : 2 ≤ e) (h8 : ¬ 8 ∣ e)
    (hv : Odd v) (hv1 : 1 < v) (hnp : ¬ Nat.Prime v) (he : e = 2^s*v) :
    6 ≤ E.Ltotal := by
  have htwo := E.three_le_binary_leaves ha he2 h8
  have hfive := E.three_le_five_leaves_of_composite_odd_part hv hv1 hnp he
  rw [E.total_leaves_eq_binary_add_five]
  omega

#print axioms prime_odd_part_of_five_leaves_le_two
#print axioms three_le_five_leaves_of_composite_odd_part
#print axioms six_le_total_leaves_of_composite_odd_part

end Erdos1052Phase3.ExactData
