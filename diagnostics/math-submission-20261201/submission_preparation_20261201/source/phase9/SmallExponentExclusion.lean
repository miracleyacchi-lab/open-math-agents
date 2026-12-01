/- SPDX-License-Identifier: Apache-2.0 -/
import BalanceCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime

open scoped BigOperators

namespace Erdos1052Phase3
namespace ExactData

variable {a e : ℕ} {P : Finset ℕ} (E : ExactData a e P)

def cost (p : ℕ) : ℕ := (p+1).factorization 2

private theorem factorization_two_eq {n k : ℕ} (hn : n ≠ 0)
    (hlo : 2^k ∣ n) (hhi : ¬ 2^(k+1) ∣ n) : n.factorization 2=k := by
  have hl := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hlo
  have hu : n.factorization 2 < k+1 := by
    by_contra! h
    exact hhi ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h)
  omega

@[simp] private theorem factorization_four_two : (4:ℕ).factorization 2=2 := by
  apply factorization_two_eq <;> norm_num
@[simp] private theorem factorization_eight_two : (8:ℕ).factorization 2=3 := by
  apply factorization_two_eq <;> norm_num
@[simp] private theorem factorization_fourteen_two : (14:ℕ).factorization 2=1 := by
  apply factorization_two_eq <;> norm_num
@[simp] private theorem factorization_forty_two_two : (42:ℕ).factorization 2=1 := by
  apply factorization_two_eq <;> norm_num
@[simp] private theorem factorization_314_two : (314:ℕ).factorization 2=1 := by
  apply factorization_two_eq <;> norm_num
@[simp] private theorem factorization_158_two : (158:ℕ).factorization 2=1 := by
  apply factorization_two_eq <;> norm_num
@[simp] private theorem factorization_eighty_two : (80:ℕ).factorization 2=4 := by
  apply factorization_two_eq <;> norm_num

theorem five_source_factorization_two (e : ℕ) :
    (5^e+1).factorization 2 = 1 := by
  have hmod : (5^e+1)%4=2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  have hdiv : 2 ∣ 5^e+1 := by omega
  have hnot : ¬ 4 ∣ 5^e+1 := by omega
  have hlo := (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hdiv
  have hhi : (5^e+1).factorization 2 < 2 := by
    by_contra! h
    exact hnot ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr h)
  omega

include E

theorem cost_pos {p : ℕ} (hp : p ∈ P) : 0 < cost p := by
  have ho := (E.ordinary p hp).1.odd_of_ne_two (E.ordinary p hp).2.1
  have hd : 2 ∣ p+1 := even_iff_two_dvd.mp ho.add_one
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hd

theorem cost_sum (ha : 0 < a) : (∑ p ∈ P, cost p) = a := by
  have htwo : (2^a+1).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hd : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
    omega
  have hPpos : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (E.ordinary p hp).1.ne_zero)
  have hprod : (∏ p ∈ P, p).factorization 2=0 := by
    rw [Nat.factorization_prod (fun p hp => (E.ordinary p hp).1.ne_zero),
      Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (E.ordinary p hp).2.1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (E.ordinary p hp).1).mp hd).symm
  have hshiftpos : (∏ p ∈ P, (p+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by omega)
  have hshift : (∏ p ∈ P, (p+1)).factorization 2 = ∑ p ∈ P, cost p := by
    rw [Nat.factorization_prod (fun p hp => by omega), Finsupp.finsetSum_apply]
    rfl
  have hfac := congrArg (fun n : ℕ => n.factorization 2) E.balance
  change (((2^a+1)*(5^e+1)*(∏ p ∈ P,(p+1))).factorization 2) =
    ((2^(a+1)*5^e*(∏ p ∈ P,p)).factorization 2) at hfac
  rw [Nat.factorization_mul (by positivity) hshiftpos,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hPpos,
      Nat.factorization_mul (by positivity) (by positivity)] at hfac
  simp only [Finsupp.add_apply] at hfac
  rw [htwo, five_source_factorization_two e, hshift, hprod,
    Nat.factorization_pow_self Nat.prime_two] at hfac
  have hfive : (5^e).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have := Nat.prime_two.dvd_of_dvd_pow hd
    norm_num at this
  rw [hfive] at hfac
  omega

theorem subset_cost_le (ha : 0 < a) {S : Finset ℕ} (hS : S ⊆ P) :
    (∑ p ∈ S, cost p) ≤ a := by
  rw [← E.cost_sum ha]
  exact Finset.sum_le_sum_of_subset hS

theorem eq_of_subset_cost_eq (ha : 0 < a) {S : Finset ℕ}
    (hS : S ⊆ P) (hcost : (∑ p ∈ S, cost p)=a) : P=S := by
  classical
  apply Finset.Subset.antisymm
  · intro p hp
    by_contra hn
    have hins : insert p S ⊆ P := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hp
      · exact hS hq
    have hle := E.subset_cost_le ha hins
    rw [Finset.sum_insert hn, hcost] at hle
    have hpos := E.cost_pos hp
    omega
  · exact hS

theorem five_source_not_successor {p q : ℕ} (hp : p ∈ P)
    (hq : Ordinary q) (hs : q ∣ 5^e+1) : ¬ q ∣ p+1 := by
  intro hd
  have hdp := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)
  apply E.not_sq_dvd_left hq
  dsimp [leftSide]
  rw [mul_assoc, pow_two]
  exact dvd_mul_of_dvd_right (mul_dvd_mul hs hdp) _

omit E in
theorem five_source_divisor_of_residue {d q : ℕ}
    (hres : e%(2*d)=d) (hd : q ∣ 5^d+1) : q ∣ 5^e+1 := by
  have he : e=d*(2*(e/(2*d))+1) := by
    have := Nat.mod_add_div e (2*d)
    nlinarith
  rw [he, pow_mul]
  exact hd.trans (by
    simpa only [one_pow] using
      (odd_two_mul_add_one (e/(2*d))).nat_add_dvd_pow_add_pow (5^d) 1)

omit E in
theorem exponent_cases (h8 : ¬ 8 ∣ e) :
    e%2=1 ∨ e%4=2 ∨ e%8=4 := by
  have hn : e%8 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using h8
  omega

theorem three_mem_of_e_odd (ho : e%2=1) : 3 ∈ P :=
  E.five_source_mem (by norm_num [Ordinary])
    (five_source_divisor_of_residue (d:=1) ho (by norm_num))

theorem thirteen_mem_of_e_two (he : e%4=2) : 13 ∈ P :=
  E.five_source_mem (by norm_num [Ordinary])
    (five_source_divisor_of_residue (d:=2) he (by norm_num))

theorem big_chain_of_e_four (he : e%8=4) :
    313 ∈ P ∧ 157 ∈ P ∧ 79 ∈ P := by
  have h313 : 313 ∈ P := E.five_source_mem (by norm_num [Ordinary])
    (five_source_divisor_of_residue (d:=4) he (by norm_num))
  have h157 : 157 ∈ P := E.successor_mem h313 (by norm_num [Ordinary]) (by norm_num)
  have h79 : 79 ∈ P := E.successor_mem h157 (by norm_num [Ordinary]) (by norm_num)
  exact ⟨h313,h157,h79⟩

theorem exclude_a_one : a ≠ 1 := by
  intro ha
  subst a
  have h3 : 3 ∈ P := E.source_mem (by norm_num [Ordinary]) (by norm_num)
  have hle := E.subset_cost_le (by decide : 0 < 1)
    (show ({3}:Finset ℕ) ⊆ P by simpa using h3)
  norm_num [cost] at hle

theorem exclude_a_two (he : 2 ≤ e) (h8 : ¬ 8 ∣ e) : a ≠ 2 := by
  intro ha
  subst a
  rcases exponent_cases h8 with ho | ht | hf
  · have h3 := E.three_mem_of_e_odd ho
    have hS : ({3}:Finset ℕ) ⊆ P := by simpa using h3
    have hP := E.eq_of_subset_cost_eq (by decide : 0 < 2) hS (by norm_num [cost])
    have hb := E.balance
    rw [hP] at hb
    norm_num [ExactBalance] at hb
    have hpow : 25 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) he
    omega
  · have h13 := E.thirteen_mem_of_e_two ht
    have h7 : 7 ∈ P := E.successor_mem h13 (by norm_num [Ordinary]) (by norm_num)
    have hle := E.subset_cost_le (by decide : 0 < 2)
      (show ({13,7}:Finset ℕ) ⊆ P by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption)
    norm_num [cost] at hle
  · obtain ⟨h313,h157,h79⟩ := E.big_chain_of_e_four hf
    have hle := E.subset_cost_le (by decide : 0 < 2)
      (show ({313,157,79}:Finset ℕ) ⊆ P by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption)
    norm_num [cost] at hle

theorem exclude_a_six (he : 2 ≤ e) (h8 : ¬ 8 ∣ e) : a ≠ 6 := by
  intro ha
  subst a
  have h13 : 13 ∈ P := E.source_mem (by norm_num [Ordinary]) (by norm_num)
  have h7 : 7 ∈ P := E.successor_mem h13 (by norm_num [Ordinary]) (by norm_num)
  rcases exponent_cases h8 with ho | ht | hf
  · have h3 := E.three_mem_of_e_odd ho
    have hS : ({3,7,13}:Finset ℕ) ⊆ P := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have hP := E.eq_of_subset_cost_eq (by decide : 0 < 6) hS (by norm_num [cost])
    have hb := E.balance
    rw [hP] at hb
    norm_num [ExactBalance] at hb
    have hpow : 25 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) he
    omega
  · exact E.sources_disjoint (by norm_num [Ordinary] : Ordinary 13) (by norm_num)
      (five_source_divisor_of_residue (d:=2) ht (by norm_num))
  · obtain ⟨h313,h157,h79⟩ := E.big_chain_of_e_four hf
    have hle := E.subset_cost_le (by decide : 0 < 6)
      (show ({13,7,313,157,79}:Finset ℕ) ⊆ P by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption)
    norm_num [cost] at hle

theorem exclude_a_ten (h8 : ¬ 8 ∣ e) : a ≠ 10 := by
  intro ha
  subst a
  have h41 : 41 ∈ P := E.source_mem (by norm_num [Ordinary]) (by norm_num)
  have h3 : 3 ∈ P := E.successor_mem h41 (by norm_num [Ordinary]) (by norm_num)
  have h7 : 7 ∈ P := E.successor_mem h41 (by norm_num [Ordinary]) (by norm_num)
  rcases exponent_cases h8 with ho | ht | hf
  · exact E.five_source_not_successor h41 (by norm_num [Ordinary] : Ordinary 3)
      (five_source_divisor_of_residue (d:=1) ho (by norm_num)) (by norm_num)
  · have h13 := E.thirteen_mem_of_e_two ht
    have hh := E.unique_parent h13 h41 (by norm_num [Ordinary] : Ordinary 7)
      (by norm_num) (by norm_num)
    norm_num at hh
  · obtain ⟨h313,h157,h79⟩ := E.big_chain_of_e_four hf
    have hle := E.subset_cost_le (by decide : 0 < 10)
      (show ({41,3,7,313,157,79}:Finset ℕ) ⊆ P by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    norm_num [cost] at hle

theorem excludes_small_binary_exponents (he : 2 ≤ e) (h8 : ¬ 8 ∣ e) :
    a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 6 ∧ a ≠ 10 :=
  ⟨E.exclude_a_one, E.exclude_a_two he h8, E.exclude_a_six he h8, E.exclude_a_ten h8⟩

#print axioms cost_sum
#print axioms excludes_small_binary_exponents

end ExactData
end Erdos1052Phase3

