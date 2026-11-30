/- SPDX-License-Identifier: Apache-2.0 -/
import NeutralBridge
import Mathlib.Tactic.NormNum.Prime
import PrimeIndex67Certificate

/-!
The ordinary support of the full two-source balance is squarefree.
A certified source factor at exponent 67 forces 7717, then 17, whose
successor has a square factor 3. This rules out every odd multiple of 67.
It is an exponent exclusion, not the uniform bound requested by H2.
-/

namespace Erdos1052PrimeIndex67

open scoped BigOperators
open Erdos1052Construction

theorem support_product_squarefree {P : Finset ℕ}
    (hP : OrdinarySupport P) : Squarefree (∏ p ∈ P, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq ↦ ?_) (fun p hp ↦ (hP p hp).1.squarefree)
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq

theorem seventeen_not_mem {a e : ℕ} {P : Finset ℕ}
    (hP : OrdinarySupport P) (hE : ExactBalance a e P) : 17 ∉ P := by
  intro h17
  have hs : 9 ∣ ∏ p ∈ P, (p+1) :=
    dvd_trans (by norm_num : 9 ∣ (17:ℕ)+1)
      (Finset.dvd_prod_of_mem (fun p : ℕ ↦ p+1) h17)
  have ht : 9 ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) := by
    rw [← hE]
    exact dvd_mul_of_dvd_right hs _
  have hc : Nat.Coprime 9 (2^(a+1)*5^e) := by
    apply Nat.Coprime.mul_right
    · exact (by decide : Nat.Coprime 9 2).pow_right _
    · exact (by decide : Nat.Coprime 9 5).pow_right _
  have hnine : 9 ∣ ∏ p ∈ P, p := hc.dvd_of_dvd_mul_left ht
  exact (Nat.squarefree_iff_prime_squarefree.mp (support_product_squarefree hP)
    3 (by decide)) hnine

theorem odd_five_exponent_not_dvd_67_of_certificate
    (hprime : Nat.Prime 11293772630057337854244300009061892827351888021)
    {a e : ℕ} {P : Finset ℕ} (hP : OrdinarySupport P)
    (hE : ExactBalance a e P) (he : Odd e) : ¬ 67 ∣ e := by
  rintro ⟨m, rfl⟩
  have hm : Odd m := by
    obtain ⟨k, hk⟩ := he
    exact ⟨m / 2, by omega⟩
  have hd : (5:ℕ)^67+1 ∣ 5^(67*m)+1 := by
    simpa only [pow_mul, one_pow] using
      (Odd.nat_add_dvd_pow_add_pow (x := (5:ℕ)^67) (y := 1) hm)
  have hbase : 11293772630057337854244300009061892827351888021 ∣
      (5:ℕ)^67+1 := by norm_num
  have hroot : 11293772630057337854244300009061892827351888021 ∈ P := by
    apply (Erdos1052Rigidity.source_support_flow hP hE hprime
      (by norm_num) (by norm_num)).mpr
    exact Or.inl (dvd_mul_of_dvd_right (hbase.trans hd) _)
  have h7717 : 7717 ∈ P := by
    apply (Erdos1052Rigidity.source_support_flow hP hE
      (by norm_num : Nat.Prime 7717) (by norm_num) (by norm_num)).mpr
    exact Or.inr ⟨_, hroot, by norm_num, by norm_num⟩
  have h17 : 17 ∈ P := by
    apply (Erdos1052Rigidity.source_support_flow hP hE
      (by decide : Nat.Prime 17) (by norm_num) (by norm_num)).mpr
    exact Or.inr ⟨7717, h7717, by norm_num, by norm_num⟩
  exact seventeen_not_mem hP hE h17

theorem odd_five_exponent_not_dvd_67
    {a e : ℕ} {P : Finset ℕ} (hP : OrdinarySupport P)
    (hE : ExactBalance a e P) (he : Odd e) : ¬ 67 ∣ e :=
  odd_five_exponent_not_dvd_67_of_certificate cyclotomic_prime hP hE he

/-- A new residue exclusion in the same form as the original H2 filters.
There is no a/e upper-bound assumption. -/
theorem five_exponent_mod_134_ne_67
    {a e : ℕ} {P : Finset ℕ} (hP : OrdinarySupport P)
    (hE : ExactBalance a e P) : e % 134 ≠ 67 := by
  intro hres
  have hdiv := Nat.mod_add_div e 134
  have he : Odd e := ⟨67*(e/134)+33, by omega⟩
  have h67 : 67 ∣ e := ⟨2*(e/134)+1, by omega⟩
  exact odd_five_exponent_not_dvd_67 hP hE he h67

#print axioms support_product_squarefree
#print axioms seventeen_not_mem
#print axioms odd_five_exponent_not_dvd_67_of_certificate
#print axioms odd_five_exponent_not_dvd_67
#print axioms five_exponent_mod_134_ne_67

end Erdos1052PrimeIndex67
