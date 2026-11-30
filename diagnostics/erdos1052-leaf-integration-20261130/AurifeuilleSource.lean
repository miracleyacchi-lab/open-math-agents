/- SPDX-License-Identifier: Apache-2.0 -/
import UnaryArithmetic
import SourceFiveCap
import Mathlib.Data.Nat.GCD.BigOperators

open scoped BigOperators

namespace Erdos1052Phase3

theorem half_difference (m : ℕ) : halfPlus m = halfMinus m + 4*2^m := by
  have hp : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
  have hs := Nat.sub_add_cancel hp
  dsimp [halfPlus, halfMinus]
  nlinarith

theorem half_product (m : ℕ) :
    halfMinus m * halfPlus m = 2^(4*m+2)+1 := by
  have hp : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
  have hx : 2^m = (2^m-1)+1 := by omega
  have he : 2^(4*m+2) = 4*(2^m)^4 := by
    rw [show 4*m+2=m*4+2 by omega, pow_add, pow_mul]
    norm_num
    ring
  rw [he]
  dsimp [halfMinus, halfPlus]
  rw [hx]
  simp only [Nat.add_sub_cancel]
  ring

theorem halves_coprime (m : ℕ) : (halfMinus m).Coprime (halfPlus m) := by
  apply Nat.coprime_of_dvd
  intro p hp hminus hplus
  have hodd : Odd (halfMinus m) := by
    refine ⟨2^m*(2^m-1), ?_⟩
    dsimp [halfMinus]
    ring
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    have hc := hodd.coprime_two_right
    exact (Nat.Prime.not_dvd_one Nat.prime_two)
      (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd hminus (dvd_refl 2))
  have hd : p ∣ 4*2^m := by
    have hsub : halfPlus m-halfMinus m=4*2^m := by rw [half_difference]; omega
    rw [← hsub]
    exact Nat.dvd_sub hplus hminus
  rcases hp.dvd_mul.mp hd with h4 | hx
  · have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h4)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2')
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hx))

theorem halves_gt_twenty_five {m : ℕ} (hm : 3 ≤ m) :
    25 < halfMinus m ∧ 25 < halfPlus m := by
  have hx : 8 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have hxminus : 7 ≤ 2^m-1 := by omega
  have hxplus : 9 ≤ 2^m+1 := by omega
  constructor
  · calc
      25 < 2*8*7+1 := by decide
      _ ≤ halfMinus m := Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) hxminus) 1
  · calc
      25 < 2*8*9+1 := by decide
      _ ≤ halfPlus m := Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) hxplus) 1

theorem uncharged_half_not_five (m : ℕ) : ¬ 5 ∣ unchargedHalf m := by
  have hc : m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 := by omega
  have hp := Nat.two_pow_pos m
  rcases hc with h | h | h | h
  · have hx : 2^m % 5=1 := by rw [two_pow_mod_five, h]; norm_num
    have hs : (2^m-1)%5=0 := by omega
    simp only [unchargedHalf, h]
    norm_num [halfMinus, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hx, hs]
  · have hx : 2^m % 5=2 := by rw [two_pow_mod_five, h]; norm_num
    simp only [unchargedHalf, h]
    norm_num [halfPlus, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hx]
  · have hx : 2^m % 5=4 := by rw [two_pow_mod_five, h]; norm_num
    simp only [unchargedHalf, h]
    norm_num [halfPlus, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hx]
  · have hx : 2^m % 5=3 := by rw [two_pow_mod_five, h]; norm_num
    have hs : (2^m-1)%5=2 := by omega
    simp only [unchargedHalf, h]
    norm_num [halfMinus, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hx, hs]

theorem uncharged_half_pair {m : ℕ} (hm : 3 ≤ m) :
    ∃ B : ℕ, 25 < unchargedHalf m ∧ 25 < B ∧
      (unchargedHalf m).Coprime B ∧
      unchargedHalf m*B=2^(4*m+2)+1 := by
  obtain ⟨hminus, hplus⟩ := halves_gt_twenty_five hm
  by_cases hc : m%4=1 ∨ m%4=2
  · refine ⟨halfMinus m, ?_, hminus, ?_, ?_⟩
    · simpa [unchargedHalf, hc] using hplus
    · simpa [unchargedHalf, hc] using (halves_coprime m).symm
    · simpa [unchargedHalf, hc, mul_comm] using half_product m
  · refine ⟨halfPlus m, ?_, hplus, ?_, ?_⟩
    · simpa [unchargedHalf, hc] using hminus
    · simpa [unchargedHalf, hc] using halves_coprime m
    · simpa [unchargedHalf, hc] using half_product m

namespace BinarySource

theorem root_dvd_large_factor {a N : ℕ} (F : BinarySource a)
    (hN : 25 < N) (hdiv : N ∣ 2^a+1) :
    ∃ p ∈ F.roots, p ∣ N := by
  classical
  by_contra! hn
  have hcop : N.Coprime (∏ p ∈ F.roots, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ((F.prime p (F.root_mem_nodes hp)).coprime_iff_not_dvd.mpr (hn p hp)).symm
  rw [F.source_eq] at hdiv
  have hd : N ∣ 5^F.c := hcop.dvd_of_dvd_mul_right hdiv
  have hle : N ≤ 5^F.c := Nat.le_of_dvd (by positivity) hd
  have hbound : 5^F.c ≤ 25 :=
    Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) F.five_source_exponent_le_two
  omega

theorem large_uncharged_factor_is_root {a A B : ℕ} (F : BinarySource a)
    (hleaves : F.leaves.card ≤ 2) (hA : 25 < A) (hB : 25 < B)
    (hcop : A.Coprime B) (hprod : A*B=2^a+1) (hfive : ¬ 5 ∣ A) :
    A ∈ F.roots ∧ F.roots.card = 2 := by
  classical
  have hdivA : A ∣ 2^a+1 := ⟨B, hprod.symm⟩
  have hdivB : B ∣ 2^a+1 := ⟨A, by simpa [mul_comm] using hprod.symm⟩
  obtain ⟨r, hr, hrA⟩ := F.root_dvd_large_factor hA hdivA
  obtain ⟨s, hs, hsB⟩ := F.root_dvd_large_factor hB hdivB
  have hne : r ≠ s := by
    intro he
    subst s
    have hd := Nat.dvd_gcd hrA hsB
    rw [hcop.gcd_eq_one] at hd
    exact (F.prime r (F.root_mem_nodes hr)).not_dvd_one hd
  have hcardlower : 2 ≤ F.roots.card := by
    have hsub : {r,s} ⊆ F.roots := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    simpa [hne] using hcard
  have hcardupper : F.roots.card ≤ 2 :=
    F.toNatForest.card_roots_le_card_leaves.trans hleaves
  have hcard : F.roots.card=2 := by omega
  have herasecard : (F.roots.erase s).card=1 := by
    rw [Finset.card_erase_of_mem hs, hcard]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp herasecard
  have humem : u ∈ F.roots.erase s := by rw [hu]; simp
  have hunode := F.root_mem_nodes (Finset.mem_of_mem_erase humem)
  have hrootprod : (∏ p ∈ F.roots, p) = s*u := by
    rw [← Finset.mul_prod_erase _ _ hs, hu, Finset.prod_singleton]
  have hcop5 : A.Coprime 5 :=
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hfive).symm
  have hcops : A.Coprime s := Nat.Coprime.of_dvd_right hsB hcop
  have hcopblock : A.Coprime (5^F.c*s) := (hcop5.pow_right _).mul_right hcops
  rw [F.source_eq, hrootprod, ← mul_assoc] at hdivA
  have hAu : A ∣ u := hcopblock.dvd_of_dvd_mul_left hdivA
  rcases (Nat.dvd_prime (F.prime u hunode)).mp hAu with he | he
  · omega
  · exact ⟨he ▸ Finset.mem_of_mem_erase humem, hcard⟩

theorem large_four_m_two_impossible {m : ℕ} (F : BinarySource (4*m+2))
    (hm : 3 ≤ m) (hleaves : F.leaves.card ≤ 2) : False := by
  obtain ⟨B, hA, hB, hcop, hprod⟩ := uncharged_half_pair hm
  obtain ⟨hroot, hcard⟩ := F.large_uncharged_factor_is_root hleaves hA hB hcop
    hprod (uncharged_half_not_five m)
  have hclosure := F.unaryClosure
    (fun p hp => F.toNatForest.children_card_le_one_of_card_leaves_le_two hcard hleaves hp)
  exact no_unary_uncharged_half hclosure hm (F.root_mem_nodes hroot)

#print axioms large_four_m_two_impossible

end BinarySource
end Erdos1052Phase3

