/- SPDX-License-Identifier: Apache-2.0 -/
import SmoothLeafTail
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat

/-!
# A finite smooth-grid bound with no cardinality premise

The proof bounds a finite set of exponent pairs by a small rectangle and
two geometric tails. It uses no infinite sum or analytic limiting step.
-/

open scoped BigOperators

namespace Erdos1052Phase8.SmoothGridTail

theorem finite_geometric_tail (s : Finset ℕ) {r : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) (hk : ∀ i ∈ s, k ≤ i) :
    (∑ i ∈ s, r^i) ≤ r^k/(1-r) := by
  classical
  let N := max k (s.sup id + 1)
  have hkN : k ≤ N := le_max_left _ _
  have hsub : s ⊆ Finset.Ico k N := by
    intro i hi
    apply Finset.mem_Ico.mpr
    refine ⟨hk i hi, ?_⟩
    have hiSup : i ≤ s.sup id := Finset.le_sup (f := id) hi
    have hN : s.sup id + 1 ≤ N := le_max_right _ _
    omega
  have hsum : (∑ i ∈ s, r^i) ≤ ∑ i ∈ Finset.Ico k N, r^i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hr0 _)
  have hgeom := geom_sum_Ico_mul_neg r hkN
  have hnon : 0 ≤ r^N := pow_nonneg hr0 N
  apply hsum.trans
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
  linarith

theorem finite_double_geometric_tail (s : Finset (ℕ × ℕ)) {r u : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (k j : ℕ) (hk : ∀ z ∈ s, k ≤ z.1) (hj : ∀ z ∈ s, j ≤ z.2) :
    (∑ z ∈ s, r^z.1*u^z.2) ≤ (r^k/(1-r))*(u^j/(1-u)) := by
  classical
  let hs := s.image Prod.fst
  let ts := s.image Prod.snd
  have hsub : s ⊆ hs ×ˢ ts := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩,
      Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have hprod : (∑ z ∈ s, r^z.1*u^z.2) ≤
      (∑ h ∈ hs, r^h)*(∑ t ∈ ts, u^t) := by
    calc
      _ ≤ ∑ z ∈ hs ×ˢ ts, r^z.1*u^z.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
  have hh : (∑ h ∈ hs, r^h) ≤ r^k/(1-r) := by
    apply finite_geometric_tail hs hr0 hr1 k
    intro h hh
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hh
    subst h
    exact hk z hz
  have ht : (∑ t ∈ ts, u^t) ≤ u^j/(1-u) := by
    apply finite_geometric_tail ts hu0 hu1 j
    intro t ht
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp ht
    subst t
    exact hj z hz
  have hh0 : 0 ≤ ∑ h ∈ hs, r^h := Finset.sum_nonneg (fun _ _ => pow_nonneg hr0 _)
  have ht0 : 0 ≤ ∑ t ∈ ts, u^t := Finset.sum_nonneg (fun _ _ => pow_nonneg hu0 _)
  apply hprod.trans
  exact mul_le_mul hh ht ht0 (by positivity)

/-- A capped finite grid sum. Its bound is independent of the number or
maximum size of exponent pairs in s. -/
theorem capped_smooth_grid (s : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℚ) (m : ℕ)
    (hh : ∀ z ∈ s, 1 ≤ z.1)
    (hcap : ∀ z ∈ s, w z ≤ 1/(2:ℚ)^m)
    (hsmooth : ∀ z ∈ s, w z ≤ 2*(1/2:ℚ)^z.1*(1/5:ℚ)^z.2) :
    (∑ z ∈ s, w z) ≤ (((m+1:ℕ):ℚ)^2+2)/(2:ℚ)^m := by
  classical
  let low := s.filter (fun z => z.1 ≤ m+1)
  let high := s.filter (fun z => m+1 < z.1)
  let rect := low.filter (fun z => z.2 ≤ m)
  let vert := low.filter (fun z => m < z.2)
  have hsplit1 : (∑ z ∈ low, w z)+(∑ z ∈ high, w z) = ∑ z ∈ s, w z := by
    simpa only [low, high, Nat.not_le] using
      (Finset.sum_filter_add_sum_filter_not s (fun z => z.1 ≤ m+1) w)
  have hsplit2 : (∑ z ∈ rect, w z)+(∑ z ∈ vert, w z) = ∑ z ∈ low, w z := by
    simpa only [rect, vert, Nat.not_le] using
      (Finset.sum_filter_add_sum_filter_not low (fun z => z.2 ≤ m) w)
  have hrsub : rect ⊆ Finset.Ico 1 (m+2) ×ˢ Finset.range (m+1) := by
    intro z hz
    obtain ⟨hzlow, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzs, hzh⟩ := Finset.mem_filter.mp hzlow
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨hh z hzs, by omega⟩, Finset.mem_range.mpr (by omega)⟩
  have hrcard : rect.card ≤ (m+1)^2 := by
    have hc := Finset.card_le_card hrsub
    simp only [Finset.card_product, Nat.card_Ico, Finset.card_range] at hc
    have hn : m+2-1 = m+1 := by omega
    simpa [hn, pow_two] using hc
  have hrsum : (∑ z ∈ rect, w z) ≤ ((m+1:ℕ):ℚ)^2/(2:ℚ)^m := by
    calc
      _ ≤ ∑ _z ∈ rect, 1/(2:ℚ)^m := by
        apply Finset.sum_le_sum
        intro z hz
        exact hcap z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      _ = (rect.card:ℚ)/(2:ℚ)^m := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℚ)^m)).mpr
        exact_mod_cast hrcard
  have hhsum : (∑ z ∈ high, w z) ≤ (5/4:ℚ)/(2:ℚ)^m := by
    have hg := finite_double_geometric_tail high (r := (1/2:ℚ)) (u := (1/5:ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m+2) 0
      (fun z hz => by have := (Finset.mem_filter.mp hz).2; omega)
      (fun _ _ => Nat.zero_le _)
    have hw : (∑ z ∈ high, w z) ≤ 2*∑ z ∈ high, (1/2:ℚ)^z.1*(1/5:ℚ)^z.2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      simpa only [mul_assoc] using hsmooth z (Finset.mem_filter.mp hz).1
    have heq : 2*(((1/2:ℚ)^(m+2)/(1-1/2))*((1/5:ℚ)^0/(1-1/5))) =
        (5/4:ℚ)/(2:ℚ)^m := by
      simp only [pow_add, pow_zero, one_div_pow]
      norm_num
      ring
    rw [← heq]
    linarith
  have hvsum : (∑ z ∈ vert, w z) ≤ (1/2:ℚ)/(2:ℚ)^m := by
    have hg := finite_double_geometric_tail vert (r := (1/2:ℚ)) (u := (1/5:ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (m+1)
      (fun z hz => hh z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1)
      (fun z hz => by have := (Finset.mem_filter.mp hz).2; omega)
    have hw : (∑ z ∈ vert, w z) ≤ 2*∑ z ∈ vert, (1/2:ℚ)^z.1*(1/5:ℚ)^z.2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      simpa only [mul_assoc] using hsmooth z
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    have heq : 2*(((1/2:ℚ)^1/(1-1/2))*((1/5:ℚ)^(m+1)/(1-1/5))) =
        (1/2:ℚ)*(1/5:ℚ)^m := by
      rw [pow_succ]
      norm_num
      ring
    have hpow : (1/5:ℚ)^m ≤ (1/2:ℚ)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have heq2 : (1/2:ℚ)*(1/2:ℚ)^m = (1/2:ℚ)/(2:ℚ)^m := by
      simp only [one_div_pow]
      ring
    have hm := mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℚ) ≤ 2)
    rw [heq] at hm
    have h := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℚ) ≤ 1/2)
    rw [heq2] at h
    linarith
  have hpos : 0 < (2:ℚ)^m := by positivity
  have hbound : ((m+1:ℕ):ℚ)^2/(2:ℚ)^m+(5/4:ℚ)/(2:ℚ)^m+(1/2:ℚ)/(2:ℚ)^m ≤
      (((m+1:ℕ):ℚ)^2+2)/(2:ℚ)^m := by
    rw [← add_div, ← add_div]
    apply (div_le_div_iff_of_pos_right hpos).mpr
    linarith
  linarith

#print axioms finite_geometric_tail
#print axioms finite_double_geometric_tail
#print axioms capped_smooth_grid

end Erdos1052Phase8.SmoothGridTail
