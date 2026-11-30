/- SPDX-License-Identifier: Apache-2.0 -/
import UpstreamDefinitions
import ExactFiveForest
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Normalize the literal upstream unitary-perfect predicate

The unitary-divisor product helpers are adapted from the proof in
lefttosolve2/open-math-agents PR #138568, saved in
research_resolution/source_copies/pr138568.lean. Only the proved helpers
through prod_eq_two_mul are copied; no open conjecture is imported.
The literal definitions and their original Apache copyright are preserved
separately in UpstreamDefinitions.lean.
-/

open Finset
open scoped BigOperators

namespace Erdos1052Phase3.UnitaryNormalization

lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
  ring

lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

lemma sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

lemma prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


/-- The repeated-five hypothesis supplies a genuine square divisor. -/
theorem five_sq_dvd {n : ℕ}
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) : 5^2 ∣ n :=
  ((hr 5).mpr rfl).2.2

/-- Evenness proved directly from the checked product formula; no upstream
evenness theorem is used. -/
theorem two_dvd_of_repeated_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) : 2 ∣ n := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have h25 := five_sq_dvd hr
  have h5d : 5 ∣ n := (show 5 ∣ 5^2 by norm_num).trans h25
  have h5m : 5 ∈ n.primeFactors :=
    (show Nat.Prime 5 by decide).mem_primeFactors h5d hn0
  by_contra h2
  by_cases hsingle : n.primeFactors = {5}
  · have hprod := prod_eq_two_mul hn
    have hfactor := prod_primeFactors_pow_self hn0
    rw [hsingle, Finset.prod_singleton] at hprod hfactor
    have hge : 5^2 ≤ n := Nat.le_of_dvd hn.2 h25
    omega
  · have hother : ∃ q ∈ n.primeFactors, q ≠ 5 := by
      by_contra! h
      exact hsingle (Finset.eq_singleton_iff_unique_mem.mpr ⟨h5m, h⟩)
    obtain ⟨q,hqm,hq5⟩ := hother
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hq2 : q ≠ 2 := by
      intro heq
      exact h2 (heq ▸ Nat.dvd_of_mem_primeFactors hqm)
    have hqo : Odd (q ^ n.factorization q) := (hqp.odd_of_ne_two hq2).pow
    have h5o : Odd (5 ^ n.factorization 5) := (by decide : Odd (5:ℕ)).pow
    have hqeven : 2 ∣ 1+q^n.factorization q := by
      simpa only [Nat.add_comm] using even_iff_two_dvd.mp hqo.add_one
    have h5even : 2 ∣ 1+5^n.factorization 5 := by
      simpa only [Nat.add_comm] using even_iff_two_dvd.mp h5o.add_one
    have hqrest : q ∈ n.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨hq5,hqm⟩
    have hrest : 2 ∣ ∏ p ∈ n.primeFactors.erase 5, (1+p^n.factorization p) :=
      hqeven.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) hqrest)
    have h4 : 4 ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
      rw [← Finset.mul_prod_erase _ (fun p : ℕ => 1+p^n.factorization p) h5m]
      simpa using mul_dvd_mul h5even hrest
    rw [prod_eq_two_mul hn] at h4
    exact h2 ((Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
      (by simpa using h4 : 2*2 ∣ 2*n))

theorem factorization_two_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    0 < n.factorization 2 :=
  (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp
    (two_dvd_of_repeated_five hn hr)

theorem factorization_five_ge_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    2 ≤ n.factorization 5 :=
  ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mp
    (five_sq_dvd hr)

/-- Exact normalization of a literal upstream unitary-perfect number. -/
theorem exactData {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    ExactData (n.factorization 2) (n.factorization 5) (ordinaryFactors n) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsq : ∀ q, Ordinary q → ¬ q^2 ∣ n := by
    intro q hq hd
    exact hq.2.2 ((hr q).mp ⟨hq.1,hq.2.1,hd⟩)
  have h2m : 2 ∈ n.primeFactors :=
    Nat.prime_two.mem_primeFactors (two_dvd_of_repeated_five hn hr) hn0
  have h5d : 5 ∣ n := (show 5 ∣ 5^2 by norm_num).trans (five_sq_dvd hr)
  have h5m : 5 ∈ n.primeFactors :=
    (show Nat.Prime 5 by decide).mem_primeFactors h5d hn0
  have h5rest : 5 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide,h5m⟩
  let f : ℕ → ℕ := fun p => 1+p^n.factorization p
  have hsplit : (∏ p ∈ n.primeFactors, f p) =
      f 2 * (f 5 * ∏ p ∈ ordinaryFactors n, f p) := by
    rw [← Finset.mul_prod_erase _ f h2m,
      ← Finset.mul_prod_erase _ f h5rest]
    rfl
  have hrest : (∏ p ∈ ordinaryFactors n, f p) = ∏ p ∈ ordinaryFactors n, (p+1) := by
    apply Finset.prod_congr rfl
    intro p hp
    dsimp [f]
    rw [ordinary_factorization_eq_one hp (hsq p (mem_ordinaryFactors.mp hp).1)]
    simp [Nat.add_comm]
  have hprod := prod_eq_two_mul hn
  change (∏ p ∈ n.primeFactors, f p) = 2*n at hprod
  rw [hsplit,hrest] at hprod
  have hnprod := ordinary_factorization_split hn0 hsq
  refine ⟨fun p hp => (mem_ordinaryFactors.mp hp).1, ?_⟩
  unfold ExactBalance
  calc
    (2^n.factorization 2+1)*(5^n.factorization 5+1)*
        (∏ p ∈ ordinaryFactors n, (p+1)) = 2*n := by
      simpa [f, Nat.add_comm, mul_assoc] using hprod
    _ = 2*(2^n.factorization 2*5^n.factorization 5*
        ∏ p ∈ ordinaryFactors n, p) := congrArg (fun x : ℕ => 2*x) hnprod
    _ = 2^(n.factorization 2+1)*5^n.factorization 5*
        (∏ p ∈ ordinaryFactors n, p) := by rw [pow_succ]; ring

/-- The normalized binary exponent is literally the upstream dyadic valuation. -/
theorem normalized_dyadic_exponent (n : ℕ) :
    n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two

/-- Actual leaves, defined directly from n and the upstream dyadic exponent. -/
noncomputable def actualBinaryLeaves (n : ℕ) : Finset ℕ := by
  classical
  exact (ordinaryFactors n).filter (fun p =>
    SourceReach (padicValNat 2 n) p ∧ ordinaryFactors (p+1) = ∅)

theorem normalized_binaryLeaves_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    (exactData hn hr).binaryLeaves = actualBinaryLeaves n := by
  classical
  ext p
  rw [ExactData.mem_binaryLeaves, ExactData.mem_D2]
  simp [actualBinaryLeaves, normalized_dyadic_exponent, and_assoc]

/-- Literal n-level H2 consequence: the complete binary forest has at least
three leaves. All unused original H2 residue assumptions can be retained. -/
theorem upstream_H2_three_le_binary_leaves {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 41 ≤ n.factorization 5) (h8 : ¬ 8 ∣ n.factorization 5) :
    3 ≤ (actualBinaryLeaves n).card := by
  have h := (exactData hn hr).H2_three_le_binary_leaves
    (factorization_two_pos hn hr) he h8
  simpa only [ExactData.L2, normalized_binaryLeaves_eq hn hr] using h

/-- Actual five-source leaves, also defined directly from the original n. -/
noncomputable def actualFiveLeaves (n : ℕ) : Finset ℕ := by
  classical
  exact (ordinaryFactors n).filter (fun p =>
    FiveReach (n.factorization 5) p ∧ ordinaryFactors (p+1) = ∅)

theorem normalized_fiveLeaves_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    (exactData hn hr).fiveLeaves = actualFiveLeaves n := by
  classical
  ext p
  rw [ExactData.mem_fiveLeaves, ExactData.mem_D5]
  simp [actualFiveLeaves, and_assoc]

theorem upstream_H2_two_le_five_leaves {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 41 ≤ n.factorization 5) (h8 : ¬ 8 ∣ n.factorization 5) :
    2 ≤ (actualFiveLeaves n).card := by
  have h := (exactData hn hr).two_le_five_leaves (by omega) h8
  simpa only [ExactData.L5, normalized_fiveLeaves_eq hn hr] using h

/-- All actual ordinary leaves in the prime support of the original n. -/
noncomputable def actualLeaves (n : ℕ) : Finset ℕ := by
  classical
  exact (ordinaryFactors n).filter (fun p => ordinaryFactors (p+1) = ∅)

theorem normalized_allLeaves_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    (exactData hn hr).allLeaves = actualLeaves n := rfl

/-- The original-predicate structural consequence with five actual leaves.
This is not the existential absolute exponent bound of H2. -/
theorem upstream_H2_five_le_total_leaves {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 41 ≤ n.factorization 5) (h8 : ¬ 8 ∣ n.factorization 5) :
    5 ≤ (actualLeaves n).card := by
  have h := (exactData hn hr).H2_five_le_total_leaves
    (factorization_two_pos hn hr) he h8
  simpa only [ExactData.Ltotal, normalized_allLeaves_eq hn hr] using h

#print axioms two_dvd_of_repeated_five
#print axioms exactData
#print upstream_H2_three_le_binary_leaves
#print axioms upstream_H2_three_le_binary_leaves
#print axioms upstream_H2_two_le_five_leaves
#print upstream_H2_five_le_total_leaves
#print axioms upstream_H2_five_le_total_leaves

end Erdos1052Phase3.UnitaryNormalization
