/-
SPDX-License-Identifier: Apache-2.0
Research development, 2026-11-30. Adaptations and credits are documented below.
-/
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonterminal prime factors of an even five seed

This is a standalone Mathlib development of the numerical core of
lefttosolve2/open-math-agents PR #107047, hypothesis H1.

The proof combines that PR's proposed product argument with the terminal-root
argument in @UlteriorAI's PR #108564. The smooth-shape extraction below is
copied, with its variables specialized, from @adammcarter's ancestor reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1`.

The numerical lemmas assume squarefreeness of the odd half of the five seed;
the final theorem derives it from the exact unitary balance. This file does
not prove the original Erdős 1052 conjecture or the user's entire H2.
-/

namespace Erdos1052Research

open scoped Classical

def HasOrdinarySuccessor (p : ℕ) : Prop :=
  ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1

noncomputable def nonterminalFiveRoots (h : ℕ) : Finset ℕ :=
  ((25 ^ h + 1) / 2).primeFactors.filter HasOrdinarySuccessor

/-- Smooth-shape extraction, from @adammcarter's merged ancestor reduction. -/
private theorem two_five_shape {M : ℕ} (hM : M ≠ 0)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = 5) :
    ∃ k j, M = 2 ^ k * 5 ^ j := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hu0 : M / 2 ^ M.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hM).ne'
  have hodd : ¬ 2 ∣ M / 2 ^ M.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hM
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := 5) hu0 (fun {d} hd hdd =>
    h d hd (fun h2 => hodd (h2 ▸ hdd)) (hdd.trans (Nat.ordCompl_dvd M 2)))
  exact ⟨M.factorization 2, _, by rw [← hu]; exact hmul.symm⟩

private theorem minus_one_of_dvd {b e p : ℕ} (h : p ∣ b ^ e + 1) :
    (b : ZMod p) ^ e = -1 := by
  have z := (ZMod.natCast_eq_zero_iff _ p).2 h
  push_cast at z
  linear_combination z

/-- For the even five seed, -1 is directly a square; reciprocity is unnecessary. -/
theorem even_five_root_mod_four {p h : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (root : p ∣ 25 ^ h + 1) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have neg : IsSquare (-1 : ZMod p) := by
    rw [← minus_one_of_dvd root]
    exact (show IsSquare (25 : ZMod p) from ⟨5, by norm_num⟩).pow h
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp neg
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

private theorem dyadic_exponent_one {p v w : ℕ} (h4 : p % 4 = 1)
    (shape : p + 1 = 2 ^ v * 5 ^ w) : v = 1 := by
  rcases v with _ | v
  · have h := Nat.odd_iff.mp ((by decide : Odd (5 : ℕ)).pow (n := w))
    simp only [pow_zero, one_mul] at shape
    omega
  · by_contra h
    have hd : 4 ∣ p + 1 := shape ▸ dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (by omega : 2 ≤ v + 1)) _
    omega

/-- A terminal prime factor of 25^h+1 divides the much smaller integer 4^h-1.
The parity argument is adapted from @UlteriorAI, PR #108564. -/
theorem terminal_even_five_root_dvd {p h : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (root : p ∣ 25 ^ h + 1) (terminal : ¬ HasOrdinarySuccessor p) :
    p ∣ 4 ^ h - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, w, shape⟩ := two_five_shape (by omega : p + 1 ≠ 0)
    (fun r hr r2 rd => by
      by_contra r5
      exact terminal ⟨r, hr, r2, r5, rd⟩)
  have h4 := even_five_root_mod_four hp hp2 root
  have hv := dyadic_exponent_one h4 shape
  rw [hv, pow_one] at shape
  have hp3 : p ≠ 3 := by omega
  have evenw : Even w := by
    by_contra h
    have oddw := Nat.not_even_iff_odd.mp h
    have hm : 5 ^ w ≡ 2 [MOD 3] := by
      have hn := (show (5 : ℕ) ≡ 2 [MOD 3] by decide).pow w
      have hz : (2 : ZMod 3)^w = -1 := by
        rw [show (2 : ZMod 3) = -1 by decide, oddw.neg_one_pow]
      have hm : 2^w ≡ 2 [MOD 3] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp
          (by simpa using hz.trans (by decide : (-1 : ZMod 3) = 2))
      exact hn.trans hm
    change 5 ^ w % 3 = 2 at hm
    have h3p : 3 ∣ p := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
  have one : (2 : ZMod p) * 5 ^ w = 1 := by
    have z := congrArg (fun x : ℕ => (x : ZMod p)) shape
    push_cast at z
    simpa using z.symm
  have hroot : (5 : ZMod p)^(2*h) = -1 := by
    rw [pow_mul, show (5 : ZMod p)^2 = 25 by norm_num]
    exact minus_one_of_dvd root
  have ztwo := congrArg (fun x : ZMod p => x^(2*h)) one
  simp only [mul_pow, one_pow] at ztwo
  rw [pow_right_comm, hroot, evenw.neg_one_pow, mul_one] at ztwo
  have zfour : (4 : ZMod p)^h = 1 := by
    simpa only [pow_mul, show (2 : ZMod p)^2 = 4 by norm_num] using ztwo
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (4 : ℕ)^h))]
  push_cast
  exact sub_eq_zero.mpr zfour

private theorem squarefree_dvd_of_prime_dvd {m b : ℕ} (hm : Squarefree m) (hb : b ≠ 0)
    (h : ∀ p, p ∈ m.primeFactors → p ∣ b) : m ∣ b := by
  have subset : m.primeFactors ⊆ b.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp, hb⟩
  have d := (Finset.prod_dvd_prod_of_subset _ _ id subset).trans (Nat.prod_primeFactors_dvd b)
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hm] using d

/-- The squarefree odd half is covered by terminal and nonterminal root products. -/
theorem even_five_seed_half_dvd {h : ℕ} (hh : 0 < h)
    (sq : Squarefree ((25 ^ h + 1) / 2)) :
    (25 ^ h + 1) / 2 ∣ (4 ^ h - 1) * ∏ p ∈ nonterminalFiveRoots h, p := by
  let M := (25 ^ h + 1) / 2
  let B := ∏ p ∈ nonterminalFiveRoots h, p
  have bp : 0 < B := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have powbig : 1 < (4 : ℕ)^h := one_lt_pow₀ (by decide) hh.ne'
  have mod4 : 25 ^ h % 4 = 1 := by
    simpa [Nat.ModEq] using (show (25 : ℕ) ≡ 1 [MOD 4] by decide).pow h
  have half : 2 * M = 25 ^ h + 1 := by dsimp [M]; omega
  apply squarefree_dvd_of_prime_dvd sq (Nat.mul_ne_zero (by omega) bp.ne')
  intro p hp
  obtain ⟨pr, d, _⟩ := Nat.mem_primeFactors.mp hp
  have root : p ∣ 25 ^ h + 1 := half ▸ d.mul_left 2
  have p2 : p ≠ 2 := by rintro rfl; omega
  by_cases child : HasOrdinarySuccessor p
  · apply dvd_mul_of_dvd_right _ _
    exact Finset.dvd_prod_of_mem (fun p : ℕ => p)
      (Finset.mem_filter.mpr ⟨hp, child⟩)
  · exact (terminal_even_five_root_dvd pr p2 root child).mul_right _

/-- Numerical core of PR #107047 H1, stronger because only squarefreeness
of the odd half of the seed is assumed. -/
theorem even_seed_growth {h : ℕ} (hh : 2 ≤ h)
    (sq : Squarefree ((25 ^ h + 1) / 2)) :
    6 ^ h < 2 * ∏ p ∈ nonterminalFiveRoots h, p := by
  let M := (25 ^ h + 1) / 2
  let B := ∏ p ∈ nonterminalFiveRoots h, p
  have bp : 0 < B := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have powbig : 1 < (4 : ℕ)^h := one_lt_pow₀ (by decide) (by omega)
  have mod4 : 25 ^ h % 4 = 1 := by
    simpa [Nat.ModEq] using (show (25 : ℕ) ≡ 1 [MOD 4] by decide).pow h
  have half : 2 * M = 25 ^ h + 1 := by dsimp [M]; omega
  have upper : M ≤ (4 ^ h - 1) * B :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) bp) (even_five_seed_half_dvd (by omega) sq)
  have lo : (4 : ℕ)^h * 6^h < 25^h := by
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have total : (4 : ℕ)^h * 6^h < (4 : ℕ)^h * (2*B) := by
    calc
      _ < 25^h := lo
      _ ≤ 2*M := by omega
      _ ≤ 2*((4^h-1)*B) := Nat.mul_le_mul_left _ upper
      _ ≤ 2*(4^h*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right B (Nat.sub_le _ _))
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left total

/-- Elementary prime-product helper, adapted from @jacklarmer's merged R3
`FiveSupport` namespace. -/
private theorem not_dvd_prime_product {q : ℕ} {P : Finset ℕ}
    (hq : q.Prime) (hp : ∀ p ∈ P, p.Prime) (h : q ∉ P) :
    ¬ q ∣ ∏ p ∈ P, p := by
  intro hd
  obtain ⟨p, hmem, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact h ((Nat.prime_dvd_prime_iff_eq hq (hp p hmem)).mp hqp ▸ hmem)

/-- An ordinary prime occurs at most once in any factor of the left side.
Adapted from @jacklarmer's merged R3 `FiveSupport.simple_prime`. -/
private theorem simple_prime_of_balance {a e F G q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (E : F * G = 2^(a+1)*5^e*∏ p ∈ P, p) (hd : q ∣ F) :
    q ∈ P ∧ ¬ q^2 ∣ F := by
  have hblock : ¬ q ∣ 2^(a+1)*5^e := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
        (hq.dvd_of_dvd_pow h))
  have hmem : q ∈ P := by
    by_contra hn
    have hr : q ∣ F * G := hd.mul_right _
    rw [E] at hr
    exact (hq.dvd_mul.mp hr).elim hblock (not_dvd_prime_product hq hP hn)
  refine ⟨hmem, ?_⟩
  intro hsq
  have hr := hsq.mul_right G
  rw [E, pow_two, ← Finset.mul_prod_erase P (fun t => t) hmem, mul_left_comm] at hr
  have hd' := Nat.dvd_of_mul_dvd_mul_left hq.pos hr
  exact (hq.dvd_mul.mp hd').elim hblock (not_dvd_prime_product hq
    (fun p ht => hP p (Finset.mem_of_mem_erase ht)) (Finset.notMem_erase _ _))

/-- The exact balance itself supplies the required squarefreeness. -/
theorem squarefree_even_five_half_of_balance {a h : ℕ} {P : Finset ℕ}
    (hh : 0 < h) (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(25^h+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^(2*h)*∏ p ∈ P, p) :
    Squarefree ((25^h+1)/2) := by
  have mod4 : 25^h % 4 = 1 := by
    simpa [Nat.ModEq] using (show (25 : ℕ) ≡ 1 [MOD 4] by decide).pow h
  have half : (25^h+1)/2 ∣ 25^h+1 := ⟨2, by omega⟩
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp twice
  change p*p ∣ (25^h+1)/2 at twice
  have both := twice.trans half
  have once : p ∣ 25^h+1 := (dvd_mul_right p p).trans both
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp5 : p ≠ 5 := by
    rintro rfl
    have hd : 5 ∣ 25^h := (show 5 ∣ 25 by decide).trans (dvd_pow_self 25 hh.ne')
    omega
  have simpF := simple_prime_of_balance hP hp hp2 hp5
    (G := (2^a+1)*(∏ p ∈ P, (p+1)))
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using E) once
  exact simpF.2 (by simpa only [pow_two] using both)

/-- A complete balance-level bridge to PR #107047 H1, with no ancestor imports. -/
theorem even_seed_growth_from_balance {a h : ℕ} {P : Finset ℕ}
    (hh : 2 ≤ h) (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(25^h+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^(2*h)*∏ p ∈ P, p) :
    6^h < 2 * ∏ p ∈ nonterminalFiveRoots h, p :=
  even_seed_growth hh (squarefree_even_five_half_of_balance (by omega) hP E)

end Erdos1052Research

#print axioms Erdos1052Research.even_seed_growth_from_balance
