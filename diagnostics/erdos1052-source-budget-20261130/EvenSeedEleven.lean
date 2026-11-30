import EvenSeedGrowth
import TerminalExponentBound
import TerminalMassGrowth

/-!
# Fully integrated nonterminal-root growth for even five seeds

This combines the previously checked exact-balance squarefreeness theorem,
the terminal exponent bound, and the finite parameter product estimate.
No bound on the prime sizes, leaf count, or chain lengths is assumed.
-/

namespace Erdos1052Eleven

open scoped Classical
open Erdos1052Research

/-- Smooth-shape extraction from @adammcarter's ancestor reduction. -/
private theorem two_five_shape {M : ℕ} (hM : M ≠ 0)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = 5) :
    ∃ k j, M = 2 ^ k * 5 ^ j := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hu0 : M / 2 ^ M.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hM).ne'
  have hodd : ¬ 2 ∣ M / 2 ^ M.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hM
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := 5) hu0 (fun {d} hd hdd =>
    h d hd (fun h2 => hodd (h2 ▸ hdd)) (hdd.trans (Nat.ordCompl_dvd M 2)))
  exact ⟨M.factorization 2, _, by rw [← hu]; exact hmul.symm⟩

/-- The smooth successor of a terminal even-five root has one factor of 2
and a positive even exponent at 5. -/
theorem terminal_parameter {p h : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (root : p ∣ 25^h+1) (terminal : ¬ HasOrdinarySuccessor p) :
    ∃ k : ℕ, 1 ≤ k ∧ p = 2*5^(2*k)-1 := by
  obtain ⟨v, w, shape⟩ := two_five_shape (by omega : p+1 ≠ 0)
    (fun r hr r2 rd => by
      by_contra r5
      exact terminal ⟨r, hr, r2, r5, rd⟩)
  have h4 := even_five_root_mod_four hp hp2 root
  have hv : v = 1 := by
    rcases v with _ | v
    · have ho := Nat.odd_iff.mp ((by decide : Odd (5 : ℕ)).pow (n := w))
      simp only [pow_zero, one_mul] at shape
      omega
    · by_contra hn
      have hd : 4 ∣ p+1 := shape ▸ dvd_mul_of_dvd_left
        (pow_dvd_pow 2 (by omega : 2 ≤ v+1)) _
      omega
  rw [hv, pow_one] at shape
  have hp3 : p ≠ 3 := by omega
  have evenw : Even w := by
    by_contra hn
    have oddw := Nat.not_even_iff_odd.mp hn
    have hm : 5^w ≡ 2 [MOD 3] := by
      have hn := (show (5 : ℕ) ≡ 2 [MOD 3] by decide).pow w
      have hz : (2 : ZMod 3)^w = -1 := by
        rw [show (2 : ZMod 3) = -1 by decide, oddw.neg_one_pow]
      have hm : 2^w ≡ 2 [MOD 3] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp
          (by simpa using hz.trans (by decide : (-1 : ZMod 3) = 2))
      exact hn.trans hm
    change 5^w % 3 = 2 at hm
    have h3p : 3 ∣ p := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
  obtain ⟨k, hk⟩ := evenw
  have hw : w = 2*k := by omega
  rw [hw] at shape
  refine ⟨k, ?_, by omega⟩
  by_contra hn
  have kz : k = 0 := by omega
  have pp := hp.two_le
  simp only [kz, mul_zero, pow_zero, mul_one] at shape
  omega

/-- The fourth-power mass estimate for the actual terminal prime set. -/
theorem terminal_five_mass_fourth {h : ℕ} (hh : 0 < h) :
    (∏ p ∈ ((25^h+1)/2).primeFactors.filter (fun p => ¬ HasOrdinarySuccessor p), p)^4
      < 5^(2*h) := by
  classical
  let P := ((25^h+1)/2).primeFactors.filter (fun p => ¬ HasOrdinarySuccessor p)
  have mod4 : 25^h % 4 = 1 := by
    simpa [Nat.ModEq] using (show (25 : ℕ) ≡ 1 [MOD 4] by decide).pow h
  have half : 2*((25^h+1)/2) = 25^h+1 := by omega
  have powers : (5 : ℕ)^(2*h) = 25^h := by rw [pow_mul]; rfl
  have all : ∀ p : P, ∃ k : ℕ,
      1 ≤ k ∧ (p : ℕ) = 2*5^(2*k)-1 ∧ 8*k^2+2*k ≤ 2*h := by
    intro p
    obtain ⟨mem, terminal⟩ := Finset.mem_filter.mp p.property
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp mem
    have root : (p : ℕ) ∣ 25^h+1 := half ▸ hd.mul_left 2
    have p2 : (p : ℕ) ≠ 2 := by intro eq; rw [eq] at hd; omega
    obtain ⟨k, kp, shape⟩ := terminal_parameter pr p2 root terminal
    refine ⟨k, kp, shape, ?_⟩
    apply Erdos1052TerminalExponent.terminal_exponent_lower_bound kp shape
    simpa only [powers] using root
  choose k hk using all
  let S := P.attach.image k
  have injective : Function.Injective k := by
    intro x y hxy
    apply Subtype.ext
    exact (hk x).2.1.trans ((congrArg (fun j : ℕ => 2*5^(2*j)-1) hxy).trans
      (hk y).2.1.symm)
  have product : (∏ p ∈ P, p) = ∏ j ∈ S, (2*5^(2*j)-1) := by
    calc
      (∏ p ∈ P, p) = ∏ p ∈ P.attach, (p : ℕ) := (Finset.prod_attach P (fun p => p)).symm
      _ = ∏ p ∈ P.attach, (2*5^(2*k p)-1) :=
        Finset.prod_congr rfl (fun p hp => (hk p).2.1)
      _ = ∏ j ∈ S, (2*5^(2*j)-1) := by
        dsimp [S]
        rw [Finset.prod_image (fun x hx y hy hxy => injective hxy)]
  change (∏ p ∈ P, p)^4 < 5^(2*h)
  rw [product]
  apply Erdos1052TerminalMass.finite_terminal_product_fourth S (by omega)
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (hk p).1
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (hk p).2.2

/-- The stronger growth inequality assumes just squarefreeness of the seed half. -/
theorem even_seed_growth_eleven {h : ℕ} (hh : 0 < h)
    (sq : Squarefree ((25^h+1)/2)) :
    11^h < 2*∏ p ∈ nonterminalFiveRoots h, p := by
  classical
  let S := ((25^h+1)/2).primeFactors
  let T := ∏ p ∈ S.filter (fun p => ¬ HasOrdinarySuccessor p), p
  let B := ∏ p ∈ nonterminalFiveRoots h, p
  have product : T*B = (25^h+1)/2 := by
    dsimp [T, B, S, nonterminalFiveRoots]
    rw [Finset.prod_filter_not_mul_prod_filter, Nat.prod_primeFactors_of_squarefree sq]
  have mod4 : 25^h % 4 = 1 := by
    simpa [Nat.ModEq] using (show (25 : ℕ) ≡ 1 [MOD 4] by decide).pow h
  have partition : 2*T*B = 25^h+1 := by
    rw [mul_assoc, product]
    omega
  exact Erdos1052TerminalMass.even_nonterminal_mass_eleven hh partition
    (terminal_five_mass_fourth hh).le

/-- Exact-balance corollary: the full integration requires no unchecked graph step. -/
theorem even_seed_growth_eleven_from_balance {a h : ℕ} {P : Finset ℕ}
    (hh : 0 < h) (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(25^h+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^(2*h)*∏ p ∈ P, p) :
    11^h < 2*∏ p ∈ nonterminalFiveRoots h, p :=
  even_seed_growth_eleven hh (squarefree_even_five_half_of_balance hh hP E)

#print axioms terminal_five_mass_fourth
#print axioms even_seed_growth_eleven_from_balance

end Erdos1052Eleven
