import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform fourth-power terminal-mass bound

The parameter envelope and pointwise inequality used here come from the
previously verified terminal-exponent calculation in this research project.
This file isolates a uniform consequence, without finite prime enumeration.
-/

namespace Erdos1052TerminalMass

theorem smooth_parameter_envelope (K : ℕ) :
    (∏ k ∈ Finset.Icc 1 K, (2 * 5^(2*k))) = 2^K * 5^(K*(K+1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    calc
      (2^K * 5^(K*(K+1))) * (2 * 5^(2*(K+1))) =
          (2^K*2) * (5^(K*(K+1))*5^(2*(K+1))) := by ring
      _ = 2^(K+1) * 5^((K+1)*(K+1+1)) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        congr 1
        ring

theorem terminal_envelope_fourth {T K e : ℕ} (he : 0 < e)
    (upper : T ≤ 2 ^ K * 5 ^ (K * (K + 1)))
    (budget : 8 * K ^ 2 + 2 * K ≤ e) : T ^ 4 < 5 ^ e := by
  by_cases hK : K = 0
  · subst K
    norm_num at upper
    have hp : 1 < (5 : ℕ)^e := one_lt_pow₀ (by decide) he.ne'
    have ht : T^4 ≤ 1 := by simpa using Nat.pow_le_pow_left upper 4
    exact ht.trans_lt hp
  have kp : 0 < K := Nat.pos_of_ne_zero hK
  have ksq : K ≤ K^2 := by
    have := Nat.mul_le_mul_left K (show 1 ≤ K by omega)
    nlinarith
  have exponent : 4*K^2+6*K ≤ e := by nlinarith
  calc
    T^4 ≤ (2^K * 5^(K*(K+1)))^4 := Nat.pow_le_pow_left upper 4
    _ = 16^K * 5^(4*K^2+4*K) := by
      have two : (2^K)^4 = (16 : ℕ)^K := by rw [pow_right_comm]; rfl
      rw [mul_pow, two]
      congr 1
      rw [← pow_mul]
      congr 1
      ring
    _ < 25^K * 5^(4*K^2+4*K) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide) hK)
        (by positivity)
    _ = 5^(4*K^2+6*K) := by
      rw [show (25 : ℕ) = 5^2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ 5^e := Nat.pow_le_pow_right (by decide) exponent

/-- Distinct terminal parameters turn the pointwise quadratic constraint into
a bound on the entire product. -/
theorem finite_terminal_product_fourth (S : Finset ℕ) {e : ℕ} (he : 0 < e)
    (positive : ∀ k ∈ S, 1 ≤ k)
    (budget : ∀ k ∈ S, 8*k^2+2*k ≤ e) :
    (∏ k ∈ S, (2*5^(2*k)-1))^4 < 5^e := by
  classical
  by_cases hs : S.Nonempty
  · let K := S.max' hs
    have kmem : K ∈ S := Finset.max'_mem S hs
    have subset : S ⊆ Finset.Icc 1 K := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨positive k hk, Finset.le_max' S k hk⟩
    apply terminal_envelope_fourth he (budget := budget K kmem)
    calc
      (∏ k ∈ S, (2*5^(2*k)-1)) ≤ ∏ k ∈ S, (2*5^(2*k)) :=
        Finset.prod_le_prod' (fun k hk => Nat.sub_le _ _)
      _ ≤ ∏ k ∈ Finset.Icc 1 K, (2*5^(2*k)) :=
        Finset.prod_le_prod_of_subset_of_one_le subset (by intros; omega)
          (by
            intro k hk hn
            have hp : 0 < (5 : ℕ)^(2*k) := by positivity
            omega)
      _ = 2^K*5^(K*(K+1)) := smooth_parameter_envelope K
  · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa [hz] using one_lt_pow₀ (by decide : 1 < (5 : ℕ)) he.ne'

/-- A squarefree root partition with a fourth-power terminal bound transfers
at least three quarters of the five-exponent to the nonterminal product. -/
theorem nonterminal_mass_fourth {T B e : ℕ}
    (partition : 2 * T * B = 5^e+1) (terminal : T^4 ≤ 5^e) :
    5^(3*e) < (2*B)^4 := by
  have total : 5^e * 5^(3*e) < 5^e * (2*B)^4 := by
    calc
      _ = (5^e)^4 := by rw [← pow_add, ← pow_mul]; congr 1; ring
      _ < (5^e+1)^4 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
      _ = T^4*(2*B)^4 := by rw [← partition, ← mul_pow]; congr 1; ring
      _ ≤ 5^e*(2*B)^4 := Nat.mul_le_mul_right _ terminal
  exact Nat.lt_of_mul_lt_mul_left total

theorem even_nonterminal_mass_eleven {T B h : ℕ} (hh : 0 < h)
    (partition : 2*T*B = 25^h+1) (terminal : T^4 ≤ 5^(2*h)) :
    11^h < 2*B := by
  have powers : (5 : ℕ)^(2*h) = 25^h := by rw [pow_mul]; rfl
  have mass := nonterminal_mass_fourth
    (e := 2*h) (T := T) (B := B) (by simpa only [powers] using partition) terminal
  apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    (11^h)^4 = 14641^h := by rw [pow_right_comm]; rfl
    _ < 15625^h := Nat.pow_lt_pow_left (by decide) hh.ne'
    _ = 5^(3*(2*h)) := by
      rw [show (15625 : ℕ) = 5^6 by norm_num, ← pow_mul]
      congr 1
      ring
    _ < (2*B)^4 := mass

#print axioms terminal_envelope_fourth
#print axioms finite_terminal_product_fourth
#print axioms nonterminal_mass_fourth
#print axioms even_nonterminal_mass_eleven

end Erdos1052TerminalMass
