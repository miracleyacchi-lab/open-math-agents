/- SPDX-License-Identifier: Apache-2.0 -/
import BinarySource
import FourStepFork
import MinusFork

open scoped BigOperators

namespace Erdos1052Phase3

/-- Arithmetic interface derived from an actual unary ordinary forest. -/
structure UnaryPrimeClosure (S : ℕ → Prop) : Prop where
  prime : ∀ p, S p → p.Prime
  step : ∀ p, S p → ∀ q, 1 < q → Odd q → ¬ 5 ∣ q → q ∣ p+1 → S q

namespace BinarySource

theorem unaryClosure {a : ℕ} (F : BinarySource a)
    (hc : ∀ p ∈ F.nodes, (F.children p).card ≤ 1) :
    UnaryPrimeClosure (· ∈ F.nodes) :=
  ⟨F.prime, fun p hp _q hq ho h5 hd => F.unary_divisor_mem hp (hc p hp) hq ho h5 hd⟩

end BinarySource

def halfPlus (m : ℕ) : ℕ := 2*(2^m)*(2^m+1)+1
def halfMinus (m : ℕ) : ℕ := 2*(2^m)*(2^m-1)+1
def unchargedHalf (m : ℕ) : ℕ :=
  if m % 4 = 1 ∨ m % 4 = 2 then halfPlus m else halfMinus m

theorem two_pow_mod_five (m : ℕ) : 2^m % 5 = 2^(m%4) % 5 := by
  calc
    2^m % 5 = (2^(m%4)*(2^4)^(m/4)) % 5 := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = _ := by
      rw [Nat.mul_mod, Nat.pow_mod (2^4)]
      norm_num

theorem two_pow_mod_three (m : ℕ) : 2^m % 3 = 2^(m%2) % 3 := by
  calc
    2^m % 3 = (2^(m%2)*(2^2)^(m/2)) % 3 := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ = _ := by
      rw [Nat.mul_mod, Nat.pow_mod (2^2)]
      norm_num

theorem two_pow_even {m : ℕ} (hm : 0 < m) : Even (2^m) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hk, pow_succ]
  exact even_two.mul_left _

theorem phi_plus_odd {x : ℕ} (hx : Even x) : Odd (x^2+x+1) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨2*k^2+k, ?_⟩
  rw [hk]
  ring

theorem phi_minus_eq (x : ℕ) : x^2-x+1 = x*(x-1)+1 := by
  rw [Nat.mul_sub_left_distrib, sq, mul_one]

theorem phi_minus_odd {x : ℕ} (hx : Even x) : Odd (x^2-x+1) := by
  obtain ⟨k, hk⟩ := hx
  rw [phi_minus_eq, hk]
  refine ⟨k*(k+k-1), ?_⟩
  ring

theorem halfPlus_succ (m : ℕ) :
    halfPlus m+1 = 2*((2^m)^2+2^m+1) := by
  dsimp [halfPlus]
  ring

theorem halfMinus_succ (m : ℕ) :
    halfMinus m+1 = 2*Erdos1052MinusFork.q (2^m) 0 := by
  simp only [Erdos1052MinusFork.q, pow_zero, Nat.div_one]
  rw [phi_minus_eq]
  dsimp [halfMinus]
  ring

theorem UnaryPrimeClosure.step_of_eq {S : ℕ → Prop} (H : UnaryPrimeClosure S)
    {p q M : ℕ} (hp : S p) (hq : 1 < q) (ho : Odd q) (h5 : ¬ 5 ∣ q)
    (he : p+1 = M*q) : S q :=
  H.step p hp q hq ho h5 (he ▸ dvd_mul_left q M)

theorem plus_mod_two_impossible {S : ℕ → Prop} (H : UnaryPrimeClosure S)
    {m : ℕ} (hm : 3 ≤ m) (hmod : m%4=2) : ¬ S (halfPlus m) := by
  intro hroot
  have hmeven : m = (m/2)*2 := by omega
  have hk : 0 < m/2 := by omega
  have hy : 2 ≤ 2^(m/2) := by
    have := Nat.one_lt_pow hk.ne' (by decide : 1 < (2:ℕ))
    omega
  let u := 2^(m/2)-2
  have hu : 2^(m/2)=u+2 := by dsimp [u]; omega
  have hx : 2^m=(u+2)^2 := by rw [hmeven, pow_mul, hu]
  have hfactor : (2^m)^2+2^m+1 =
      (u^2+5*u+7)*(u^2+3*u+3) := by rw [hx]; ring
  have hnp : ¬ ((2^m)^2+2^m+1).Prime := by
    rw [hfactor]
    exact Nat.not_prime_mul (by omega) (by omega)
  have h5mod : 2^m % 5 = 4 := by rw [two_pow_mod_five, hmod]; norm_num
  have h5 : ¬ 5 ∣ (2^m)^2+2^m+1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    norm_num [Nat.add_mod, Nat.pow_mod, h5mod]
  have hmem := H.step_of_eq hroot
    (show 1 < (2^m)^2+2^m+1 by have := Nat.two_pow_pos m; nlinarith)
    (phi_plus_odd (two_pow_even (by omega))) h5 (halfPlus_succ m)
  exact hnp (H.prime _ hmem)

theorem minus_mod_three_impossible {S : ℕ → Prop} (H : UnaryPrimeClosure S)
    {m : ℕ} (hm : 3 ≤ m) (hmod : m%4=3) : ¬ S (halfMinus m) := by
  intro hroot
  let x := 2^m
  have hx3 : x % 3 = 2 := by
    dsimp [x]
    rw [two_pow_mod_three, show m%2=1 by omega]
    norm_num
  have hx5 : x % 5 = 3 := by
    dsimp [x]
    rw [two_pow_mod_five, hmod]
    norm_num
  have hx8 : 8 ≤ x := by
    dsimp [x]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm)
  have hs3 : (x-1)%3=1 := by omega
  have hs5 : (x-1)%5=2 := by omega
  have hd3 : 3 ∣ x^2-x+1 := by
    rw [phi_minus_eq, Nat.dvd_iff_mod_eq_zero]
    norm_num [Nat.add_mod, Nat.mul_mod, hx3, hs3]
  have hgt : 3 < x^2-x+1 := by
    rw [phi_minus_eq]
    have hxpred : 7 ≤ x-1 := by omega
    nlinarith
  have hnp := Nat.not_prime_of_dvd_of_lt hd3 (by decide : 2 ≤ 3) hgt
  have h5 : ¬ 5 ∣ x^2-x+1 := by
    rw [phi_minus_eq, Nat.dvd_iff_mod_eq_zero]
    norm_num [Nat.add_mod, Nat.mul_mod, hx5, hs5]
  have he : halfMinus m+1 = 2*(x^2-x+1) := by
    simpa only [Erdos1052MinusFork.q, pow_zero, Nat.div_one] using halfMinus_succ m
  have hmem := H.step_of_eq hroot (by omega : 1 < x^2-x+1)
    (phi_minus_odd (two_pow_even (by omega))) h5 he
  exact hnp (H.prime _ hmem)

theorem plus_mod_one_impossible {S : ℕ → Prop} (H : UnaryPrimeClosure S)
    {m : ℕ} (hm : 3 ≤ m) (hmod : m%4=1) : ¬ S (halfPlus m) := by
  intro hroot
  obtain ⟨z, hx, he, hs, ho, h5, hnp⟩ :=
    Erdos1052FourStepFork.power_four_step_obstruction (show 5 ≤ m by omega) hmod
  have hp0 : S (Erdos1052FourStepFork.p0 z) := by
    have he' : halfPlus m=Erdos1052FourStepFork.p0 z := by
      rw [← he]
      dsimp [halfPlus]
      ring
    exact he' ▸ hroot
  have h1 : S (Erdos1052FourStepFork.p1 z) := H.step_of_eq hp0
    (by dsimp [Erdos1052FourStepFork.p1]; omega) ho.1 h5.1 hs.1
  have h2 : S (Erdos1052FourStepFork.p2 z) := H.step_of_eq h1
    (by dsimp [Erdos1052FourStepFork.p2]; omega) ho.2.1 h5.2.1 hs.2.1
  have h3 : S (Erdos1052FourStepFork.p3 z) := H.step_of_eq h2
    (by dsimp [Erdos1052FourStepFork.p3]; omega) ho.2.2.1 h5.2.2.1 hs.2.2.1
  have h4 : S (Erdos1052FourStepFork.p4 z) := H.step_of_eq h3
    (by dsimp [Erdos1052FourStepFork.p4]; omega) ho.2.2.2 h5.2.2.2 hs.2.2.2
  exact hnp (H.prime _ h4)

theorem minus_mod_zero_impossible {S : ℕ → Prop} (H : UnaryPrimeClosure S)
    {m : ℕ} (hm : 3 ≤ m) (hmod : m%4=0) : ¬ S (halfMinus m) := by
  intro hroot
  obtain ⟨j, hj5, hjm, hnp, hprops, hsucc⟩ :=
    Erdos1052MinusFork.minus_family_obstruction (show 4 ≤ m by omega) hmod
  have hmem : ∀ i, i ≤ j → S (Erdos1052MinusFork.q (2^m) i) := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact H.step_of_eq hroot
        (Erdos1052MinusFork.q_pow_gt_one (by omega) (by omega))
        (hprops 0 hi).1 (hprops 0 hi).2 (halfMinus_succ m)
    | succ i ih =>
      intro hi
      exact H.step_of_eq (ih (by omega))
        (Erdos1052MinusFork.q_pow_gt_one (by omega) (by omega))
        (hprops (i+1) hi).1 (hprops (i+1) hi).2 (hsucc i (by omega))
  exact hnp (H.prime _ (hmem j le_rfl))

theorem no_unary_uncharged_half {S : ℕ → Prop} (H : UnaryPrimeClosure S)
    {m : ℕ} (hm : 3 ≤ m) : ¬ S (unchargedHalf m) := by
  have hc : m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 := by omega
  rcases hc with h | h | h | h
  · simpa [unchargedHalf, h] using minus_mod_zero_impossible H hm h
  · simpa [unchargedHalf, h] using plus_mod_one_impossible H hm h
  · simpa [unchargedHalf, h] using plus_mod_two_impossible H hm h
  · simpa [unchargedHalf, h] using minus_mod_three_impossible H hm h

#print axioms no_unary_uncharged_half

end Erdos1052Phase3

