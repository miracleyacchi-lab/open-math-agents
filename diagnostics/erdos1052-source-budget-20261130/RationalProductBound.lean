/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An explicit finite-support bound for a fixed rational product.
This standalone result is intended for the source-budget analysis of Erdos 1052.
No unproved number-theoretic hypothesis is used.
-/

namespace Erdos1052RationalProduct

open scoped BigOperators

/-- A binomial-type estimate requiring no division or real numbers. -/
theorem product_gap_bound (S : Finset ℕ) {x : ℕ}
    (hx : 1 ≤ x) (hS : ∀ y ∈ S, x ≤ y) :
    x * (∏ y ∈ S, (y + 1)) ≤
      (x + (2 ^ S.card - 1)) * ∏ y ∈ S, y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert y S hy ih =>
      have hxy : x ≤ y := hS y (Finset.mem_insert_self _ _)
      have hs : ∀ z ∈ S, x ≤ z := fun z hz => hS z (Finset.mem_insert_of_mem hz)
      have hi := ih hs
      have hp : 1 ≤ 2 ^ S.card := Nat.one_le_pow _ _ (by decide)
      have hcoeff :
          (y + 1) * (x + (2 ^ S.card - 1)) ≤
            y * (x + (2 ^ (S.card + 1) - 1)) := by
        rw [pow_succ]
        have hc : (2 ^ S.card - 1) + 1 = 2 ^ S.card := Nat.sub_add_cancel hp
        have hc2 : 2 ^ S.card * 2 - 1 = 2 * (2 ^ S.card - 1) + 1 := by omega
        rw [hc2]
        have hmul := Nat.mul_le_mul_right ((2 ^ S.card - 1) + 1) hxy
        have hmul' := Nat.mul_le_mul_right (2 ^ S.card - 1) hx
        nlinarith
      simp only [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
      calc
        x * ((y + 1) * ∏ z ∈ S, (z + 1)) =
            (y + 1) * (x * ∏ z ∈ S, (z + 1)) := by ring
        _ ≤ (y + 1) * ((x + (2 ^ S.card - 1)) * ∏ z ∈ S, z) :=
          Nat.mul_le_mul_left _ hi
        _ = ((y + 1) * (x + (2 ^ S.card - 1))) * ∏ z ∈ S, z := by ring
        _ ≤ (y * (x + (2 ^ (S.card + 1) - 1))) * ∏ z ∈ S, z :=
          Nat.mul_le_mul_right _ hcoeff
        _ = (x + (2 ^ (S.card + 1) - 1)) * (y * ∏ z ∈ S, z) := by ring

/-- A minimum element is bounded in terms of the denominator and the cardinality. -/
theorem least_component_bound {S : Finset ℕ} {N D x : ℕ}
    (hx : 1 ≤ x) (hS : ∀ y ∈ S, x ≤ y) (hND : D < N)
    (balance : D * (∏ y ∈ S, (y + 1)) = N * ∏ y ∈ S, y) :
    x ≤ D * (2 ^ S.card - 1) := by
  have hP : 0 < ∏ y ∈ S, y :=
    Finset.prod_pos (fun y hy => lt_of_lt_of_le (by omega : 0 < x) (hS y hy))
  have h := Nat.mul_le_mul_left D (product_gap_bound S hx hS)
  have h' : x * N * (∏ y ∈ S, y) ≤
      D * (x + (2 ^ S.card - 1)) * (∏ y ∈ S, y) := by
    calc
      x * N * (∏ y ∈ S, y) = x * (N * ∏ y ∈ S, y) := by ring
      _ = x * (D * ∏ y ∈ S, (y + 1)) := by rw [balance]
      _ ≤ D * ((x + (2 ^ S.card - 1)) * ∏ y ∈ S, y) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using h
      _ = D * (x + (2 ^ S.card - 1)) * (∏ y ∈ S, y) := by ring
  have hc : x * N ≤ D * (x + (2 ^ S.card - 1)) :=
    (mul_le_mul_iff_left₀ hP).mp h'
  nlinarith

/-- Integer form of the reciprocal-tail bound: no logarithms or division. -/
theorem product_tail_bound (S : Finset ℕ) {x : ℕ}
    (hcard : S.card ≤ x) (hS : ∀ y ∈ S, x ≤ y) :
    (x-S.card) * (∏ y ∈ S, (y+1)) ≤ x * ∏ y ∈ S, y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert y S hy ih =>
      have hxcard : S.card+1 ≤ x := by simpa [hy] using hcard
      have hxcard' : S.card ≤ x := by omega
      have hxy : x ≤ y := hS y (Finset.mem_insert_self _ _)
      have hs : ∀ z ∈ S, x ≤ z := fun z hz => hS z (Finset.mem_insert_of_mem hz)
      have hi := ih hxcard' hs
      have hc : (x-(S.card+1))*(y+1) ≤ y*(x-S.card) := by
        have h1 := Nat.sub_add_cancel hxcard
        have h2 := Nat.sub_add_cancel hxcard'
        nlinarith
      simp only [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
      calc
        (x-(S.card+1))*((y+1)*∏ z ∈ S, (z+1)) =
            ((x-(S.card+1))*(y+1))*(∏ z ∈ S, (z+1)) := by ring
        _ ≤ (y*(x-S.card))*(∏ z ∈ S, (z+1)) :=
          Nat.mul_le_mul_right _ hc
        _ = y*((x-S.card)*(∏ z ∈ S, (z+1))) := by ring
        _ ≤ y*(x*∏ z ∈ S, z) := Nat.mul_le_mul_left _ hi
        _ = x*(y*∏ z ∈ S, z) := by ring

theorem least_component_linear_bound {S : Finset ℕ} {N D x : ℕ}
    (hx : 1 ≤ x) (hS : ∀ y ∈ S, x ≤ y) (hND : D < N)
    (balance : D * (∏ y ∈ S, (y+1)) = N * ∏ y ∈ S, y) :
    x ≤ S.card*(D+1) := by
  by_cases hc : S.card ≤ x
  · have hp : 0 < ∏ y ∈ S, y :=
      Finset.prod_pos (fun y hy => lt_of_lt_of_le (by omega : 0 < x) (hS y hy))
    have ht := Nat.mul_le_mul_left D (product_tail_bound S hc hS)
    have hi : ((x-S.card)*N)*(∏ y ∈ S, y) ≤
        (D*x)*(∏ y ∈ S, y) := by
      calc
        _ = (x-S.card)*(N*∏ y ∈ S, y) := by ring
        _ = (x-S.card)*(D*∏ y ∈ S, (y+1)) := by rw [balance]
        _ ≤ D*(x*∏ y ∈ S, y) := by
          simpa only [mul_assoc, mul_comm, mul_left_comm] using ht
        _ = _ := by ring
    have hi' := (mul_le_mul_iff_left₀ hp).mp hi
    have hstep := Nat.mul_le_mul_left (x-S.card) (show D+1 ≤ N by omega)
    have hsub := Nat.sub_add_cancel hc
    nlinarith
  · have hm : S.card ≤ S.card*(D+1) := by
      have h := Nat.mul_le_mul_left S.card (show 1 ≤ D+1 by omega)
      simpa using h
    omega

/-- A completely explicit bound for every component of a fixed rational
abundance product. The entries need only be positive integers. -/
theorem component_bound_aux (m : ℕ) :
    ∀ (S : Finset ℕ), S.card = m → ∀ (N D : ℕ), 0 < D → D < N →
    (∀ x ∈ S, 0 < x) →
    D * (∏ x ∈ S, (x + 1)) = N * (∏ x ∈ S, x) →
    ∀ x ∈ S, x ≤ (m*(D+1)+1) ^ (2 ^ (m - 1)) := by
  induction m with
  | zero =>
      intro S hc N D hD hND hp balance x hx
      have : S = ∅ := Finset.card_eq_zero.mp hc
      simp [this] at hx
  | succ m ih =>
      intro S hc N D hD hND hp balance x hx
      have hs : S.Nonempty := ⟨x, hx⟩
      let z := S.min' hs
      have hz : z ∈ S := Finset.min'_mem S hs
      have zp : 0 < z := hp z hz
      have zle : ∀ y ∈ S, z ≤ y := fun y hy => Finset.min'_le S y hy
      have first : z ≤ (m+1)*(D+1) := by
        simpa only [hc] using least_component_linear_bound (by omega : 1 ≤ z) zle hND balance
      let C := (m+1)*(D+1)+1
      have cp : 1 ≤ C := by dsimp [C]; omega
      have ep : 1 ≤ 2^m := Nat.one_le_pow _ _ (by decide)
      have Cpow : C ≤ C^(2^m) := by
        simpa using Nat.pow_le_pow_right cp ep
      by_cases hzx : x = z
      · subst x
        have : z ≤ C := first.trans (by
          dsimp [C]
          omega)
        simpa using this.trans Cpow
      let T := S.erase z
      have xt : x ∈ T := Finset.mem_erase.mpr ⟨hzx, hx⟩
      have tc : T.card = m := by
        dsimp [T]
        rw [Finset.card_erase_of_mem hz, hc]
        omega
      have mp : 0 < m := by
        have h := Finset.card_pos.mpr (show T.Nonempty from ⟨x, xt⟩)
        omega
      have tp : ∀ y ∈ T, 0 < y := fun y hy => hp y (Finset.mem_of_mem_erase hy)
      let Dt := D*(z+1)
      let Nt := N*z
      have dtp : 0 < Dt := Nat.mul_pos hD (by omega)
      have tbalance : Dt * (∏ y ∈ T, (y+1)) = Nt * (∏ y ∈ T, y) := by
        dsimp [Dt, Nt, T]
        have h := balance
        rw [← Finset.mul_prod_erase S (fun y => y+1) hz,
            ← Finset.mul_prod_erase S (fun y => y) hz] at h
        simpa only [mul_assoc] using h
      have tND : Dt < Nt := by
        have hl : (∏ y ∈ T, y) < ∏ y ∈ T, (y+1) :=
          Finset.prod_lt_prod_of_nonempty tp
            (fun y hy => Nat.lt_succ_self y) ⟨x, xt⟩
        have h := Nat.mul_lt_mul_of_pos_left hl dtp
        rw [tbalance] at h
        exact Nat.lt_of_mul_lt_mul_right h
      have tail := ih T tc Nt Dt dtp tND tp tbalance x xt
      have zplus : z+1 ≤ C := by dsimp [C]; omega
      have base : m*(Dt+1)+1 ≤ C^2 := by
        have hdt := Nat.mul_le_mul_left D zplus
        have hm : m+1 ≤ C := by dsimp [C]; nlinarith
        have hmD : m*D+1 ≤ C := by dsimp [C]; nlinarith
        have hmul := Nat.mul_le_mul_left C hmD
        have hdt' := Nat.mul_le_mul_left m hdt
        dsimp [Dt, C]
        nlinarith
      have exponents : 2 * 2^(m-1) = 2^m := by
        have hm : m-1+1 = m := by omega
        rw [mul_comm, ← pow_succ, hm]
      calc
        x ≤ (m*(Dt+1)+1)^(2^(m-1)) := tail
        _ ≤ (C^2)^(2^(m-1)) := Nat.pow_le_pow_left base _
        _ = C^(2^m) := by rw [← pow_mul, exponents]
        _ = ((m+1)*(D+1)+1)^(2^((m+1)-1)) := by simp [C]

theorem component_bound {S : Finset ℕ} {N D : ℕ}
    (hD : 0 < D) (hND : D < N) (hp : ∀ x ∈ S, 0 < x)
    (balance : D * (∏ x ∈ S, (x+1)) = N * ∏ x ∈ S, x)
    {x : ℕ} (hx : x ∈ S) :
    x ≤ (S.card*(D+1)+1) ^ (2 ^ (S.card-1)) :=
  component_bound_aux S.card S rfl N D hD hND hp balance x hx

#print axioms component_bound

end Erdos1052RationalProduct
