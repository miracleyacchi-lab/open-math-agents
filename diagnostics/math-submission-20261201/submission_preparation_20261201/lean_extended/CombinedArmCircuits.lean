import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Research lemmas for combined-arm circuits. The current local verification record is supplied with this copy.
The omitted-index solvability hypotheses below are supplied mathematically by
the standard basis plus/minus its sum. Formal construction of those bases,
the Vandermonde core and private Spans gluing remain separate obligations. -/

namespace OMA.CombinedArmCircuits

/-- Two successive omitted-index basis solves kill all complement-sum
constraints of the residual arm tensor. -/
theorem arm_correction {I E W : Type*} [Fintype I] [Fintype E] [DecidableEq I]
    (X : I → E → ℂ) (z : I → W → ℂ)
    (hz : ∀ i : I, ∀ v : W → ℂ, ∃ c : I → ℂ,
      ∀ w, v w = ∑ j, if j = i then 0 else c j * z j w)
    (hx : ∀ j : I, ∀ c : I → ℂ, ∃ u : E → ℂ,
      ∀ i, i ≠ j → (∑ e, X i e * u e) = c i)
    (T : E → I → W → ℂ) :
    ∃ U : I → E → ℂ, ∀ i w,
      (∑ j : I, if j = i then 0 else
        ∑ e : E, X i e * (T e j w - U j e * z j w)) = 0 := by
  classical
  let P : I → W → ℂ := fun i w =>
    ∑ j : I, if j = i then 0 else ∑ e : E, X i e * T e j w
  choose C hC using fun i => hz i (P i)
  choose U hU using fun j => hx j (fun i => C i j)
  refine ⟨U, ?_⟩
  intro i w
  have heq :
      (∑ j : I, if j = i then 0 else
        ∑ e : E, X i e * (T e j w - U j e * z j w)) =
      P i w - (∑ j : I, if j = i then 0 else C i j * z j w) := by
    unfold P
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · simp [h]
    · have hm : (∑ e : E, X i e * (U j e * z j w)) =
          C i j * z j w := by
        calc
          _ = (∑ e : E, X i e * U j e) * z j w := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro e _
            ring
          _ = _ := by rw [hU j i (Ne.symm h)]
      simp only [if_neg h, mul_sub, Finset.sum_sub_distrib, hm]
  rw [heq, ← hC i w, sub_self]

/-- Explicit inverse of the complement-sum basis (J-I). -/
theorem complement_reconstruction {I : Type*} [Fintype I] [DecidableEq I]
    (d : ℂ) (hd : d * ((Fintype.card I : ℂ) - 1) = 1)
    (F : I → ℂ) (j : I) :
    (∑ i : I, (d - (if i = j then 1 else 0)) *
      ((∑ l : I, F l) - F i)) = F j := by
  classical
  let s : ℂ := ∑ l : I, F l
  change (∑ i : I, (d - (if i = j then 1 else 0)) * (s - F i)) = F j
  have hs : (∑ i : I, (s - F i)) = ((Fintype.card I : ℂ) - 1) * s := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (Fintype.card I : ℂ) * s - s = _
    ring
  have hdiag : (∑ i : I, (if i = j then (1 : ℂ) else 0) * (s - F i)) =
      s - F j := by
    simp [ite_mul]
  calc
    _ = d * (∑ i : I, (s - F i)) -
        (∑ i : I, (if i = j then (1 : ℂ) else 0) * (s - F i)) := by
      simp only [sub_mul]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = F j := by rw [hs, hdiag, ← mul_assoc, hd, one_mul]; ring

/-- Each block of n-1 external coordinates saves precisely one term. -/
theorem arm_saving_count (a b n k : ℤ) :
    n + n*(n-3) + (a-n)*(b-n) + k*n*(n-2) +
      (a+b-2*n-k*(n-1))*(n-1) = a*b-a-b-k := by ring

/-- At divisible capacities, the circuit partition inequality equals
the original dimension-count upper bound. -/
theorem capacity_iff (a b k r c N : ℤ)
    (hr : r = a*b-a-b-k) (hN : a+b+k = (k+2)*N) (hk : 0 < k+2) :
    a*b*c ≤ r*(a+b+c-2) ↔ r ≤ N*(r-c) := by
  have hab : a*b-r = a+b+k := by linarith only [hr]
  have heq : r*(a+b+c-2)-a*b*c = (k+2)*(N*(r-c)-r) := by
    calc
      _ = r*(a+b-2)-(a*b-r)*c := by ring
      _ = (a+b+k)*(r-c)-(k+2)*r := by rw [hab]; ring
      _ = _ := by rw [hN]; ring
  constructor
  · intro h
    by_contra! hb
    have hn : (k+2)*(N*(r-c)-r) < 0 :=
      mul_neg_of_pos_of_neg hk (sub_neg.mpr hb)
    linarith only [heq, h, hn]
  · intro h
    have hp : 0 ≤ (k+2)*(N*(r-c)-r) :=
      mul_nonneg (le_of_lt hk) (sub_nonneg.mpr h)
    linarith only [heq, hp]

end OMA.CombinedArmCircuits

#print axioms OMA.CombinedArmCircuits.arm_correction
#print axioms OMA.CombinedArmCircuits.complement_reconstruction
#print axioms OMA.CombinedArmCircuits.arm_saving_count
#print axioms OMA.CombinedArmCircuits.capacity_iff
