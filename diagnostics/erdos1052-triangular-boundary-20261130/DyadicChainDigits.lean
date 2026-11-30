/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact binary support of a dyadic chain

The path hypotheses retain every successor equation.  Primality is not
assumed here: the identities apply to any positive dyadic arithmetic path.
The terminal equation is explicitly dyadic, and must not be substituted
for a general terminal value `2^r * 5^u - 1` with `u > 0`.
-/

namespace Erdos1052Phase9.DyadicChainDigits

/-- The ordered internal multiplier exponents of a complete unary path. -/
inductive Path : List ℕ → ℕ → ℕ → Prop
  | nil (z : ℕ) : Path [] z z
  | cons {h : ℕ} {hs : List ℕ} {q child z : ℕ}
      (step : q + 1 = 2^h * child) (rest : Path hs child z) :
      Path (h :: hs) q z

/-- Affine intercept obtained from all internal successor equations. -/
def intercept : List ℕ → ℕ
  | [] => 0
  | h :: hs => 1 + 2^h * intercept hs

/-- The strictly increasing partial exponent sums, including 0 and the total. -/
def offsets : List ℕ → List ℕ
  | [] => [0]
  | h :: hs => 0 :: (offsets hs).map (h + ·)

/-- Number of gaps of size at least two between consecutive indices. -/
def gapCount : List ℕ → ℕ
  | a :: b :: ls => (if a + 1 < b then 1 else 0) + gapCount (b :: ls)
  | _ => 0

/-- Internal vertices whose dyadic multiplier is greater than two. -/
def exceptions : List ℕ → ℕ
  | [] => 0
  | h :: hs => (if 1 < h then 1 else 0) + exceptions hs

theorem path_affine {hs : List ℕ} {q z : ℕ} (hp : Path hs q z) :
    q + intercept hs = 2^hs.sum * z := by
  induction hp with
  | nil z => simp [intercept]
  | @cons h hs q child z hstep hrest ih =>
      simp only [intercept, List.sum_cons, pow_add]
      nlinarith [congrArg (fun t => 2^h * t) ih]

theorem intercept_lt_multiplier {hs : List ℕ}
    (hpos : ∀ h ∈ hs, 1 ≤ h) : intercept hs < 2^hs.sum := by
  induction hs with
  | nil => simp [intercept]
  | cons h hs ih =>
      have hh : 1 ≤ h := hpos h (by simp)
      have htail : ∀ k ∈ hs, 1 ≤ k := fun k hk => hpos k (by simp [hk])
      have hih := ih htail
      have hpow : 2 ≤ 2^h := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh
      simp only [intercept, List.sum_cons, pow_add]
      nlinarith

theorem offsets_sorted {hs : List ℕ}
    (hpos : ∀ h ∈ hs, 1 ≤ h) : (offsets hs).SortedLT := by
  induction hs with
  | nil => simp [offsets, List.sortedLT_iff_pairwise]
  | cons h hs ih =>
      have hh : 1 ≤ h := hpos h (by simp)
      have htail : ∀ k ∈ hs, 1 ≤ k := fun k hk => hpos k (by simp [hk])
      have hih := ih htail
      rw [offsets, List.sortedLT_iff_pairwise, List.pairwise_cons]
      constructor
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
        omega
      · rw [List.pairwise_map]
        exact hih.pairwise.imp (by intro a b hab; omega)

theorem offsets_length (hs : List ℕ) : (offsets hs).length = hs.length + 1 := by
  induction hs with
  | nil => simp [offsets]
  | cons h hs ih => simp [offsets, ih]

theorem offsets_sum (hs : List ℕ) :
    ((offsets hs).map (fun s => 2^s)).sum = 2^hs.sum + intercept hs := by
  induction hs with
  | nil => simp [offsets, intercept]
  | cons h hs ih =>
      simp only [offsets, List.map_cons, List.map_map, List.sum_cons,
        pow_zero, pow_add, List.sum_cons, intercept]
      have hm : (fun s => 2^s) ∘ (h + ·) = fun s => 2^h * 2^s := by
        funext s
        simp [pow_add]
      rw [hm, List.sum_map_mul_left, ih]
      ring

/-- The binary defect is an exact sum with no repeated exponent. -/
theorem path_binary_defect {hs : List ℕ} {q z r : ℕ}
    (hp : Path hs q z) (hleaf : z + 1 = 2^r) :
    q + ((offsets hs).map (fun s => 2^s)).sum = 2^(hs.sum + r) := by
  have haff := path_affine hp
  rw [offsets_sum, pow_add]
  nlinarith [congrArg (fun t => 2^hs.sum * t) hleaf]

/-- Every one-bit of the binary defect is one partial exponent sum. -/
theorem defect_bitIndices {hs : List ℕ} {q z r : ℕ}
    (hpos : ∀ h ∈ hs, 1 ≤ h) (hp : Path hs q z)
    (hleaf : z + 1 = 2^r) :
    (2^(hs.sum + r) - q).bitIndices = offsets hs := by
  have hdef := path_binary_defect hp hleaf
  have heq : 2^(hs.sum + r) - q =
      ((offsets hs).map (fun s => 2^s)).sum := by omega
  rw [heq]
  exact Nat.bitIndices_sum_map_two_pow (offsets_sorted hpos)

theorem defect_bitIndices_length {hs : List ℕ} {q z r : ℕ}
    (hpos : ∀ h ∈ hs, 1 ≤ h) (hp : Path hs q z)
    (hleaf : z + 1 = 2^r) :
    (2^(hs.sum + r) - q).bitIndices.length = hs.length + 1 := by
  rw [defect_bitIndices hpos hp hleaf, offsets_length]

theorem gapCount_map_add (ls : List ℕ) (k : ℕ) :
    gapCount (ls.map (k + ·)) = gapCount ls := by
  induction ls using gapCount.induct with
  | case1 a b ls ih =>
      simp only [List.map_cons, gapCount]
      have heq : (k + a + 1 < k + b) ↔ (a + 1 < b) := by omega
      rw [if_congr heq rfl rfl]
      simpa only [List.map_cons] using
        congrArg (fun t => (if a + 1 < b then 1 else 0) + t) ih
  | case2 ls h =>
      cases ls with
      | nil => simp [gapCount]
      | cons a ls =>
          cases ls with
          | nil => simp [gapCount]
          | cons b ls => exact False.elim (h a b ls rfl)

theorem offsets_gapCount (hs : List ℕ) : gapCount (offsets hs) = exceptions hs := by
  induction hs with
  | nil => simp [offsets, exceptions, gapCount]
  | cons h hs ih =>
      obtain ⟨tail, heq⟩ : ∃ tail, offsets hs = 0 :: tail := by
        cases hs with
        | nil => exact ⟨[], rfl⟩
        | cons h' hs => exact ⟨(offsets hs).map (h' + ·), rfl⟩
      have hg : gapCount (h :: tail.map (h + ·)) = exceptions hs := by
        simpa only [heq, List.map_cons, Nat.add_zero] using
          (gapCount_map_add (offsets hs) h).trans ih
      simpa only [offsets, heq, List.map_cons, Nat.add_zero, gapCount,
        Nat.zero_add, exceptions] using
        congrArg (fun t => (if 1 < h then 1 else 0) + t) hg

/-- A reset count is exactly the number of nonconsecutive one-bit gaps. -/
theorem exceptions_eq_defect_gaps {hs : List ℕ} {q z r : ℕ}
    (hpos : ∀ h ∈ hs, 1 ≤ h) (hp : Path hs q z)
    (hleaf : z + 1 = 2^r) :
    exceptions hs = gapCount (2^(hs.sum + r) - q).bitIndices := by
  rw [defect_bitIndices hpos hp hleaf, offsets_gapCount]

#print axioms path_affine
#print axioms intercept_lt_multiplier
#print axioms offsets_sorted
#print axioms offsets_length
#print axioms offsets_sum
#print axioms path_binary_defect
#print axioms defect_bitIndices
#print axioms defect_bitIndices_length
#print axioms gapCount_map_add
#print axioms offsets_gapCount
#print axioms exceptions_eq_defect_gaps

end Erdos1052Phase9.DyadicChainDigits
