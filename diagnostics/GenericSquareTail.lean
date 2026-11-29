/-!
# Uniform width-two square-tensor tail for every first-axis dimension a >= 3

Uses the existing private SixSliceTensor.grow theorem, the separately
kernel-verified Cross(a,2,a), and an independently verified arithmetic
identity for the critical ceiling. The finite Spans/Border witnesses
are parameters, not axioms or asserted solved conjectures.

Append to the exact upstream six-slice reduction, CrossAllStandalone,
and SevenCriticalCeilingGeneral, in that order.
-/

namespace SixSliceTensor

private def criticalSquareR (a m : ℕ) : ℕ :=
  a*m*m ⌈/⌉ (a+2*m-2)

/-- One finite base and one matching finite border, plus Cross(a,2,a),
produce infinitely many *sharp* square-tangent witnesses past the
explicit arithmetic threshold. -/
theorem generic_square_tail_of_seed
    (a m : ℕ) (ha : 3 ≤ a) (ham : a ≤ m)
    (hlarge : a*(a-2)^2 < 2*m+(a-2))
    (base : Spans a m m (criticalSquareR a m))
    (border : Border a m 2 (criticalSquareR a m) a)
    (t : ℕ) :
    Spans a (m+2*t) (m+2*t) (criticalSquareR a (m+2*t)) := by
  have hc : Cross a 2 a := OMA.CrossSmall.crossAll a (by omega)
  have hgrow : Spans a (m+2*t) (m+2*t)
      (criticalSquareR a m + a*t) :=
    grow a m 2 (criticalSquareR a m) a t base border hc
  have hceil := OMA.EventualCeiling.eventual_iteration a m t ha ham hlarge
  change criticalSquareR a (m+2*t) =
    criticalSquareR a m + a*t at hceil
  simpa only [hceil] using hgrow

/-- A pair of adjacent finite base/border seeds suffices for all
square widths n >= m, not only one parity class. -/
theorem generic_square_tail_of_adjacent_seeds
    (a m : ℕ) (ha : 3 ≤ a) (ham : a ≤ m)
    (hlarge : a*(a-2)^2 < 2*m+(a-2))
    (base0 : Spans a m m (criticalSquareR a m))
    (border0 : Border a m 2 (criticalSquareR a m) a)
    (base1 : Spans a (m+1) (m+1) (criticalSquareR a (m+1)))
    (border1 : Border a (m+1) 2 (criticalSquareR a (m+1)) a)
    (n : ℕ) (hmn : m ≤ n) :
    Spans a n n (criticalSquareR a n) := by
  let t := (n-m)/2
  by_cases heven : (n-m)%2 = 0
  · have heq : n = m+2*t := by dsimp [t]; omega
    rw [heq]
    exact generic_square_tail_of_seed a m ha ham hlarge base0 border0 t
  · have heq : n = (m+1)+2*t := by dsimp [t]; omega
    have hl1 : a*(a-2)^2 < 2*(m+1)+(a-2) := by omega
    rw [heq]
    exact generic_square_tail_of_seed a (m+1) ha (by omega)
      hl1 base1 border1 t

/-- A uniform cubic-in-a starting width beyond which the ceiling is
affine on both parity classes. No unproved tensor hypothesis is used. -/
def stableStart (a : ℕ) : ℕ := a*(a-2)^2

theorem stableStart_conditions (a : ℕ) (ha : 3 ≤ a) :
    a ≤ stableStart a ∧
      a*(a-2)^2 < 2*(stableStart a)+(a-2) := by
  have hb : 0 < a-2 := by omega
  have hsq : 1 ≤ (a-2)^2 := by
    have hp : 0 < (a-2)^2 := by positivity
    omega
  have hle : a ≤ a*(a-2)^2 := by
    calc
      a = a*1 := by omega
      _ ≤ a*((a-2)^2) := Nat.mul_le_mul_left a hsq
  have hpos : 0 < a*(a-2)^2 := by positivity
  constructor
  · exact hle
  · dsimp [stableStart]
    omega

/-- Conditional uniform tail for every a >= 4 (avoids 3-odd defectivity): the only input at each a is
two explicit finite base/border pairs. This theorem does NOT prove
those seed pairs exist for any unverified a. -/
theorem all_large_squares_of_uniform_seeds
    (hseeds : ∀ a : ℕ, 4 ≤ a →
      let m := stableStart a
      Spans a m m (criticalSquareR a m) ∧
      Border a m 2 (criticalSquareR a m) a ∧
      Spans a (m+1) (m+1) (criticalSquareR a (m+1)) ∧
      Border a (m+1) 2 (criticalSquareR a (m+1)) a) :
    ∀ a n : ℕ, 4 ≤ a → stableStart a ≤ n →
      Spans a n n (criticalSquareR a n) := by
  intro a n ha hn
  obtain ⟨s0,b0,s1,b1⟩ := hseeds a ha
  have ha3 : 3 ≤ a := by omega
  have hst := stableStart_conditions a ha3
  exact generic_square_tail_of_adjacent_seeds a (stableStart a)
    ha3 hst.1 hst.2 s0 b0 s1 b1 n hn

/-- Convert the uniform complex tangent witnesses to the *same bounded
integer-grid witness* required by the original Friedland reduction.
No auxiliary field, tensor dimension, or rank is weakened. -/
theorem bounded_square_tail_of_adjacent_seeds
    (a m : ℕ) (ha : 3 ≤ a) (ham : a ≤ m)
    (hlarge : a*(a-2)^2 < 2*m+(a-2))
    (base0 : Spans a m m (criticalSquareR a m))
    (border0 : Border a m 2 (criticalSquareR a m) a)
    (base1 : Spans a (m+1) (m+1) (criticalSquareR a (m+1)))
    (border1 : Border a (m+1) 2 (criticalSquareR a (m+1)) a)
    (n : ℕ) (hmn : m ≤ n) :
    let r := criticalSquareR a n
    let D := 2*(a*n*n)+1
    ∃ x : Fin r → Fin a → Fin D,
      ∃ y z : Fin r → Fin n → Fin D,
      ∀ T : Fin a → Fin n → Fin n → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v w : Fin r → Fin n → ℂ,
          ∀ i j k,
            T i j k = ∑ t,
              (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
               ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
               ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k)) := by
  have hs := generic_square_tail_of_adjacent_seeds a m ha ham hlarge
    base0 border0 base1 border1 n hmn
  exact CriticalReduction.bounded_of_witness hs

/-- Conditional generic-rank equality in the exact FormalConjectures
predicate, for *every* square width past a valid pair of finite seeds. -/
theorem generic_rank_square_tail_of_adjacent_seeds
    (a m : ℕ) (ha : 3 ≤ a) (ham : a ≤ m)
    (hlarge : a*(a-2)^2 < 2*m+(a-2))
    (base0 : Spans a m m (criticalSquareR a m))
    (border0 : Border a m 2 (criticalSquareR a m) a)
    (base1 : Spans a (m+1) (m+1) (criticalSquareR a (m+1)))
    (border1 : Border a (m+1) 2 (criticalSquareR a (m+1)) a)
    (n : ℕ) (hmn : m ≤ n) :
    Arxiv.«0805.3777».IsGenericRank [a,n,n] (criticalSquareR a n) := by
  have hw := bounded_square_tail_of_adjacent_seeds a m ha ham hlarge
    base0 border0 base1 border1 n hmn
  have hd : a+n+n-2 = a+2*n-2 := by omega
  have hbound :
      let r := a*n*n ⌈/⌉ (a+n+n-2)
      let D := 2*(a*n*n)+1
      ∃ x : Fin r → Fin a → Fin D,
        ∃ y z : Fin r → Fin n → Fin D,
        ∀ T : Fin a → Fin n → Fin n → ℂ,
          ∃ u : Fin r → Fin a → ℂ,
          ∃ v w : Fin r → Fin n → ℂ,
            ∀ i j k,
              T i j k = ∑ t,
                (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
                 ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
                 ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k)) := by
    simpa only [hd, criticalSquareR] using hw
  have hg := OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    a n n ha (by omega) (by omega) hbound
  simpa only [hd, criticalSquareR] using hg

#print axioms SixSliceTensor.bounded_square_tail_of_adjacent_seeds
#print axioms SixSliceTensor.generic_rank_square_tail_of_adjacent_seeds

#print axioms SixSliceTensor.generic_square_tail_of_seed
#print axioms SixSliceTensor.generic_square_tail_of_adjacent_seeds
#print axioms SixSliceTensor.stableStart_conditions
#print axioms SixSliceTensor.all_large_squares_of_uniform_seeds

end SixSliceTensor
