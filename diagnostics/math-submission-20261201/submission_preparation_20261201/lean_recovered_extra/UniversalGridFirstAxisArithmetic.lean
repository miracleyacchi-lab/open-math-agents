import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Universal first-axis grid arithmetic, not a geometric existence theorem

For any first dimension a≥5 a single d×d×a local grid format exists
whose *dimension count* is exactly rank sharp. Its local tangent
surjectivity is NOT proved here; that is the still-open uniform
geometric certificate obligation.
-/

namespace OMA.GridParameters

/-- Odd first modes: a=5+2k, d=3+2k, g=2(k+2)^2-1. -/
theorem odd_balance (k : ℕ) :
    let a := 5+2*k
    let d := 3+2*k
    let g := 2*(k+2)*(k+2)-1
    a+2*d*g = a*d*d+2 := by
  dsimp only
  have hk : 0 < 2*(k+2)*(k+2) := by positivity
  have he : (2*(k+2)*(k+2)-1)+1 =
      2*(k+2)*(k+2) := by omega
  have hm := congrArg (fun v : ℕ => 2*(3+2*k)*v) he
  nlinarith [hm]

/-- Even first modes: a=6+2k, d=2+k, g=d^2+d-1. -/
theorem even_balance (k : ℕ) :
    let a := 6+2*k
    let d := 2+k
    let g := (2+k)*(2+k)+(2+k)-1
    a+2*d*g = a*d*d+2 := by
  dsimp only
  have he : ((2+k)*(2+k)+(2+k)-1)+1 =
      (2+k)*(2+k)+(2+k) := by omega
  have hm := congrArg (fun v : ℕ => 2*(2+k)*v) he
  nlinarith [hm]

private theorem perfect_grid_ceil (D r : ℕ) (hD : 0 < D) (hr : 0 < r) :
    (D*r) ⌈/⌉ D = r := by
  have hu : (D*r) ⌈/⌉ D ≤ r :=
    (ceilDiv_le_iff_le_mul hD).mpr (by omega)
  have hl : r ≤ (D*r) ⌈/⌉ D := by
    by_contra h
    have hsmall : (D*r) ⌈/⌉ D ≤ r-1 := by omega
    have hx : D*r ≤ D*(r-1) :=
      (ceilDiv_le_iff_le_mul hD).mp hsmall
    have hlt : r-1 < r := Nat.sub_lt hr (by decide)
    have hmul : D*(r-1) < D*r := Nat.mul_lt_mul_of_pos_left hlt hD
    exact (not_lt_of_ge hx) hmul
  exact le_antisymm hu hl

/-- The rank-parameter equality is exact for every balanced
grid configuration, independently of its local tangent factors. -/
theorem balanced_grid_ceiling (a d g : ℕ)
    (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hbal : a+2*d*g=a*d*d+2) :
    a*(d*g)*(d*g) ⌈/⌉ (a+(d*g)+(d*g)-2) = g*g := by
  have hden : a+(d*g)+(d*g)-2=a*d*d := by
    have he : d*g+d*g=2*d*g := by ring
    omega
  have hnum : a*(d*g)*(d*g)=(a*d*d)*(g*g) := by ring
  rw [hden,hnum]
  exact perfect_grid_ceil (a*d*d) (g*g) (by positivity) (by positivity)

/-- Every a≥5 has *some* rank-sharp dimension-count grid format.
There is NO assertion that its local tangent matrix has full rank. -/
theorem candidate_for_every_first_axis (a : ℕ) (ha : 5 ≤ a) :
    ∃ d g : ℕ, 2 ≤ d ∧ 0 < g ∧
      a+2*d*g=a*d*d+2 := by
  by_cases hodd : a % 2 = 1
  · let k := (a-5)/2
    have hak : a=5+2*k := by dsimp [k]; omega
    let d := 3+2*k
    let g := 2*(k+2)*(k+2)-1
    refine ⟨d,g,by dsimp [d]; omega,?_,?_⟩
    · dsimp [g]
      have hk : 2 ≤ 2*(k+2)*(k+2) := by nlinarith
      omega
    · rw [hak]
      exact odd_balance k
  · let k := (a-6)/2
    have ha6 : 6 ≤ a := by omega
    have hak : a=6+2*k := by dsimp [k]; omega
    let d := 2+k
    let g := (2+k)*(2+k)+(2+k)-1
    refine ⟨d,g,by dsimp [d]; omega,?_,?_⟩
    · dsimp [g]
      have hk : 0 < (2+k)*(2+k)+(2+k) := by positivity
      omega
    · rw [hak]
      exact even_balance k

#print axioms odd_balance
#print axioms even_balance
#print axioms balanced_grid_ceiling
#print axioms candidate_for_every_first_axis

end OMA.GridParameters
