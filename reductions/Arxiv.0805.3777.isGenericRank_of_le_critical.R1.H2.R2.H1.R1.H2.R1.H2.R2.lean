import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1
import Mathlib

open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2

/- The two small axes have uniform constructions. The next six axes use
   width anchors. Higher axes use a different, bounded set of exceptions. -/

def H1 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 →
    (a = 3 ∨ a = 4) →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

def H2 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 →
    (8 ≤ a ∧ a ≤ 13) →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

def H3 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 →
    14 ≤ a →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro hs hm hl a m ha hw hc hx h5 h6 h7
  by_cases e : a = 3 ∨ a = 4
  · exact hs a m ha hw hc hx h5 h6 h7 e
  by_cases f : 14 ≤ a
  · exact hl a m ha hw hc hx h5 h6 h7 f
  · exact hm a m ha hw hc hx h5 h6 h7 (by omega)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2
