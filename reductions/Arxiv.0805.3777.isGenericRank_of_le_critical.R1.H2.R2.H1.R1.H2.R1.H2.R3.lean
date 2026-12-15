import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1
import Mathlib

open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3

/- Width-two growth and bounded anchor witnesses, from the archived exact proof. -/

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
  ∀ a m : ℕ, 8 ≤ a → a ≤ m →
    ((a)*(m+2)*(m+2) ⌈/⌉ ((a)+(m+2)+(m+2)-2)) = ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2))+a →
    (let r := a*m*m ⌈/⌉ (a+m+m-2)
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
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))) →
    let r := a*(m+2)*(m+2) ⌈/⌉ (a+(m+2)+(m+2)-2)
    let D := 2*(a*(m+2)*(m+2))+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin (m+2) → Fin D,
    ∃ z : Fin r → Fin (m+2) → Fin D,
      ∀ T : Fin a → Fin (m+2) → Fin (m+2) → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin (m+2) → ℂ,
        ∃ w : Fin r → Fin (m+2) → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

def H3 : Prop :=
  ∀ a m : ℕ, (8 ≤ a ∧ a ≤ 13) → a ≤ m →
    (m < a+2 ∨ ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2)) < ((a)*(m-2)*(m-2) ⌈/⌉ ((a)+(m-2)+(m-2)-2))+a) →
    m ≤ a+a*(a-2)*(a-2)+1 →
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

def H4 : Prop :=
  ∀ a m : ℕ, 14 ≤ a → a ≤ m →
    (m < a+2 ∨ ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2)) < ((a)*(m-2)*(m-2) ⌈/⌉ ((a)+(m-2)+(m-2)-2))+a) →
    m ≤ a+a*(a-2)*(a-2)+1 →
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

theorem expected_step_le (a m : ℕ) (ha : 2 ≤ a) (hm : 0 < m) :
    ((a)*((m+2))*((m+2)) ⌈/⌉ ((a)+((m+2))+((m+2))-2)) ≤ ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2)) + a := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  let r := (((b+2))*(m)*(m) ⌈/⌉ (((b+2))+(m)+(m)-2))
  have hd : b+2*m > 0 := by omega
  have hd' : b+2*m+4 > 0 := by omega
  have hden : b+2+m+m-2 = b+2*m := by omega
  have hden' : b+2+(m+2)+(m+2)-2 = b+2*m+4 := by omega
  have h : (b+2)*m*m ≤ r*(b+2*m) := by
    dsimp [r]
    rw [hden]
    simpa only [Nat.mul_comm] using
      (ceilDiv_le_iff_le_mul hd).mp (le_refl ((b+2)*m*m ⌈/⌉ (b+2*m)))
  rw [hden']
  change (b+2)*(m+2)*(m+2) ⌈/⌉ (b+2*m+4) ≤ r+(b+2)
  apply (ceilDiv_le_iff_le_mul hd').mpr
  have hc : (b+2)*(m+2)*(m+2)*(b+2*m) ≤
      (r+(b+2))*(b+2*m+4)*(b+2*m) := by
    calc
      _ ≤ (b+2)*(m+2)*(m+2)*(b+2*m)+(b+2)*b*b := Nat.le_add_right _ _
      _ = ((b+2)*m*m+(b+2)*(b+2*m))*(b+2*m+4) := by ring
      _ ≤ (r*(b+2*m)+(b+2)*(b+2*m))*(b+2*m+4) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)
      _ = _ := by ring
  by_contra! hbad
  have hbad' : (r+(b+2))*(b+2*m+4) < (b+2)*(m+2)*(m+2) := by
    simpa only [Nat.mul_comm] using hbad
  exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_right hbad' hd)
theorem ceil_of_small_correction (N L C D : ℕ) (hD : 0 < D) (hC : 0 < C)
    (hCD : C ≤ D) (hEq : 4*N = L*D+C) :
    N ⌈/⌉ D = L/4+1 := by
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hD).mpr
    have hgap : L+1 ≤ 4*(L/4+1) := by omega
    have h1 : 4*N ≤ 4*((L/4+1)*D) := by
      calc
        _ = L*D+C := hEq
        _ ≤ L*D+D := Nat.add_le_add_left hCD _
        _ = (L+1)*D := by ring
        _ ≤ (4*(L/4+1))*D := Nat.mul_le_mul_right D hgap
        _ = _ := by ring
    rw [Nat.mul_comm D (L/4+1)]
    omega
  · by_contra! hn
    have hr : N ⌈/⌉ D ≤ L/4 := by omega
    have hN := (ceilDiv_le_iff_le_mul hD).mp hr
    rw [Nat.mul_comm D (L/4)] at hN
    have hgap : 4*(L/4) ≤ L := by omega
    have h1 : 4*N ≤ L*D := by
      calc
        _ ≤ 4*(L/4*D) := Nat.mul_le_mul_left 4 hN
        _ = (4*(L/4))*D := by ring
        _ ≤ L*D := Nat.mul_le_mul_right D hgap
    omega
theorem expected_tail_formula (b k : ℕ) (hb : 0 < b)
    (h : (b+2)*b*b ≤ b+2*(b+2+k)) :
    (((b+2))*((b+2+k))*((b+2+k)) ⌈/⌉ (((b+2))+((b+2+k))+((b+2+k))-2)) = ((b+2)*(b+4+2*k))/4+1 := by
  have hd : b+2+(b+2+k)+(b+2+k)-2 = b+2*(b+2+k) := by omega
  rw [hd]
  apply ceil_of_small_correction _ _ ((b+2)*b*b) _
  · omega
  · positivity
  · exact h
  · ring
theorem expected_step_eq_of_tail (a m : ℕ) (ha : 3 ≤ a) (hm : a ≤ m)
    (h : a*(a-2)*(a-2) ≤ a-2+2*m) :
    ((a)*((m+2))*((m+2)) ⌈/⌉ ((a)+((m+2))+((m+2))-2)) = ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2)) + a := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = b+2+k := ⟨m-(b+2), by omega⟩
  have hb : 0 < b := by omega
  have hc : (b+2)*b*b ≤ b+2*(b+2+k) := by
    simpa only [Nat.add_sub_cancel] using h
  have hc' : (b+2)*b*b ≤ b+2*(b+2+(k+2)) := by omega
  have hw : b+2+k+2 = b+2+(k+2) := by omega
  rw [hw, expected_tail_formula b (k+2) hb hc', expected_tail_formula b k hb hc]
  rw [show (b+2)*(b+4+2*(k+2)) = (b+2)*(b+4+2*k)+4*(b+2) by ring]
  omega
theorem anchor_bounded (a m : ℕ) (ha : 3 ≤ a) (hs : (a ≤ m ∧ (m < a+2 ∨ ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2)) < ((a)*((m-2))*((m-2)) ⌈/⌉ ((a)+((m-2))+((m-2))-2))+a))) :
    m ≤ a+a*(a-2)*(a-2)+1 := by
  by_contra! hn
  have hp : a ≤ m-2 := by omega
  have hc : a*(a-2)*(a-2) ≤ a-2+2*(m-2) := by omega
  have he := expected_step_eq_of_tail a (m-2) ha hp hc
  have hw : m-2+2=m := by omega
  rw [hw] at he
  rcases hs.2 with h | h <;> omega
theorem all_widths_of_anchors (a : ℕ) (ha : 3 ≤ a) (P : ℕ → Prop)
    (hseed : ∀ m, (a ≤ m ∧ (m < a+2 ∨ ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2)) < ((a)*((m-2))*((m-2)) ⌈/⌉ ((a)+((m-2))+((m-2))-2))+a)) → m ≤ a+a*(a-2)*(a-2)+1 → P m)
    (hstep : ∀ m, a ≤ m → ((a)*((m+2))*((m+2)) ⌈/⌉ ((a)+((m+2))+((m+2))-2)) = ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2))+a → P m → P (m+2)) :
    ∀ m, a ≤ m → P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ham
    by_cases hs : (a ≤ m ∧ (m < a+2 ∨ ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2)) < ((a)*((m-2))*((m-2)) ⌈/⌉ ((a)+((m-2))+((m-2))-2))+a))
    · exact hseed m hs (anchor_bounded a m ha hs)
    · have hm : a+2 ≤ m := by
        by_contra! hh
        exact hs ⟨ham, Or.inl hh⟩
      have hp : a ≤ m-2 := by omega
      have hw : m-2+2=m := by omega
      have hle := expected_step_le a (m-2) (by omega) (by omega)
      rw [hw] at hle
      have hge : ((a)*((m-2))*((m-2)) ⌈/⌉ ((a)+((m-2))+((m-2))-2))+a ≤ ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2)) := by
        by_contra! hh
        exact hs ⟨ham, Or.inr hh⟩
      have he : ((a)*((m-2+2))*((m-2+2)) ⌈/⌉ ((a)+((m-2+2))+((m-2+2))-2)) = ((a)*((m-2))*((m-2)) ⌈/⌉ ((a)+((m-2))+((m-2))-2))+a := by
        rw [hw]
        exact le_antisymm hle hge
      have H := hstep (m-2) hp he (ih (m-2) (by omega) hp)
      rwa [hw] at H

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro hsmall hg hsmallSeed hlargeSeed a m ha hm hc hx h5 h6 h7
  by_cases hs : a = 3 ∨ a = 4
  · exact hsmall a m ha hm hc hx h5 h6 h7 hs
  have ha8 : 8 ≤ a := by omega
  let P : ℕ → Prop := fun s =>
    let r := a*s*s ⌈/⌉ (a+s+s-2)
    let D := 2*(a*s*s)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin s → Fin D,
    ∃ z : Fin r → Fin s → Fin D,
      ∀ T : Fin a → Fin s → Fin s → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin s → ℂ,
        ∃ w : Fin r → Fin s → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))
  change P m
  refine all_widths_of_anchors a ha P ?_ ?_ m hm
  · intro s h cap
    by_cases hh : a ≤ 13
    · exact hsmallSeed a s ⟨ha8,hh⟩ h.1 h.2 cap
    · exact hlargeSeed a s (by omega) h.1 h.2 cap
  · intro s h he hp
    exact hg a s ha8 h he hp

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3
