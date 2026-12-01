import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
An elementary global bound for finite paths with monotone bounded states.
The recursion is intentionally coarse: its role is to be explicit and finite.
-/

namespace FiniteMonotoneBlocks

/-- A finite-step recursion, with no minimization or noncomputable choice. -/
def cap (H R b : ℕ) : ℕ → ℕ
  | 0 => b
  | k + 1 => (R * cap H R b k) * R ^ (H * (R * cap H R b k))

theorem cap_step_le (H R b k : ℕ) (hR : 0 < R) :
    cap H R b k ≤ cap H R b (k + 1) := by
  have h₁ : cap H R b k ≤ R * cap H R b k :=
    Nat.le_mul_of_pos_left _ hR
  have h₂ : R * cap H R b k ≤
      (R * cap H R b k) * R ^ (H * (R * cap H R b k)) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos hR)
  exact le_trans h₁ h₂

theorem base_le_cap (H R b k : ℕ) (hR : 0 < R) : b ≤ cap H R b k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (cap_step_le H R b k hR)

/-- Local monotonicity suffices on a finite prefix. -/
theorem prefix_mono (f : ℕ → ℕ) {N : ℕ}
    (hstep : ∀ i < N, f i ≤ f (i + 1)) :
    ∀ i j, i ≤ j → j ≤ N → f i ≤ f j := by
  intro i j
  induction j with
  | zero =>
      intro hij hj
      have hi : i = 0 := by omega
      simp [hi]
  | succ j ih =>
      intro hij hj
      by_cases hi : i ≤ j
      · exact le_trans (ih hi (by omega)) (hstep j (by omega))
      · have he : i = j + 1 := by omega
        simp [he]

/-- Multiplicative step bounds accumulate over any finite subinterval. -/
theorem interval_growth (p : ℕ → ℕ) {N R s k : ℕ}
    (hstep : ∀ i < N, p (i + 1) ≤ R * p i) (hsk : s + k ≤ N) :
    p (s + k) ≤ p s * R ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev := ih (by omega)
      calc
        p (s + (k + 1)) ≤ R * p (s + k) := by
          simpa [Nat.add_assoc] using hstep (s + k) (by omega)
        _ ≤ R * (p s * R ^ k) := Nat.mul_le_mul_left R hprev
        _ = p s * R ^ (k + 1) := by rw [Nat.pow_succ]; ring

/-- Bound the last label of a path whose positive state is monotone and at
most K. Each interval of constant state is shorter than H times its initial
label. A state change is allowed to take one arbitrary growth-bounded step. -/
theorem last_le_cap (p h : ℕ → ℕ) {N H R b K : ℕ}
    (hR : 0 < R) (hstart : p 0 ≤ b)
    (hstep : ∀ i < N, p (i + 1) ≤ R * p i)
    (hmono : ∀ i j, i ≤ j → j ≤ N → h i ≤ h j)
    (hpos : ∀ i ≤ N, 1 ≤ h i)
    (hbound : ∀ i ≤ N, h i ≤ K)
    (hblock : ∀ s t, s ≤ t → t ≤ N →
      (∀ i, s ≤ i → i ≤ t → h i = h s) → t - s < H * p s) :
    p N ≤ cap H R b K := by
  induction K generalizing N with
  | zero =>
      have hp := hpos 0 (by omega)
      have hb := hbound 0 (by omega)
      omega
  | succ K ih =>
      by_cases hsmall : h N ≤ K
      · have hbound' : ∀ i ≤ N, h i ≤ K := by
          intro i hi
          exact le_trans (hmono i N hi le_rfl) hsmall
        have hprev := ih hstep hmono hpos hbound' hblock
        exact le_trans hprev (cap_step_le H R b K hR)
      · have hlast : h N = K + 1 := by have := hbound N le_rfl; omega
        have hex : ∃ t, t ≤ N ∧ h t = K + 1 := ⟨N, le_rfl, hlast⟩
        let t := Nat.find hex
        have htN : t ≤ N := (Nat.find_spec hex).1
        have htstate : h t = K + 1 := (Nat.find_spec hex).2
        have hbefore : ∀ i < t, h i ≤ K := by
          intro i hi
          have hmin : ¬ (i ≤ N ∧ h i = K + 1) := Nat.find_min hex hi
          have hcap := hbound i (by omega)
          omega
        have htail : ∀ i, t ≤ i → i ≤ N → h i = h t := by
          intro i hti hi
          have hlo := hmono t i hti hi
          have hhi := hbound i hi
          omega
        let x := R * cap H R b K
        have htx : p t ≤ x := by
          by_cases ht0 : t = 0
          · have hb := base_le_cap H R b K hR
            have hx := Nat.le_mul_of_pos_left (cap H R b K) hR
            simpa [ht0, x] using le_trans hstart (le_trans hb hx)
          · have htpos : 0 < t := by omega
            have hpref : p (t - 1) ≤ cap H R b K := by
              apply ih
              · intro i hi
                exact hstep i (by omega)
              · intro i j hij hj
                exact hmono i j hij (by omega)
              · intro i hi
                exact hpos i (by omega)
              · intro i hi
                exact hbefore i (by omega)
              · intro s u hsu hu hconst
                exact hblock s u hsu (by omega) hconst
            have he := hstep (t - 1) (by omega)
            have hid : t - 1 + 1 = t := by omega
            rw [hid] at he
            exact le_trans he (Nat.mul_le_mul_left R hpref)
        have hlen : N - t < H * p t := hblock t N htN le_rfl htail
        have hpow : R ^ (N - t) ≤ R ^ (H * x) := by
          apply Nat.pow_le_pow_right hR
          exact le_trans (le_of_lt hlen) (Nat.mul_le_mul_left H htx)
        have hgrowth : p N ≤ p t * R ^ (N - t) := by
          have he := interval_growth p (s := t) (k := N - t) hstep (by omega)
          simpa [Nat.add_sub_of_le htN] using he
        exact le_trans hgrowth (Nat.mul_le_mul htx hpow)

end FiniteMonotoneBlocks

#print axioms FiniteMonotoneBlocks.last_le_cap
