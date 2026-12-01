import EndpointGcdBlock
import EndpointRemainderBounds
import FiniteMonotoneBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Explicit, finite bounds for prime chains with a positive endpoint defect.

This is a coarser kernel-checked replacement for the paper's sharper
valuation-budget recursion. The gcd-state cap is `D * R!`.
-/

namespace ExplicitEndpointBound

def globalCap (H R D b : ℕ) : ℕ :=
  FiniteMonotoneBlocks.cap H R (max b (R * R)) (D * R.factorial)

def endpointCap (b D E : ℕ) : ℕ := globalCap (D + E) (2 * D + E) D b

/-- Bounded positive endpoint remainders give a completely explicit bound
on every label and on the total number of edges. -/
theorem bounded_remainder_global_bound (p A m r : ℕ → ℕ) {N C D H R : ℕ}
    (hD : 0 < D) (hR : 2 ≤ R)
    (hprime : ∀ i ≤ N, (p i).Prime)
    (hm : ∀ i < N, 2 ≤ m i ∧ m i ≤ R)
    (hpstep : ∀ i < N, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i < N, A (i + 1) = m i * A i)
    (hr : ∀ i ≤ N, 1 ≤ r i ∧ r i ≤ H)
    (hrstep : ∀ i < N, r (i + 1) + D = m i * r i)
    (hidentity : ∀ i ≤ N, D * p i = C * A i + r i) :
    (∀ i ≤ N, p i ≤ globalCap H R D (p 0)) ∧
    N ≤ globalCap H R D (p 0) := by
  let Q := D * R.factorial
  let b := max (p 0) (R * R)
  let h : ℕ → ℕ := fun i => Nat.gcd (A i) Q
  have hRpos : 0 < R := by omega
  have hQpos : 0 < Q := Nat.mul_pos hD (Nat.factorial_pos R)
  have hinc : ∀ i < N, p i < p (i + 1) := by
    intro i hi
    have hp2 := (hprime i (by omega)).two_le
    have hprod := Nat.mul_le_mul_right (p i) (hm i hi).1
    have he := hpstep i hi
    omega
  have hpmono := FiniteMonotoneBlocks.prefix_mono p
    (fun i hi => le_of_lt (hinc i hi))
  have hgrowth : ∀ i < N, p (i + 1) ≤ R * p i := by
    intro i hi
    have hprod := Nat.mul_le_mul_right (p i) (hm i hi).2
    have he := hpstep i hi
    omega
  have hhstep : ∀ i < N, h i ≤ h (i + 1) := by
    intro i hi
    apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hQpos)
    dsimp [h]
    rw [hAstep i hi]
    exact Nat.gcd_dvd_gcd_mul_left_left (A i) Q (m i)
  have hhmono := FiniteMonotoneBlocks.prefix_mono h hhstep
  have hlast : p N ≤ globalCap H R D (p 0) := by
    by_cases hsmall : p N ≤ R
    · have hRR : R ≤ R * R := Nat.le_mul_of_pos_left R hRpos
      have hb : R * R ≤ b := le_max_right _ _
      have hcap := FiniteMonotoneBlocks.base_le_cap H R b Q hRpos
      exact le_trans hsmall (le_trans hRR (le_trans hb hcap))
    · have hex : ∃ s, s ≤ N ∧ R < p s := ⟨N, le_rfl, by omega⟩
      let s := Nat.find hex
      have hsN : s ≤ N := (Nat.find_spec hex).1
      have hslarge : R < p s := (Nat.find_spec hex).2
      have hsbound : p s ≤ b := by
        by_cases hs0 : s = 0
        · simp [hs0, b]
        · have hspos : 0 < s := by omega
          have hmin : ¬ (s - 1 ≤ N ∧ R < p (s - 1)) :=
            Nat.find_min hex (by omega)
          have hprev : p (s - 1) ≤ R := by omega
          have he := hgrowth (s - 1) (by omega)
          have hid : s - 1 + 1 = s := by omega
          rw [hid] at he
          exact le_trans he (le_trans (Nat.mul_le_mul_left R hprev) (le_max_right _ _))
      have hsuffixlarge : ∀ i ≤ N - s, R < p (s + i) := by
        intro i hi
        exact lt_of_lt_of_le hslarge (hpmono s (s + i) (by omega) (by omega))
      have hsuffix : p (s + (N - s)) ≤ FiniteMonotoneBlocks.cap H R b Q := by
        apply FiniteMonotoneBlocks.last_le_cap
          (fun i => p (s + i)) (fun i => h (s + i)) hRpos
        · exact hsbound
        · intro i hi
          simpa [Nat.add_assoc] using hgrowth (s + i) (by omega)
        · intro i j hij hj
          exact hhmono (s + i) (s + j) (by omega) (by omega)
        · intro i hi
          have hp := Nat.gcd_pos_of_pos_right (A (s + i)) hQpos
          exact hp
        · intro i hi
          exact Nat.gcd_le_right (A (s + i)) hQpos
        · intro u v huv hv hconst
          have hblock := EndpointGcdBlock.stable_gcd_block_length
            (fun i => p (s + u + i)) (fun i => A (s + u + i))
            (fun i => m (s + u + i)) (fun i => r (s + u + i))
            (N := v - u) (C := C) (D := D) (H := H) (R := R) hD
            (by intro i hi; exact hprime (s + u + i) (by omega))
            (by intro i hi; simpa [Nat.add_assoc] using hsuffixlarge (u + i) (by omega))
            (by intro i hi; exact hm (s + u + i) (by omega))
            (by intro i hi; simpa [Nat.add_assoc] using hpstep (s + u + i) (by omega))
            (by intro i hi; simpa [Nat.add_assoc] using hAstep (s + u + i) (by omega))
            (by intro i hi; exact hr (s + u + i) (by omega))
            (by intro i hi; simpa [Nat.add_assoc] using hrstep (s + u + i) (by omega))
            (by intro i hi; exact hidentity (s + u + i) (by omega))
            (by
              intro i hi
              have he := hconst (u + i) (by omega) (by omega)
              simpa [h, Q, Nat.add_assoc] using he)
          simpa using hblock
      simpa only [Nat.add_sub_of_le hsN, globalCap, b, Q] using hsuffix
  have hindex : ∀ i ≤ N, i ≤ p i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have he := hinc i (by omega)
        omega
  refine ⟨?_, le_trans (hindex N le_rfl) hlast⟩
  intro i hi
  exact le_trans (hpmono i N hi le_rfl) hlast

/-- Main endpoint theorem. The explicit bound depends only on p₀, D, E.
It does not assume any smooth support, bound on multiplier size, or
coprimality of C and D. The empty chain is included. -/
theorem explicit_endpoint_bound (p A m : ℕ → ℕ) {N C D E : ℕ}
    (hD : 0 < D) (hE : 0 < E)
    (hprime : ∀ i ≤ N, (p i).Prime)
    (hm : ∀ i < N, 2 ≤ m i)
    (hpstep : ∀ i < N, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i < N, A (i + 1) = m i * A i)
    (hendpoint : D * p N = C * A N + E) :
    (∀ i ≤ N, p i ≤ endpointCap (p 0) D E) ∧
    N ≤ endpointCap (p 0) D E ∧
    (∀ i < N, m i ≤ 2 * D + E) := by
  obtain ⟨hprefix, hmult⟩ := EndpointRemainderBounds.endpoint_natural_bounds
    p A m hD hE hm hpstep hAstep hendpoint
  let r : ℕ → ℕ := fun i => D * p i - C * A i
  have hidentity : ∀ i ≤ N, D * p i = C * A i + r i := by
    intro i hi
    have hb := hprefix i hi
    dsimp [r]
    omega
  have hr : ∀ i ≤ N, 1 ≤ r i ∧ r i ≤ D + E := by
    intro i hi
    have hb := hprefix i hi
    dsimp [r]
    constructor <;> omega
  have hrstep : ∀ i < N, r (i + 1) + D = m i * r i := by
    intro i hi
    have he : C * (m i * A i) + (r (i + 1) + D) =
        C * (m i * A i) + m i * r i := by
      calc
        C * (m i * A i) + (r (i + 1) + D) = D * (p (i + 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one, hidentity (i + 1) (by omega), hAstep i hi]
          ring
        _ = D * (m i * p i) := congrArg (fun x => D * x) (hpstep i hi)
        _ = m i * (D * p i) := by ring
        _ = m i * (C * A i + r i) := by rw [hidentity i (by omega)]
        _ = C * (m i * A i) + m i * r i := by ring
    exact Nat.add_left_cancel he
  obtain ⟨hlabels, hlength⟩ := bounded_remainder_global_bound p A m r
    (C := C) (D := D) (H := D + E) (R := 2 * D + E) hD (by omega)
    hprime (fun i hi => ⟨hm i hi, hmult i hi⟩) hpstep hAstep hr hrstep hidentity
  exact ⟨hlabels, hlength, hmult⟩

/-- An infinite prime ray cannot have positive bounded integer remainders
of one fixed intercept. This is the discrete obstruction used by the
paper's irrationality proof; it does not assert an analytic limit theorem. -/
theorem no_infinite_bounded_remainders (p A m r : ℕ → ℕ) {C D H : ℕ}
    (hD : 0 < D)
    (hprime : ∀ i, (p i).Prime)
    (hm : ∀ i, 2 ≤ m i)
    (hpstep : ∀ i, p (i + 1) + 1 = m i * p i)
    (hAstep : ∀ i, A (i + 1) = m i * A i)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ H)
    (hrstep : ∀ i, r (i + 1) + D = m i * r i)
    (hidentity : ∀ i, D * p i = C * A i + r i) : False := by
  have hH : 1 ≤ H := le_trans (hr 0).1 (hr 0).2
  have hmult : ∀ i, m i ≤ D + H := by
    intro i
    have hprod : m i ≤ m i * r i := by
      simpa using Nat.mul_le_mul_left (m i) (hr i).1
    have hnext := (hr (i + 1)).2
    have he := hrstep i
    omega
  let B := globalCap H (D + H) D (p 0)
  have hbound := (bounded_remainder_global_bound p A m r
    (N := B + 1) (C := C) (D := D) (H := H) (R := D + H)
    hD (by omega) (fun i _ => hprime i) (fun i _ => ⟨hm i, hmult i⟩)
    (fun i _ => hpstep i) (fun i _ => hAstep i) (fun i _ => hr i)
    (fun i _ => hrstep i) (fun i _ => hidentity i)).2
  omega

end ExplicitEndpointBound

#print axioms ExplicitEndpointBound.bounded_remainder_global_bound
#print axioms ExplicitEndpointBound.explicit_endpoint_bound
#print axioms ExplicitEndpointBound.no_infinite_bounded_remainders
