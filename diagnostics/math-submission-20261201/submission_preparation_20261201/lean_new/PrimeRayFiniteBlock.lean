import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
Finite blocks of prime rays with smooth multipliers and free remainders.

The main bound is `n < H * p 0`, stronger than the paper's
`n < H * (p 0 + 1)`.  The proof uses the paired state
`(z i, p i % p 0)` and finite injectivity; it does not use limits,
an eventual-periodicity argument, or an infinite-path principle.
-/

namespace PrimeRayFiniteBlock

/-- Backward uniqueness propagates a collision to the initial state. -/
theorem backtrack_collision {α : Type*} (f : ℕ → α) {N i j : ℕ}
    (hback : ∀ u v, u < N → v < N → f (u + 1) = f (v + 1) → f u = f v)
    (hij : i ≤ j) (hj : j ≤ N) (heq : f i = f j) :
    f 0 = f (j - i) := by
  induction i generalizing j with
  | zero => simpa using heq
  | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
          have hprev : f i = f j :=
            hback i j (by omega) (by omega) heq
          simpa using ih (by omega) (by omega) hprev

/-- A finite path with backward uniqueness and no positive return to its
initial state has no collisions at all. -/
theorem no_collision {α : Type*} (f : ℕ → α) {N i j : ℕ}
    (hback : ∀ u v, u < N → v < N → f (u + 1) = f (v + 1) → f u = f v)
    (hstart : ∀ k, 0 < k → k ≤ N → f 0 ≠ f k)
    (hi : i ≤ N) (hj : j ≤ N) (heq : f i = f j) : i = j := by
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact False.elim <| hstart (j - i) (by omega) (by omega)
      (backtrack_collision f hback (by omega) hj heq)
  · exact he
  · exact False.elim <| hstart (i - j) (by omega) (by omega)
      (backtrack_collision f hback (by omega) hi heq.symm)

/-- The corresponding path-length bound in a finite type. -/
theorem finite_state_length {α : Type*} [Fintype α] (f : ℕ → α) {N : ℕ}
    (hback : ∀ u v, u < N → v < N → f (u + 1) = f (v + 1) → f u = f v)
    (hstart : ∀ k, 0 < k → k ≤ N → f 0 ≠ f k) : N < Fintype.card α := by
  let g : Fin (N + 1) → α := fun i => f i
  have hg : Function.Injective g := by
    intro i j heq
    apply Fin.ext
    exact no_collision f hback hstart (by omega) (by omega) heq
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin] at hcard
  omega

/-- Cross-coprimality makes a product decomposition unique.  The smooth/free
support formulation below derives these coprimality hypotheses. -/
theorem cross_coprime_factorization_unique {m₁ m₂ z₁ z₂ : ℕ}
    (hz₁ : 0 < z₁)
    (h12 : Nat.Coprime z₁ m₂) (h21 : Nat.Coprime z₂ m₁)
    (heq : m₁ * z₁ = m₂ * z₂) : z₁ = z₂ ∧ m₁ = m₂ := by
  have hd12 : z₁ ∣ m₂ * z₂ := by
    rw [← heq]
    exact ⟨m₁, by ring⟩
  have hd21 : z₂ ∣ m₁ * z₁ := by
    rw [heq]
    exact ⟨m₂, by ring⟩
  have hz : z₁ = z₂ := Nat.dvd_antisymm
    (h12.dvd_of_dvd_mul_left hd12) (h21.dvd_of_dvd_mul_left hd21)
  refine ⟨hz, ?_⟩
  rw [← hz] at heq
  exact mul_right_cancel₀ (Nat.ne_of_gt hz₁) heq

/-- Smoothness and freeness imply coprimality.  The support need not be
specified as a set of primes: only prime divisors are used. -/
theorem coprime_of_smooth_free (S : Finset ℕ) {m z : ℕ}
    (hsmooth : ∀ q, q.Prime → q ∣ m → q ∈ S)
    (hfree : ∀ q ∈ S, ¬ q ∣ z) : Nat.Coprime z m := by
  apply Nat.coprime_of_dvd
  intro q hq hqz hqm
  exact hfree q (hsmooth q hq hqm) hqz

/-- Every positive index of a strictly increasing finite chain exceeds its
initial value. -/
theorem initial_lt (p : ℕ → ℕ) {N k : ℕ}
    (hstep : ∀ i < N, p i < p (i + 1))
    (hk0 : 0 < k) (hk : k ≤ N) : p 0 < p k := by
  have hweak : ∀ j, j ≤ N → p 0 ≤ p j := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
        intro hj
        exact le_trans (ih (by omega)) (le_of_lt (hstep j (by omega)))
  cases k with
  | zero => omega
  | succ k =>
      exact lt_of_le_of_lt (hweak k (by omega)) (hstep k (by omega))

/-- Finite block theorem in its cross-coprimality form. The offset d is
independent of the state cap H and is allowed to be zero. -/
theorem prime_block_length_of_coprime (p z m : ℕ → ℕ) {N H d : ℕ}
    (hprime : ∀ i ≤ N, (p i).Prime)
    (hm : ∀ i < N, 2 ≤ m i)
    (hpstep : ∀ i < N, p (i + 1) + 1 = m i * p i)
    (hz : ∀ i ≤ N, 1 ≤ z i ∧ z i ≤ H)
    (hzstep : ∀ i < N, z (i + 1) + d = m i * z i)
    (hcross : ∀ i j, i < N → j < N → Nat.Coprime (z i) (m j))
    (hmodcop : ∀ i < N, Nat.Coprime (p 0) (m i)) : N < H * p 0 := by
  have hp0prime : (p 0).Prime := hprime 0 (by omega)
  have hp0pos : 0 < p 0 := hp0prime.pos
  have hinc : ∀ i < N, p i < p (i + 1) := by
    intro i hi
    have hp2 : 2 ≤ p i := (hprime i (by omega)).two_le
    have hmul : 2 * p i ≤ m i * p i := Nat.mul_le_mul_right (p i) (hm i hi)
    have he := hpstep i hi
    omega
  let state : ℕ → ℕ × ℕ := fun i => (z i, p i % p 0)
  have hback : ∀ i j, i < N → j < N →
      state (i + 1) = state (j + 1) → state i = state j := by
    intro i j hi hj heq
    have hznext : z (i + 1) = z (j + 1) := congrArg Prod.fst heq
    have hpnext : p (i + 1) % p 0 = p (j + 1) % p 0 := congrArg Prod.snd heq
    have hprod : m i * z i = m j * z j := by
      rw [← hzstep i hi, ← hzstep j hj, hznext]
    obtain ⟨hzprev, hmprev⟩ := cross_coprime_factorization_unique
      (by have := (hz i (by omega)).1; omega)
      (hcross i j hi hj) (hcross j i hj hi) hprod
    have hnext : Nat.ModEq (p 0) (p (i + 1)) (p (j + 1)) := hpnext
    have hmul : Nat.ModEq (p 0) (m i * p i) (m i * p j) := by
      rw [← hpstep i hi, hmprev, ← hpstep j hj]
      exact hnext.add_right 1
    have hprev : Nat.ModEq (p 0) (p i) (p j) :=
      Nat.ModEq.cancel_left_of_coprime (hmodcop i hi) hmul
    exact Prod.ext hzprev hprev
  have hstart : ∀ k, 0 < k → k ≤ N → state 0 ≠ state k := by
    intro k hk0 hk heq
    have hres : p 0 % p 0 = p k % p 0 := congrArg Prod.snd heq
    have hdvd : p 0 ∣ p k := Nat.dvd_of_mod_eq_zero (by simpa using hres.symm)
    have hpEq : p 0 = p k :=
      (Nat.prime_dvd_prime_iff_eq hp0prime (hprime k hk)).mp hdvd
    have hlt := initial_lt p hinc hk0 hk
    omega
  let g : Fin (N + 1) → Fin H × Fin (p 0) := fun i =>
    (⟨z i - 1, by have hzi := hz i (by omega); omega⟩,
     ⟨p i % p 0, Nat.mod_lt _ hp0pos⟩)
  have hg : Function.Injective g := by
    intro i j heq
    have hfirst : z i - 1 = z j - 1 :=
      congrArg (fun q : Fin H × Fin (p 0) => (q.1 : ℕ)) heq
    have hsecond : p i % p 0 = p j % p 0 :=
      congrArg (fun q : Fin H × Fin (p 0) => (q.2 : ℕ)) heq
    have hzEq : z i = z j := by
      have hi := (hz i (by omega)).1
      have hj := (hz j (by omega)).1
      omega
    apply Fin.ext
    exact no_collision state hback hstart (by omega) (by omega)
      (Prod.ext hzEq hsecond)
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  omega

/-- Main smooth/free formulation. Each multiplier is supported on S, each
remainder is S-free and lies in 1..H, and the initial prime is outside S. -/
theorem prime_block_length (S : Finset ℕ) (p z m : ℕ → ℕ) {N H d : ℕ}
    (hprime : ∀ i ≤ N, (p i).Prime)
    (hm : ∀ i < N, 2 ≤ m i)
    (hpstep : ∀ i < N, p (i + 1) + 1 = m i * p i)
    (hz : ∀ i ≤ N, 1 ≤ z i ∧ z i ≤ H)
    (hzstep : ∀ i < N, z (i + 1) + d = m i * z i)
    (hsmooth : ∀ i < N, ∀ q, q.Prime → q ∣ m i → q ∈ S)
    (hfree : ∀ i ≤ N, ∀ q ∈ S, ¬ q ∣ z i)
    (hpoutside : p 0 ∉ S) : N < H * p 0 := by
  apply prime_block_length_of_coprime p z m hprime hm hpstep hz hzstep
  · intro i j hi hj
    exact coprime_of_smooth_free S (hsmooth j hj) (hfree i (by omega))
  · intro i hi
    apply (hprime 0 (by omega)).coprime_iff_not_dvd.mpr
    intro hd
    exact hpoutside (hsmooth i hi (p 0) (hprime 0 (by omega)) hd)

end PrimeRayFiniteBlock

#print axioms PrimeRayFiniteBlock.backtrack_collision
#print axioms PrimeRayFiniteBlock.cross_coprime_factorization_unique
#print axioms PrimeRayFiniteBlock.prime_block_length_of_coprime
#print axioms PrimeRayFiniteBlock.prime_block_length
