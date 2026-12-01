import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

/-!
# Exact source generation of the squarefree odd prime support

Mathematical consequence of the unchanged Erdős 1052 H2 parent
balance.  Every supported odd prime distinct from 5 originates from
a divisor of 2^a+1 or 5^e+1, or has a strictly larger supported
predecessor p such that q | p+1.  In a finite support this proves
that ANY successor-closed set containing the source prime roots
must contain ALL of P.

This is a structural uniqueness result for each FIXED (a,e), not
a uniform upper bound on a, and does NOT solve the H2 task.

All three new declarations are proof CANDIDATES pending a pinned
Lean kernel and axiom audit.  No original theorem or axiom is changed.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

namespace ExactSupportGeneration

/-- Each supported odd prime must divide one of the two source
factors or have a predecessor in the successor product. -/
theorem support_prime_has_origin
    {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {q : ℕ} (hqP : q ∈ P) :
    q ∣ 2^a+1 ∨ q ∣ 1+5^e ∨
      ∃ p ∈ P, q ∣ p+1 := by
  have hqPrime : q.Prime := (hP q hqP).1
  have hqPprod : q ∣ ∏ p ∈ P, p :=
    Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP
  have hqRHS :
      q ∣ 2^(a+1)*5^e*∏ p ∈ P, p := by
    simpa only [mul_assoc] using
      hqPprod.mul_left (2^(a+1)*5^e)
  have hqLHS :
      q ∣ (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    rw [E]
    exact hqRHS
  rcases (hqPrime.dvd_mul).mp hqLHS with hqAB | hqSucc
  · rcases (hqPrime.dvd_mul).mp hqAB with hqA | hqB
    · exact Or.inl hqA
    · exact Or.inr (Or.inl hqB)
  · obtain ⟨p, hp, hqp⟩ :=
      (Prime.dvd_finsetProd_iff hqPrime.prime
        (fun p : ℕ => p+1)).mp hqSucc
    exact Or.inr (Or.inr ⟨p, hp, hqp⟩)

/-- Every odd prime successor q of an odd prime p is strictly
smaller than p. This makes successor chains well-founded. -/
theorem odd_prime_successor_lt
    {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hdiv : q ∣ p+1) : q < p := by
  have hpOdd : p % 2 = 1 :=
    Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hqOdd : q % 2 = 1 :=
    Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  obtain ⟨k, hk⟩ := hdiv
  have hkParity : (p+1)%2 = k%2 := by
    calc
      (p+1)%2 = (q*k)%2 :=
        congrArg (fun x : ℕ => x%2) hk
      _ = k%2 := by
        simp only [Nat.mul_mod, hqOdd, one_mul, Nat.mod_mod]
  have hkEven : k%2=0 := by omega
  have hkPositive : 0 < k := by
    by_contra h
    have hkZero : k=0 := by omega
    rw [hkZero] at hk
    omega
  have hk2 : 2 ≤ k := by omega
  have hmul : q*2 ≤ q*k := Nat.mul_le_mul_left q hk2
  have hqPos : 2 ≤ q := hq.two_le
  omega

/-- Any candidate support set S that contains all original
prime sources and is closed under prime successors for members
of P must contain every member of P. Thus the least such closure
IS the support of a genuine unitary-perfect number. -/
theorem support_in_every_source_successor_closed_set
    {a e : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    (hSource : ∀ q ∈ P,
      (q ∣ 2^a+1 ∨ q ∣ 1+5^e) → q ∈ S)
    (hClosed : ∀ p ∈ P, p ∈ S →
      ∀ q ∈ P, q ∣ p+1 → q ∈ S) :
    P ⊆ S := by
  intro q hqP
  by_contra hqNotS
  have hDiff : (P \ S).Nonempty :=
    ⟨q, Finset.mem_sdiff.mpr ⟨hqP, hqNotS⟩⟩
  let m := (P \ S).max' hDiff
  have hmDiff : m ∈ P \ S :=
    Finset.max'_mem _ hDiff
  have hmP : m ∈ P := (Finset.mem_sdiff.mp hmDiff).1
  have hmNotS : m ∉ S := (Finset.mem_sdiff.mp hmDiff).2
  rcases support_prime_has_origin hP E hmP with hA | hB | ⟨p, hpP, hmp⟩
  · exact hmNotS (hSource m hmP (Or.inl hA))
  · exact hmNotS (hSource m hmP (Or.inr hB))
  · have hlt : m < p :=
      odd_prime_successor_lt (hP p hpP).1 (hP p hpP).2
        (hP m hmP).1 (hP m hmP).2 hmp
    by_cases hpS : p ∈ S
    · exact hmNotS (hClosed p hpP hpS m hmP hmp)
    · have hpDiff : p ∈ P \ S :=
        Finset.mem_sdiff.mpr ⟨hpP, hpS⟩
      have hmax : p ≤ m :=
        Finset.le_max' _ p hpDiff
      omega


/-- A root-incompatible supported q does not disappear when a finite
truncation is taken. If it has no supported predecessor at or below
the cutoff B, its required predecessor must lie STRICTLY ABOVE B.

This is precisely the missing boundary condition in naive bounded
source-root integer optimizations. The lemma is unconditional in B,
and uses only the exact ancestor balance and prime divisibility. -/
theorem non_source_prime_requires_external_parent
    {a e B : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*∏ p ∈ P, p)
    {q : ℕ} (hqP : q ∈ P)
    (hNoTwoSource : ¬ q ∣ 2^a+1)
    (hNoFiveSource : ¬ q ∣ 1+5^e)
    (hNoSmallParent : ∀ p ∈ P, p ≤ B → ¬ q ∣ p+1) :
    ∃ p ∈ P, B < p ∧ q ∣ p+1 := by
  rcases support_prime_has_origin hP E hqP with
    hTwo | hFive | ⟨p,hp,hqp⟩
  · exact False.elim (hNoTwoSource hTwo)
  · exact False.elim (hNoFiveSource hFive)
  · refine ⟨p,hp,?_,hqp⟩
    by_contra h
    exact (hNoSmallParent p hp (by omega)) hqp

#print axioms non_source_prime_requires_external_parent

#print axioms support_prime_has_origin
#print axioms odd_prime_successor_lt
#print axioms support_in_every_source_successor_closed_set

end ExactSupportGeneration
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
