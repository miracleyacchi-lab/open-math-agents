import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace RootSourceAudit

/-- A simple ordinary prime cannot divide both the two-component and a successor. -/
theorem two_root_owner_collision {a e q p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (hp : p ∈ P) (hroot : q ∣ 2^a+1) (hchild : q ∣ p+1) : False := by
  have hd := hchild.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)
  have hsq : q^2 ∣ (2^a+1)*(1+5^e)*(∏ p ∈ P,(p+1)) := by
    rw [pow_two, mul_assoc]
    exact mul_dvd_mul hroot (hd.mul_left _)
  exact (FiveSupport.simple_prime hP hq hq2 hq5
    (by simpa only [mul_one] using E : _ * 1 = _)
    ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hsq)).2 hsq

/-- For odd e, a two-component root cannot have a bad ordinary successor. -/
theorem two_root_bad_successor {a e r s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (he : Odd e) (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hs : s.Prime) (hs2 : s ≠ 2) (hs5 : s ≠ 5) (hsm : s % 3 = 2)
    (hroot : r ∣ 2^a+1) (hchild : s ∣ r+1) : False := by
  have hrP := (FiveSupport.simple_prime hP hr hr2 hr5
    (G := (1+5^e)*(∏ p ∈ P,(p+1)))
    (by simpa only [mul_assoc] using E) hroot).1
  have hd := hchild.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hrP)
  have hsP := (FiveSupport.simple_prime hP hs hs2 hs5
    (G := (2^a+1)*(1+5^e))
    (by simpa only [mul_comm, mul_left_comm, mul_assoc] using E) hd).1
  exact FiveSupport.no_bad_simple_odd hP E he hsP hsm

/-- Odd multiples of a two-component seed inherit the root divisor. -/
theorem two_root_seed_lifts {d t r : ℕ} (ht : Odd t)
    (hr : r ∣ 2^d+1) : r ∣ 2^(d*t)+1 := by
  apply hr.trans
  simpa only [one_pow, pow_mul] using ht.nat_add_dvd_pow_add_pow (2^d : ℕ) 1

#print axioms two_root_owner_collision
#print axioms two_root_bad_successor
#print axioms two_root_seed_lifts
end RootSourceAudit
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
