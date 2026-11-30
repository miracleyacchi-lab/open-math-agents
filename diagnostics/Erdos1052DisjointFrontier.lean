import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace DisjointFrontier

/-- Two distinct support vertices cannot have a shared ordinary prime child. -/
theorem disjoint_children {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P,p)
    {p r : ℕ} (hp : p ∈ P) (hr : r ∈ P) (hne : r ≠ p) :
    Disjoint (P.filter (fun q => q ≠ 2 ∧ q ≠ 5 ∧ q ∣ p+1))
             (P.filter (fun q => q ≠ 2 ∧ q ≠ 5 ∧ q ∣ r+1)) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro q hq1 hq2
  obtain ⟨hq, hq2', hq5, hqp⟩ := Finset.mem_filter.mp hq1
  have hqr := (Finset.mem_filter.mp hq2).2.2.2
  have hrs : r ∈ P.erase p := Finset.mem_erase.mpr ⟨hne, hr⟩
  have hsq : q^2 ∣ ∏ t ∈ P, (t+1) := by
    rw [← Finset.mul_prod_erase P (fun t : ℕ => t+1) hp, pow_two]
    exact mul_dvd_mul hqp (hqr.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hrs))
  have E' : (∏ t ∈ P, (t+1))*((2^a+1)*(1+5^e)) = 2^(a+1)*5^e*∏ p ∈ P,p := by
    rw [mul_comm]
    exact E
  exact (FiveSupport.simple_prime hP (hP q hq) hq2' hq5 E'
    (hqp.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hp))).2 hsq

/-- Disjoint child blocks consume disjoint baseline weights. -/
theorem disjoint_block_weights (s t : Finset ℕ) (w : ℕ → ℚ)
    (h : Disjoint s t) :
    (∏ q ∈ s ∪ t, w q) = (∏ q ∈ s, w q) * (∏ q ∈ t, w q) := by
  classical
  exact Finset.prod_union h

/-- The gain factors of disjoint blocks multiply, not add. -/
theorem two_block_gain {A B X Y g h : ℚ}
    (hA : 0 ≤ A) (hg : 0 ≤ g) (hY : 0 ≤ Y)
    (hx : X ≤ A*g) (hy : Y ≤ B*h) : X*Y ≤ (A*B)*(g*h) := by
  calc
    X*Y ≤ (A*g)*(B*h) := mul_le_mul hx hy hY (mul_nonneg hA hg)
    _ = (A*B)*(g*h) := by ring

#print axioms disjoint_children
#print axioms disjoint_block_weights
#print axioms two_block_gain
end DisjointFrontier
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
