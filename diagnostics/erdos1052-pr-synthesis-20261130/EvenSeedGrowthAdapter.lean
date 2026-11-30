import EvenSeedGrowth
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1

/-!
Adapter draft for PR #107047 H1.

The independent numerical theorem and exact-balance theorem are in
`EvenSeedGrowth.lean`. This adapter additionally needs the generated
`OMAReductions` tree from the official checker. Its acceptance must therefore
be checked separately; compiling the standalone file does not certify this
adapter or the registered target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1

theorem even_five_growth_H1 : H1 := by
  intro n h perf simple eh hh
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({5} : Finset ℕ))
  obtain ⟨primes, nfive, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup perf simple
  have powers : (5 : ℕ)^(2*h) = 25^h := by
    rw [pow_mul]
    rfl
  have E : (2^(padicValNat 2 n)+1)*(25^h+1)*(∏ p ∈ P, (p+1)) =
      2^(padicValNat 2 n+1)*5^(2*h)*∏ p ∈ P, p := by
    simpa only [eh, powers, Nat.add_comm] using balance
  have growth := Erdos1052Research.even_seed_growth_from_balance hh
    (fun p hp => (primes p hp).1) E
  simpa only [Erdos1052Research.nonterminalFiveRoots,
    Erdos1052Research.HasOrdinarySuccessor] using growth

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1
