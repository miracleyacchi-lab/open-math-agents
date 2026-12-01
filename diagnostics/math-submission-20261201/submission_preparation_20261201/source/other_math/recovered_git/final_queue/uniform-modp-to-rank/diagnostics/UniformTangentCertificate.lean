/-!
# Generic exact finite-field certificate to Friedland generic rank

A modular right inverse for the *literal* tangent Jacobian of integer
rank-one factor vectors suffices to prove the bounded integer-grid
witness and, at the critical rank, the original IsGenericRank statement.

No numerical floating-point calculation, finite-dimension restriction,
unproved axiom, or weakened target is used. This file must be compiled
after the pinned parent R1 and the verified generic mod-prime bridge.
-/

namespace OMA.UniformTangentCertificate

private abbrev Rows (a b c : ℕ) := Fin a × Fin b × Fin c
private abbrev Cols (a b c r : ℕ) :=
  Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

/-- Derivative matrix of the rank-r three-factor tensor-sum map. -/
def tangent {a b c r : ℕ}
    (x : Fin r → Fin a → ℤ)
    (y : Fin r → Fin b → ℤ)
    (z : Fin r → Fin c → ℤ) :
    Matrix (Rows a b c) (Cols a b c r) ℤ
  | (i,j,k),(t,.inl ii) =>
      if ii = i then y t j * z t k else 0
  | (i,j,k),(t,.inr (.inl jj)) =>
      if jj = j then x t i * z t k else 0
  | (i,j,k),(t,.inr (.inr kk)) =>
      if kk = k then x t i * y t j else 0

/-- A full modular tangent certificate implies a bounded integral-grid
witness for the EXACT same dimensions a,b,c and number r of summands. -/
theorem bounded_of_modular_right_inverse
    (p : ℕ) [Fact (Nat.Prime p)]
    {a b c r : ℕ}
    (x : Fin r → Fin a → ℤ)
    (y : Fin r → Fin b → ℤ)
    (z : Fin r → Fin c → ℤ)
    (B : Matrix (Cols a b c r) (Rows a b c) ℤ)
    (h : (tangent x y z).map (Int.castRingHom (ZMod p)) *
      B.map (Int.castRingHom (ZMod p)) = 1) :
    ∃ X : Fin r → Fin a → Fin (2*(a*b*c)+1),
    ∃ Y : Fin r → Fin b → Fin (2*(a*b*c)+1),
    ∃ Z : Fin r → Fin c → Fin (2*(a*b*c)+1),
      ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ U : Fin r → Fin a → ℂ,
        ∃ V : Fin r → Fin b → ℂ,
        ∃ W : Fin r → Fin c → ℂ,
          ∀ i j k,
            T i j k = ∑ t,
              (U t i * (((Y t j).val : ℂ) * ((Z t k).val : ℂ)) +
               ((X t i).val : ℂ) * (V t j * ((Z t k).val : ℂ)) +
               ((X t i).val : ℂ) * (((Y t j).val : ℂ) * W t k)) := by
  classical
  have honto : Function.Surjective
      ((tangent x y z).map (Int.castRingHom ℂ)).mulVec :=
    OMA.ModPrimeCertificate.complex_surjective_of_mod_prime_right_inverse
      p (tangent x y z) B h
  apply CriticalReduction.bounded_of_witness
  refine ⟨(fun t i => (x t i : ℂ)),
    (fun t j => (y t j : ℂ)),
    (fun t k => (z t k : ℂ)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := honto (fun (i,j,k) => T i j k)
  refine ⟨(fun t i => q (t,.inl i)),
    (fun t j => q (t,.inr (.inl j))),
    (fun t k => q (t,.inr (.inr k))), ?_⟩
  intro i j k
  refine (congrFun hq (i,j,k)).symm.trans ?_
  change (∑ col : Cols a b c r,
      (((tangent x y z (i,j,k) col : ℤ) : ℂ) * q col)) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro t _
  simp [tangent, apply_ite, Finset.sum_ite_eq',
    mul_comm, mul_left_comm, mul_assoc, add_assoc]
  ring

/-- At the predicted rank, a prime-field right inverse proves
the original FormalConjectures generic-rank proposition itself. -/
theorem generic_rank_of_modular_right_inverse
    (p : ℕ) [Fact (Nat.Prime p)]
    (a b c r : ℕ)
    (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hr : r = a*b*c ⌈/⌉ (a+b+c-2))
    (x : Fin r → Fin a → ℤ)
    (y : Fin r → Fin b → ℤ)
    (z : Fin r → Fin c → ℤ)
    (B : Matrix (Cols a b c r) (Rows a b c) ℤ)
    (h : (tangent x y z).map (Int.castRingHom (ZMod p)) *
      B.map (Int.castRingHom (ZMod p)) = 1) :
    Arxiv.«0805.3777».IsGenericRank [a,b,c] r := by
  subst r
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    a b c ha hab hbc (bounded_of_modular_right_inverse p x y z B h)

/-- The full inverse matrix need not be materialized: finite-field
surjectivity alone suffices. This is essential for structured quotient
and block-elimination certificates in large tensor formats. -/
theorem bounded_of_modular_surjectivity
    (p : ℕ) [Fact (Nat.Prime p)]
    {a b c r : ℕ}
    (x : Fin r → Fin a → ℤ)
    (y : Fin r → Fin b → ℤ)
    (z : Fin r → Fin c → ℤ)
    (hs : Function.Surjective
      ((tangent x y z).map (Int.castRingHom (ZMod p))).mulVec) :
    ∃ X : Fin r → Fin a → Fin (2*(a*b*c)+1),
    ∃ Y : Fin r → Fin b → Fin (2*(a*b*c)+1),
    ∃ Z : Fin r → Fin c → Fin (2*(a*b*c)+1),
      ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ U : Fin r → Fin a → ℂ,
        ∃ V : Fin r → Fin b → ℂ,
        ∃ W : Fin r → Fin c → ℂ,
          ∀ i j k,
            T i j k = ∑ t,
              (U t i * (((Y t j).val : ℂ) * ((Z t k).val : ℂ)) +
               ((X t i).val : ℂ) * (V t j * ((Z t k).val : ℂ)) +
               ((X t i).val : ℂ) * (((Y t j).val : ℂ) * W t k)) := by
  classical
  letI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  obtain ⟨B, hB⟩ :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  let BI : Matrix (Cols a b c r) (Rows a b c) ℤ :=
    fun j i => ((B j i).val : ℤ)
  have hcast : BI.map (Int.castRingHom (ZMod p)) = B := by
    ext j i
    change (((B j i).val : ℤ) : ZMod p) = B j i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact bounded_of_modular_right_inverse p x y z BI
    (by rw [hcast]; exact hB)

/-- A surjective modular tangent action is a complete generic-rank
certificate at the expected dimension-count rank, even when its proof
uses block elimination instead of a literal dense right inverse. -/
theorem generic_rank_of_modular_surjectivity
    (p : ℕ) [Fact (Nat.Prime p)]
    (a b c r : ℕ)
    (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hr : r = a*b*c ⌈/⌉ (a+b+c-2))
    (x : Fin r → Fin a → ℤ)
    (y : Fin r → Fin b → ℤ)
    (z : Fin r → Fin c → ℤ)
    (hs : Function.Surjective
      ((tangent x y z).map (Int.castRingHom (ZMod p))).mulVec) :
    Arxiv.«0805.3777».IsGenericRank [a,b,c] r := by
  subst r
  exact OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1.generic_of_bounded
    a b c ha hab hbc (bounded_of_modular_surjectivity p x y z hs)

#print axioms OMA.UniformTangentCertificate.bounded_of_modular_surjectivity
#print axioms OMA.UniformTangentCertificate.generic_rank_of_modular_surjectivity

#print axioms OMA.UniformTangentCertificate.bounded_of_modular_right_inverse
#print axioms OMA.UniformTangentCertificate.generic_rank_of_modular_right_inverse

end OMA.UniformTangentCertificate
