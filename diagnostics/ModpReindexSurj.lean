/-!
# Generic modular full-rank certificates under finite coordinate reindexing

A packed finite-field right inverse over Fin N / Fin M is enough to
certify the original typed tensor tangent or border matrix, as long as
the two index equivalences preserve every integer matrix entry.
The proof uses the same nonzero-determinant argument already accepted
for the 7×9×9 finite tangent instance.
-/

namespace OMA.ModPrimeCertificate

theorem complex_surjective_of_reindexed_modular_right_inverse
    (p : ℕ) [Fact (Nat.Prime p)]
    {I J R C : Type*}
    [Fintype I] [Fintype J] [Fintype R] [Fintype C]
    [DecidableEq R]
    (er : I ≃ R) (ec : J ≃ C)
    (A : Matrix I J ℤ)
    (B : Matrix C R ℤ)
    (h : (A.submatrix er.symm ec.symm).map (Int.castRingHom (ZMod p)) *
      B.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let F : Matrix R C ℤ := A.submatrix er.symm ec.symm
  have hf : Function.Surjective (F.map (Int.castRingHom ℂ)).mulVec :=
    complex_surjective_of_mod_prime_right_inverse p F B h
  intro T
  obtain ⟨v,hv⟩ := hf (fun i => T (er.symm i))
  refine ⟨fun j => v (ec j), ?_⟩
  funext i
  have he := congrFun hv (er i)
  change (∑ j : C, ((A (er.symm (er i)) (ec.symm j) : ℤ) : ℂ) * v j) =
    T (er.symm (er i)) at he
  change (∑ j : J, ((A i j : ℤ) : ℂ) * v (ec j)) = T i
  have hec := ec.sum_comp
    (fun j : C => ((A i (ec.symm j) : ℤ) : ℂ) * v j)
  simp only [Equiv.symm_apply_apply] at hec
  rw [hec]
  simpa only [Equiv.symm_apply_apply] using he

#print axioms OMA.ModPrimeCertificate.complex_surjective_of_reindexed_modular_right_inverse

end OMA.ModPrimeCertificate
