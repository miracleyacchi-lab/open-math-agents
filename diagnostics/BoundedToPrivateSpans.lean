/-!
Generic conversion of a finite-grid integer witness into precisely the
private complex Spans predicate used by the upstream six-slice growth lemma.
No rank, format, or coefficient restriction is added.
This diagnostic must be appended AFTER the published R1.H2.R2.lean.
-/
namespace SixSliceTensor

theorem spans_of_bounded_witness {a b c r D : ℕ}
    (h :
      ∃ x : Fin r → Fin a → Fin D,
      ∃ y : Fin r → Fin b → Fin D,
      ∃ z : Fin r → Fin c → Fin D,
        ∀ T : Fin a → Fin b → Fin c → ℂ,
          ∃ u : Fin r → Fin a → ℂ,
          ∃ v : Fin r → Fin b → ℂ,
          ∃ w : Fin r → Fin c → ℂ,
            ∀ i j k,
              T i j k = ∑ t,
                (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
                ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
                ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))) :
    Spans a b c r := by
  obtain ⟨x, y, z, ht⟩ := h
  refine ⟨(fun t i => ((x t i).val : ℂ)),
    (fun t j => ((y t j).val : ℂ)),
    (fun t k => ((z t k).val : ℂ)), ?_⟩
  intro T
  obtain ⟨u, v, w, hw⟩ := ht T
  exact ⟨u, v, w, hw⟩

#print axioms spans_of_bounded_witness

end SixSliceTensor
