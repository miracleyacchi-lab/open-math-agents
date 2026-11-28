import Mathlib

/-!
# Elementary list-range to Finset/Fin sum conversion

Needed to connect exact packed GF(2) XOR columns to a Lean matrix
multiplication without enumerating every product entry.
-/

namespace OMA.BinaryColumnBridge

theorem list_range_sum_fin (n : ℕ) (f : ℕ → ZMod 2) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.val_castSucc, Fin.val_last, ih]

#print axioms OMA.BinaryColumnBridge.list_range_sum_fin

end OMA.BinaryColumnBridge
