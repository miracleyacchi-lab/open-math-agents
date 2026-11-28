import Mathlib

/-!
# A kernel-checkable XOR / GF(2) bridge

A binary column matrix uses Nat.xor to pack the columns of a
right-inverse product. The elementary XOR parity law is proved for
arbitrary finite lists, avoiding 280×280 direct matrix computation.
-/

namespace OMA.BinaryColumnBridge

private def bitZ (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private theorem bitZ_bne (a b : Bool) :
    bitZ (Bool.bne a b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

private theorem testBit_xor_bitZ (x y i : ℕ) :
    bitZ ((Nat.xor x y).testBit i) =
      bitZ (x.testBit i) + bitZ (y.testBit i) := by
  change bitZ ((x ^^^ y).testBit i) = _
  rw [Nat.testBit_xor]
  exact bitZ_bne _ _

/-- The bit at every position of any XOR fold over arbitrary natural
numbers equals the corresponding sum modulo two. -/
theorem xor_foldl_sum (xs : List ℕ) (f : ℕ → ℕ) (acc i : ℕ) :
    bitZ ((xs.foldl (fun s j => Nat.xor s (f j)) acc).testBit i) =
      bitZ (acc.testBit i) +
        (xs.map (fun j => bitZ ((f j).testBit i))).sum := by
  induction xs generalizing acc with
  | nil =>
      simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, testBit_xor_bitZ]
      ring

#print axioms OMA.BinaryColumnBridge.xor_foldl_sum

end OMA.BinaryColumnBridge
