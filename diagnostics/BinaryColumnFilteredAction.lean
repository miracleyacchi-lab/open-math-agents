import Mathlib
/-! A general kernel-checked bridge: packed XOR column sums agree with
ordinary ZMod 2 matrix-action sums, for any finite number of columns. -/
namespace OMA.BinaryColumnBridge


private def bitZ (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private theorem bitZ_bne (a b : Bool) :
    bitZ (a != b) = bitZ a + bitZ b := by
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





theorem list_range_sum_fin (n : ℕ) (f : ℕ → ZMod 2) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.val_castSucc, Fin.val_last, ih]




private def bitIf (b : Bool) : ZMod 2 := if b then 1 else 0

/-- A selection-mask XOR of arbitrary binary columns has the same bits as
a matrix-vector multiplication over GF(2). -/
theorem filtered_xor_sum (n mask i : ℕ) (column : ℕ → ℕ) :
    bitZ (((List.range n).foldl
      (fun acc c => if mask.testBit c then Nat.xor acc (column c) else acc) 0).testBit i) =
      ∑ c : Fin n, bitZ ((column c.val).testBit i) * bitZ (mask.testBit c.val) := by
  let g : ℕ → ℕ := fun c => if mask.testBit c then column c else 0
  have heq : (fun (acc c : ℕ) =>
      if mask.testBit c then Nat.xor acc (column c) else acc) =
      (fun acc c => Nat.xor acc (g c)) := by
    funext acc c
    cases h : mask.testBit c <;> simp [g, h]
  calc
    bitZ (((List.range n).foldl
      (fun acc c => if mask.testBit c then Nat.xor acc (column c) else acc) 0).testBit i)
      = bitZ (((List.range n).foldl
        (fun acc c => Nat.xor acc (g c)) 0).testBit i) := by rw [heq]
    _ = ((List.range n).map (fun c => bitZ ((g c).testBit i))).sum := by
      simpa [bitZ] using xor_foldl_sum (List.range n) g 0 i
    _ = ∑ c : Fin n, bitZ ((g c.val).testBit i) :=
      list_range_sum_fin n (fun c => bitZ ((g c).testBit i))
    _ = ∑ c : Fin n, bitZ ((column c.val).testBit i) *
        bitZ (mask.testBit c.val) := by
      apply Finset.sum_congr rfl
      intro c _
      cases h : mask.testBit c.val <;> simp [g, h, bitZ]

#print axioms OMA.BinaryColumnBridge.filtered_xor_sum
end OMA.BinaryColumnBridge
