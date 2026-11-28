import Mathlib

/-!
# Coordinate-preserving finite reindexing for the verified 7×9→7×11 border

280 boundary targets = 7 × (2×11 + 9×2).
303 variation columns = 7 × (7+11+11) + 25 × (2+2).
This is a standalone equivalence test, not yet an accepted Border witness.
-/

namespace OMA.SevenNineBorderReindex

private abbrev R := Fin 7 × ((Fin 2 × Fin 11) ⊕ (Fin 9 × Fin 2))
private abbrev C :=
  (Fin 7 × (Fin 7 ⊕ (Fin 11 ⊕ Fin 11))) ⊕ (Fin 25 × (Fin 2 ⊕ Fin 2))

private def encodeRow : R → Fin 280
  | (i, .inl (j, k)) => ⟨i.val*40 + j.val*11 + k.val, by omega⟩
  | (i, .inr (j, k)) => ⟨i.val*40 + 22 + j.val*2 + k.val, by omega⟩

private def decodeRow (r : Fin 280) : R :=
  let i : Fin 7 := ⟨r.val / 40, by omega⟩
  let q : ℕ := r.val % 40
  have hq : q < 40 := by dsimp [q]; omega
  if h : q < 22 then
    (i, .inl (⟨q / 11, by omega⟩, ⟨q % 11, by omega⟩))
  else
    (i, .inr (⟨(q-22)/2, by omega⟩, ⟨(q-22)%2, by omega⟩))

private def encodeCol : C → Fin 303
  | .inl (t, .inl i) => ⟨t.val*29 + i.val, by omega⟩
  | .inl (t, .inr (.inl j)) => ⟨t.val*29 + 7 + j.val, by omega⟩
  | .inl (t, .inr (.inr k)) => ⟨t.val*29 + 18 + k.val, by omega⟩
  | .inr (t, .inl j) => ⟨203 + t.val*4 + j.val, by omega⟩
  | .inr (t, .inr k) => ⟨203 + t.val*4 + 2 + k.val, by omega⟩

private def decodeCol (c : Fin 303) : C :=
  if h : c.val < 203 then
    let t : Fin 7 := ⟨c.val / 29, by omega⟩
    let s : ℕ := c.val % 29
    have hs : s < 29 := by dsimp [s]; omega
    if h7 : s < 7 then
      .inl (t, .inl ⟨s, h7⟩)
    else if h18 : s < 18 then
      .inl (t, .inr (.inl ⟨s-7, by omega⟩))
    else
      .inl (t, .inr (.inr ⟨s-18, by omega⟩))
  else
    let t : Fin 25 := ⟨(c.val-203) / 4, by omega⟩
    let s : ℕ := (c.val-203) % 4
    have hs : s < 4 := by dsimp [s]; omega
    if h2 : s < 2 then
      .inr (t, .inl ⟨s, h2⟩)
    else
      .inr (t, .inr ⟨s-2, by omega⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem row_left_inverse : ∀ r : R, decodeRow (encodeRow r) = r := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem row_right_inverse : ∀ r : Fin 280, encodeRow (decodeRow r) = r := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem col_left_inverse : ∀ c : C, decodeCol (encodeCol c) = c := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem col_right_inverse : ∀ c : Fin 303, encodeCol (decodeCol c) = c := by
  decide +kernel

/-- The 280 boundary tensor coefficients are in exact order. -/
def rowEquiv : R ≃ Fin 280 :=
  ⟨encodeRow, decodeRow, row_left_inverse, row_right_inverse⟩

/-- The 303 border variation coordinates are in exact order. -/
def colEquiv : C ≃ Fin 303 :=
  ⟨encodeCol, decodeCol, col_left_inverse, col_right_inverse⟩

/-- Surjectivity transfers along the exact encoded boundary indices.
The proof is generic: no tensor facts or extra axioms are assumed. -/
theorem surj_reindex
    (A : Matrix (Fin 280) (Fin 303) ℂ)
    (h : Function.Surjective A.mulVec) :
    ∀ T : R → ℂ, ∃ v : C → ℂ,
      Matrix.mulVec (fun i j => A (rowEquiv i) (colEquiv j)) v = T := by
  intro T
  obtain ⟨v, hv⟩ := h (fun i => T (rowEquiv.symm i))
  refine ⟨fun j => v (colEquiv j), ?_⟩
  funext i
  change (∑ j : C, A (rowEquiv i) (colEquiv j) * v (colEquiv j)) = T i
  calc
    _ = ∑ j : Fin 303, A (rowEquiv i) j * v j := by
      exact colEquiv.sum_comp (fun j : Fin 303 => A (rowEquiv i) j * v j)
    _ = T i := by
      have he := congrFun hv (rowEquiv i)
      change (∑ j : Fin 303, A (rowEquiv i) j * v j) =
        T (rowEquiv.symm (rowEquiv i)) at he
      simpa only [Equiv.symm_apply_apply] using he

#print axioms OMA.SevenNineBorderReindex.rowEquiv
#print axioms OMA.SevenNineBorderReindex.colEquiv
#print axioms OMA.SevenNineBorderReindex.surj_reindex

end OMA.SevenNineBorderReindex
