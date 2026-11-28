import Mathlib

/-! Exact typed 280-row and 303-column boundary coordinates agree with the
packed GF(2) tangent matrix, from the same 25 old + 7 new binary factors. -/

namespace OMA.SevenNineBorderTypedEntry

private abbrev R := Fin 7 × ((Fin 2 × Fin 11) ⊕ (Fin 9 × Fin 2))
private abbrev C :=
  (Fin 7 × (Fin 7 ⊕ (Fin 11 ⊕ Fin 11))) ⊕ (Fin 25 × (Fin 2 ⊕ Fin 2))

private def encodeRow : R → Fin 280
  | (i, .inl (j, k)) => ⟨i.val*40 + j.val*11 + k.val, by omega⟩
  | (i, .inr (j, k)) => ⟨i.val*40 + 22 + j.val*2 + k.val, by omega⟩


private def encodeCol : C → Fin 303
  | .inl (t, .inl i) => ⟨t.val*29 + i.val, by omega⟩
  | .inl (t, .inr (.inl j)) => ⟨t.val*29 + 7 + j.val, by omega⟩
  | .inl (t, .inr (.inr k)) => ⟨t.val*29 + 18 + k.val, by omega⟩
  | .inr (t, .inl j) => ⟨203 + t.val*4 + j.val, by omega⟩
  | .inr (t, .inr k) => ⟨203 + t.val*4 + 2 + k.val, by omega⟩


private def bx : Array ℕ := #[0x28, 0x5, 0x48, 0x19, 0x43, 0x21, 0x4, 0x2a, 0x11, 0x8, 0x10, 0x12, 0x15, 0x2, 0x30, 0x50, 0x40, 0x44, 0x60, 0x20, 0x1c, 0x14, 0x22, 0x42, 0x1]
private def bys : Array ℕ := #[0xc4, 0x3, 0x80, 0x24, 0x54, 0x10, 0xa0, 0x15, 0x1a4, 0x41, 0x2, 0x100, 0x4e, 0x12, 0x20, 0x4, 0xc0, 0x113, 0x19, 0x1, 0x8, 0x34, 0x140, 0x188, 0xa8]
private def bz : Array ℕ := #[0x14, 0x2, 0x81, 0x100, 0x1, 0x108, 0x124, 0x8, 0x40, 0x22, 0x101, 0x30, 0x160, 0x10, 0x90, 0x80, 0x8, 0x1c, 0x2, 0x88, 0x40, 0x20, 0xc0, 0x4, 0x3]
private def nx : Array ℕ := #[0x7d, 0x46, 0x5f, 0x6f, 0x58, 0x59, 0x7e]
private def ny : Array ℕ := #[0x50b, 0x8a, 0xa9, 0x276, 0x7ce, 0x63d, 0x56b]
private def nz : Array ℕ := #[0x5c2, 0x4de, 0x49, 0x103, 0x1ab, 0x68d, 0x551]

private def b (a : Array ℕ) (t j : ℕ) : Bool :=
  (a[t]?.getD 0).testBit j

/-- The bit of the actual border tangent matrix at packed row r, column c.
Rows enumerate 7 copies of 2*11 + 9*2 = 40 boundary positions. -/
private def entry (r c : ℕ) : Bool :=
  let i := r / 40
  let q := r % 40
  let j := if q < 22 then q / 11 else 2 + (q-22)/2
  let k := if q < 22 then q % 11 else (q-22)%2
  if c < 203 then
    let t := c / 29
    let s := c % 29
    if s < 7 then
      decide (s = i) && b ny t j && b nz t k
    else if s < 18 then
      decide (s-7 = j) && b nx t i && b nz t k
    else
      decide (s-18 = k) && b nx t i && b ny t j
  else
    let t := (c-203) / 4
    let s := (c-203) % 4
    if s < 2 then
      decide (j < 2) && decide (2 ≤ k) && decide (s = j) &&
        b bx t i && b bz t (k-2)
    else
      decide (2 ≤ j) && decide (k < 2) && decide (s-2 = k) &&
        b bx t i && b bys t (j-2)



/-- Tensor-coordinate version of the same border matrix over GF(2). -/
private def typedEntry (row : R) (col : C) : Bool :=
  let i := row.1
  let trip : Fin 11 × Fin 11 :=
    match row.2 with
    | .inl (j,k) => (⟨j.val, by omega⟩, k)
    | .inr (j,k) => (⟨j.val + 2, by omega⟩, ⟨k.val, by omega⟩)
  let j := trip.1
  let k := trip.2
  match col with
  | .inl (t,.inl ii) =>
      decide (ii=i) && b ny t.val j.val && b nz t.val k.val
  | .inl (t,.inr (.inl jj)) =>
      decide (jj=j) && b nx t.val i.val && b nz t.val k.val
  | .inl (t,.inr (.inr kk)) =>
      decide (kk=k) && b nx t.val i.val && b ny t.val j.val
  | .inr (t,.inl jj) =>
      match row.2 with
      | .inl (jnew,kk) =>
          decide (jj=jnew) && decide (2 ≤ kk.val) &&
            b bx t.val i.val && b bz t.val (kk.val-2)
      | .inr _ => false
  | .inr (t,.inr kk) =>
      match row.2 with
      | .inr (jold,knew) =>
          decide (kk=knew) && b bx t.val i.val && b bys t.val jold.val
      | .inl _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Every typed border derivative entry is in precisely the packed
location used by the already verified 280×303 right-inverse. -/
theorem typed_entry_matches_packed :
    ∀ r : R, ∀ c : C,
      typedEntry r c = entry (encodeRow r).val (encodeCol c).val := by
  decide +kernel

#print axioms OMA.SevenNineBorderTypedEntry.typed_entry_matches_packed

end OMA.SevenNineBorderTypedEntry
