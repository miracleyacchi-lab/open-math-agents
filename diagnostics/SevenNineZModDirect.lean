import Mathlib

/-! Diagnostic only: prove individual 7x9x9 GF(2) right-inverse columns
by reducing a 25-summand Boolean tangent formula, without giant 567-bit
packed-column arrays. This does not yet prove the formal step. -/

namespace OMA.SevenNineBool
private def xWords : Array ℕ := #[0x28, 0x5, 0x48, 0x19, 0x43, 0x21, 0x4, 0x2a, 0x11, 0x8, 0x10, 0x12, 0x15, 0x2, 0x30, 0x50, 0x40, 0x44, 0x60, 0x20, 0x1c, 0x14, 0x22, 0x42, 0x1]
private def yWords : Array ℕ := #[0xc4, 0x3, 0x80, 0x24, 0x54, 0x10, 0xa0, 0x15, 0x1a4, 0x41, 0x2, 0x100, 0x4e, 0x12, 0x20, 0x4, 0xc0, 0x113, 0x19, 0x1, 0x8, 0x34, 0x140, 0x188, 0xa8]
private def zWords : Array ℕ := #[0x14, 0x2, 0x81, 0x100, 0x1, 0x108, 0x124, 0x8, 0x40, 0x22, 0x101, 0x30, 0x160, 0x10, 0x90, 0x80, 0x8, 0x1c, 0x2, 0x88, 0x40, 0x20, 0xc0, 0x4, 0x3]

private def get (a : Array ℕ) (t : ℕ) : ℕ := a[t]?.getD 0

private def rowAction (mask : ℕ) (i : Fin 7) (j k : Fin 9) : Bool :=
  (List.range 25).foldl (fun acc t =>
    let xb := (get xWords t).testBit i.val
    let yb := (get yWords t).testBit j.val
    let zb := (get zWords t).testBit k.val
    let a := yb && zb && mask.testBit (25*t + i.val)
    let b := xb && zb && mask.testBit (25*t + 7 + j.val)
    let c := xb && yb && mask.testBit (25*t + 16 + k.val)
    acc ^^ a ^^ b ^^ c) false

private def mask486 : ℕ := 0x2000000000000008100800000000000000000000000000000000000000102000000000000000000000000000000000000000000008300000000000000
private def mask566 : ℕ := 0x82760f49900420700e1113ce0832c6b0b51032d4804c0c451d0a21a2c48219c4400a92e200481bc22c41805e2e903821585898f061142a61200109114126828d3160b061400426ed00002898986


private instance : DecidableEq (ZMod 2) := ZMod.decidableEq 2
private def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0
private def rowActionZ (mask : ℕ) (i : Fin 7) (j k : Fin 9) : ZMod 2 :=
  ∑ t : Fin 25,
    let xb := (get xWords t.val).testBit i.val
    let yb := (get yWords t.val).testBit j.val
    let zb := (get zWords t.val).testBit k.val
    fieldBit (yb && zb && mask.testBit (25*t.val+i.val)) +
      fieldBit (xb && zb && mask.testBit (25*t.val+7+j.val)) +
      fieldBit (xb && yb && mask.testBit (25*t.val+16+k.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct486Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      rowActionZ mask486 i j k =
        if 81*i.val+9*j.val+k.val = 486 then 1 else 0 := by
  decide +kernel

#print axioms OMA.SevenNineBool.direct486Z

end OMA.SevenNineBool
