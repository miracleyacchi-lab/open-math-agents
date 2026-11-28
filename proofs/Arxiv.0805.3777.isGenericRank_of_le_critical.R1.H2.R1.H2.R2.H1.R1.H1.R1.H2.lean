import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-! A generic rowwise GF(2) tangent/action identity, avoiding the
large 567-by-625 packed integer matrix and its auxiliary column words. -/

namespace OMA.SevenNineBoolBridge

private def bit (b : Bool) : ℤ := if b then 1 else 0
private def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_cast (b : Bool) : ((bit b : ℤ) : ZMod 2) = fieldBit b := by
  cases b <;> rfl
private theorem bit_and (a b : Bool) : fieldBit (a && b) = fieldBit a * fieldBit b := by
  cases a <;> cases b <;> decide

private def xWords : Array ℕ := #[0x28, 0x5, 0x48, 0x19, 0x43, 0x21, 0x4, 0x2a, 0x11, 0x8, 0x10, 0x12, 0x15, 0x2, 0x30, 0x50, 0x40, 0x44, 0x60, 0x20, 0x1c, 0x14, 0x22, 0x42, 0x1]
private def yWords : Array ℕ := #[0xc4, 0x3, 0x80, 0x24, 0x54, 0x10, 0xa0, 0x15, 0x1a4, 0x41, 0x2, 0x100, 0x4e, 0x12, 0x20, 0x4, 0xc0, 0x113, 0x19, 0x1, 0x8, 0x34, 0x140, 0x188, 0xa8]
private def zWords : Array ℕ := #[0x14, 0x2, 0x81, 0x100, 0x1, 0x108, 0x124, 0x8, 0x40, 0x22, 0x101, 0x30, 0x160, 0x10, 0x90, 0x80, 0x8, 0x1c, 0x2, 0x88, 0x40, 0x20, 0xc0, 0x4, 0x3]

private def xB (t : Fin 25) (i : Fin 7) : Bool :=
  ((xWords[t.val]?.getD 0).testBit i.val)
private def yB (t : Fin 25) (j : Fin 9) : Bool :=
  ((yWords[t.val]?.getD 0).testBit j.val)
private def zB (t : Fin 25) (k : Fin 9) : Bool :=
  ((zWords[t.val]?.getD 0).testBit k.val)

private abbrev Rows := Fin 7 × Fin 9 × Fin 9
private abbrev Cols := Fin 25 × (Fin 7 ⊕ (Fin 9 ⊕ Fin 9))
private def prodFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A × B ≃ Fin (a*b) :=
  (f.prodCongr g).trans finProdFinEquiv
private def sumFin {A B : Type} {a b : ℕ}
    (f : A ≃ Fin a) (g : B ≃ Fin b) : A ⊕ B ≃ Fin (a+b) :=
  (Equiv.sumCongr f g).trans finSumFinEquiv
private def colEquiv : Cols ≃ Fin 625 :=
  prodFin (Equiv.refl _) (sumFin (Equiv.refl _)
    (sumFin (Equiv.refl _) (Equiv.refl _)))

private def tangent : Matrix Rows Cols ℤ
  | (i,j,k),(t,.inl ii) => if ii=i then bit (yB t j) * bit (zB t k) else 0
  | (i,j,k),(t,.inr (.inl jj)) => if jj=j then bit (xB t i) * bit (zB t k) else 0
  | (i,j,k),(t,.inr (.inr kk)) => if kk=k then bit (xB t i) * bit (yB t j) else 0

private def actionZ (mask : ℕ) (i : Fin 7) (j k : Fin 9) : ZMod 2 :=
  ∑ t : Fin 25, (
    fieldBit (yB t j && zB t k && mask.testBit (t.val*25+i.val)) +
    fieldBit (xB t i && zB t k && mask.testBit (t.val*25+(7+j.val))) +
    fieldBit (xB t i && yB t j && mask.testBit (t.val*25+(16+k.val))))

private theorem colval1 (t : Fin 25) (i : Fin 7) :
    (colEquiv (t,.inl i)).val = t.val*25+i.val := by
  simp [colEquiv, prodFin, sumFin, finProdFinEquiv, finSumFinEquiv]
  omega
private theorem colval2 (t : Fin 25) (j : Fin 9) :
    (colEquiv (t,.inr (.inl j))).val = t.val*25+(7+j.val) := by
  simp [colEquiv, prodFin, sumFin, finProdFinEquiv, finSumFinEquiv]
  omega
private theorem colval3 (t : Fin 25) (k : Fin 9) :
    (colEquiv (t,.inr (.inr k))).val = t.val*25+(16+k.val) := by
  simp [colEquiv, prodFin, sumFin, finProdFinEquiv, finSumFinEquiv]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem bridge (mask : ℕ) (i : Fin 7) (j k : Fin 9) :
    (∑ c : Cols,
      (((tangent (i,j,k) c : ℤ) : ZMod 2) *
        fieldBit (mask.testBit (colEquiv c).val))) =
      actionZ mask i j k := by
  simp [tangent, actionZ, Fintype.sum_prod_type, Fintype.sum_sum_type,
    apply_ite, Finset.sum_ite_eq', bit_cast, bit_and,
    colval1, colval2, colval3, mul_comm, mul_left_comm, mul_assoc, add_assoc]

private def rowEquiv : Rows ≃ Fin 567 :=
  prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))

def packedA : Matrix (Fin 567) (Fin 625) ℤ :=
  fun r c => tangent (rowEquiv.symm r) (colEquiv.symm c)

private instance : DecidableEq (ZMod 2) := ZMod.decidableEq 2

def mask81 : ℕ := 0x200800031000c000000400700000000900100010850000000914020091070080820202d120020000001551048000916216000000010014100800000200040008e00100000290a8000c3008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct81Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask81 i j k =
        if 81*i.val+9*j.val+k.val = 81 then 1 else 0 := by
  decide +kernel

def mask82 : ℕ := 0x208100031000c80000040f7000231c48000800380640400001102000db030080820000d120600009011551448f000002e58020000110008000000006002002003001138800988c00165b8830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct82Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask82 i j k =
        if 81*i.val+9*j.val+k.val = 82 then 1 else 0 := by
  decide +kernel

def mask83 : ℕ := 0x69296ce8b9804e1b904b484a123416e939508465d042194106e705e5883e54c74b040d16708008d1a6a3a1340b19092e4642b5710400104e0fc6b49916858b4c5614b15a387d4a04783432c9108d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct83Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask83 i j k =
        if 81*i.val+9*j.val+k.val = 83 then 1 else 0 := by
  decide +kernel

def mask84 : ℕ := 0x4000000000000000000040080000000000000000000000000000000000000010000000000000004000000000000000000000000000200000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct84Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask84 i j k =
        if 81*i.val+9*j.val+k.val = 84 then 1 else 0 := by
  decide +kernel

def mask85 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct85Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask85 i j k =
        if 81*i.val+9*j.val+k.val = 85 then 1 else 0 := by
  decide +kernel

def mask86 : ℕ := 0x10e0c000000043480004074423231c19301800028500000008342000410350c2828a020100600009481840408f00850120c00002211014900c000000002402485001938802c0908006c30080000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct86Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask86 i j k =
        if 81*i.val+9*j.val+k.val = 86 then 1 else 0 := by
  decide +kernel

def mask87 : ℕ := 0x20000000000000020001100000000000000040080000000000000000000000000000000000000010000000000000004000000000000000000000000000200000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct87Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask87 i j k =
        if 81*i.val+9*j.val+k.val = 87 then 1 else 0 := by
  decide +kernel

def mask88 : ℕ := 0x4000100000000000000040080000000000000000000000000000000000000010000000000000004000000000000000000000000000200000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct88Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask88 i j k =
        if 81*i.val+9*j.val+k.val = 88 then 1 else 0 := by
  decide +kernel

def mask89 : ℕ := 0x168250d0431004034840109b1d2b0004807028021882000c401138250893045040008800d0202a5401c40d00161f006043c2908273280221ad2400001344c100403100be0442580c810ac28830006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct89Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask89 i j k =
        if 81*i.val+9*j.val+k.val = 89 then 1 else 0 := by
  decide +kernel

def mask90 : ℕ := 0x2800000000000000002800400400000002000000000000000000000000800000000000000040800000001000360000000004000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct90Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask90 i j k =
        if 81*i.val+9*j.val+k.val = 90 then 1 else 0 := by
  decide +kernel

def mask91 : ℕ := 0x208100031000c80000040f7000231c48000800380640400001102000db030080820000d120600009011551448f000002e58020000110008000000006002002003001138800988c00165bc830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct91Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask91 i j k =
        if 81*i.val+9*j.val+k.val = 91 then 1 else 0 := by
  decide +kernel

def mask92 : ℕ := 0x69296ce889804e1b904b484a123416e939508465d042194106e305e5883e54c74b040d9a40c008d1a6a3a1340b19092e4642b571040a104e0fc6b49916858b4c5614b15a387d4a04783432c91a0f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct92Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask92 i j k =
        if 81*i.val+9*j.val+k.val = 92 then 1 else 0 := by
  decide +kernel

def mask93 : ℕ := 0x2800000000000000002800400400000000100000000000000000000000000000000000000040800000001000320000000004000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct93Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask93 i j k =
        if 81*i.val+9*j.val+k.val = 93 then 1 else 0 := by
  decide +kernel

def mask94 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct94Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask94 i j k =
        if 81*i.val+9*j.val+k.val = 94 then 1 else 0 := by
  decide +kernel

def mask95 : ℕ := 0x2000000000000800c0000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct95Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask95 i j k =
        if 81*i.val+9*j.val+k.val = 95 then 1 else 0 := by
  decide +kernel

def mask96 : ℕ := 0x22a004031000437802801816221222090415201a0000000001000000950740428288c0c3000208000819c00c00000041824001222410040008000090000202004930000a00da80000e620820042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct96Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask96 i j k =
        if 81*i.val+9*j.val+k.val = 96 then 1 else 0 := by
  decide +kernel

def mask97 : ℕ := 0x2a004000000835800000044000022000025200a8000000000040a00040040c2008b020000000000080811000000810154400002251010100000000200040208290000000242180000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct97Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask97 i j k =
        if 81*i.val+9*j.val+k.val = 97 then 1 else 0 := by
  decide +kernel

def mask98 : ℕ := 0x2800000000000000002800400400000002000000000000000000000000000000000000000040800000001000360000000004000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct98Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask98 i j k =
        if 81*i.val+9*j.val+k.val = 98 then 1 else 0 := by
  decide +kernel

def mask99 : ℕ := 0x2661003100240004404003400000009b001004f04000000010000809a840806824202f120020000481d40048000806342480a000410101008000100000482202a418000009ea0400da008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct99Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask99 i j k =
        if 81*i.val+9*j.val+k.val = 99 then 1 else 0 := by
  decide +kernel

def mask100 : ℕ := 0x2086c000000101c844004e1001231c01b035004d0000000008200a000b821844400a062000600009000000400f009027a0080a0224104400040001140016804878401788000e20c00a814030000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct100Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask100 i j k =
        if 81*i.val+9*j.val+k.val = 100 then 1 else 0 := by
  decide +kernel

def mask101 : ℕ := 0x300000000000000000000000000000000000000000040000000000000000000c400000000000000000000000000000000000000000000000000000000000000000000000000000000002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct101Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask101 i j k =
        if 81*i.val+9*j.val+k.val = 101 then 1 else 0 := by
  decide +kernel

def mask102 : ℕ := 0x280000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000080000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct102Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask102 i j k =
        if 81*i.val+9*j.val+k.val = 102 then 1 else 0 := by
  decide +kernel

def mask103 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct103Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask103 i j k =
        if 81*i.val+9*j.val+k.val = 103 then 1 else 0 := by
  decide +kernel

def mask104 : ℕ := 0x40236c4044c01603a4e80330501883689c51d205783008000402020004e830d06824011222020c600081c40040580492240fa0203821100891e2611120520824041700210808c2ae405002c00000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct104Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask104 i j k =
        if 81*i.val+9*j.val+k.val = 104 then 1 else 0 := by
  decide +kernel

def mask105 : ℕ := 0x2a006031000a1b3488000600068e4047530200a800000050d000a0081021082000010d02040000008051114000011015440026907154901000000000000020049000000000a8008000004089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct105Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask105 i j k =
        if 81*i.val+9*j.val+k.val = 105 then 1 else 0 := by
  decide +kernel

def mask106 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct106Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask106 i j k =
        if 81*i.val+9*j.val+k.val = 106 then 1 else 0 := by
  decide +kernel

def mask107 : ℕ := 0x800000400004200000100000080000000028020000000c45100a2108000404000000100000080000840000020000000000108000000728e8200000014487000000002010c0000001000000889c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct107Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask107 i j k =
        if 81*i.val+9*j.val+k.val = 107 then 1 else 0 := by
  decide +kernel

def mask108 : ℕ := 0x104d003100240004404073423231c083025001c35000000010408009284080a824000f120600009481d40448b80010720c80a0004100540040001140012820458401780021e80400cc308a0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct108Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask108 i j k =
        if 81*i.val+9*j.val+k.val = 108 then 1 else 0 := by
  decide +kernel

def mask109 : ℕ := 0x80000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000004000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct109Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask109 i j k =
        if 81*i.val+9*j.val+k.val = 109 then 1 else 0 := by
  decide +kernel

def mask110 : ℕ := 0x40260cecbc01420714ce5c104290072881504441204208f084d315d2011e05da1712a9be4802a1a132c23884ebb905101c758913031b03038ae4ea9c1fc04828d51518811460082c107200aa5a86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct110Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask110 i j k =
        if 81*i.val+9*j.val+k.val = 110 then 1 else 0 := by
  decide +kernel

def mask111 : ℕ := 0x400000000000000000000000002004000000000005080c4200000240000002120000000000000000000000910000000000000609400000000200040008600000000048980000000098980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct111Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask111 i j k =
        if 81*i.val+9*j.val+k.val = 111 then 1 else 0 := by
  decide +kernel

def mask112 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct112Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask112 i j k =
        if 81*i.val+9*j.val+k.val = 112 then 1 else 0 := by
  decide +kernel

def mask113 : ℕ := 0x412900a4a8004604b8c15c94d287949112828401085600645040b69a015845843816891a0246adc0a64348852be109942262a9112660468a1c000b9d1f90080c559611085468a80650601862d9c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct113Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask113 i j k =
        if 81*i.val+9*j.val+k.val = 113 then 1 else 0 := by
  decide +kernel

def mask114 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct114Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask114 i j k =
        if 81*i.val+9*j.val+k.val = 114 then 1 else 0 := by
  decide +kernel

def mask115 : ℕ := 0x100000000000002200030002000000000000006000000100000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct115Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask115 i j k =
        if 81*i.val+9*j.val+k.val = 115 then 1 else 0 := by
  decide +kernel

def mask116 : ℕ := 0x100030184ddc0660004415f2120a0000802811400a876086405109c738c0814883c122106320080000443d080ebe10940204d89a0005102128da26a9413ca182c558511005840a80410c423205006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct116Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask116 i j k =
        if 81*i.val+9*j.val+k.val = 116 then 1 else 0 := by
  decide +kernel

def mask117 : ℕ := 0x2800000000000000002800400400000002020000000000000000000000800000000000000040800000001000360000000004000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct117Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask117 i j k =
        if 81*i.val+9*j.val+k.val = 117 then 1 else 0 := by
  decide +kernel

def mask118 : ℕ := 0x208100031000c80000040f7000231c48000800380640400001102000db030080820004d120600009011551448f000002e58020000110008000000006002002003001138800988c00165bc830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct118Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask118 i j k =
        if 81*i.val+9*j.val+k.val = 118 then 1 else 0 := by
  decide +kernel

def mask119 : ℕ := 0x69296ce889804e1b904b484a123416e939508465d042194106e305e5883e54c74b040d1a40c008d1a6a3a1340b19092e4642b571040a104e0fc6b49916858b4c5614b15a387d4a04783432c91a0f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct119Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask119 i j k =
        if 81*i.val+9*j.val+k.val = 119 then 1 else 0 := by
  decide +kernel

def mask120 : ℕ := 0x2800000000000000002800400400000000000000000000000000000000000000000000000040800000001000320000000004000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct120Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask120 i j k =
        if 81*i.val+9*j.val+k.val = 120 then 1 else 0 := by
  decide +kernel

def mask121 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct121Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask121 i j k =
        if 81*i.val+9*j.val+k.val = 121 then 1 else 0 := by
  decide +kernel

def mask122 : ℕ := 0x4002000000000000800c0000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct122Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask122 i j k =
        if 81*i.val+9*j.val+k.val = 122 then 1 else 0 := by
  decide +kernel

def mask123 : ℕ := 0x22a004031000437802801816221222090415201a000000000100000095074042828840c3000208000819c00c00000041824001222410040008000090000202004930000a00da80000e620820042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct123Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask123 i j k =
        if 81*i.val+9*j.val+k.val = 123 then 1 else 0 := by
  decide +kernel

def mask124 : ℕ := 0x2a004000000835800000044000022000025200a8000000000040a00040040c2008a020000000000080811000000810154400002251010100000000200040208290000000242180000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct124Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask124 i j k =
        if 81*i.val+9*j.val+k.val = 124 then 1 else 0 := by
  decide +kernel

def mask125 : ℕ := 0x2800000000000000002800400400000000000000000000000000000000000000000000000040800000001000360000000004000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct125Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask125 i j k =
        if 81*i.val+9*j.val+k.val = 125 then 1 else 0 := by
  decide +kernel

def mask126 : ℕ := 0x2661003100043480004003400000009b014004f040000000900008099075046828a02d120020000481d400484808063424000022010141008000000000402582101000800c0b0800da000b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct126Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask126 i j k =
        if 81*i.val+9*j.val+k.val = 126 then 1 else 0 := by
  decide +kernel

def mask127 : ℕ := 0x385f0131000c00000004960230000090030000e0300400001240a008b054088820202d1200000000115510400008101d4802000010014100c0000060004005c6101800002d80c0014888890042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct127Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask127 i j k =
        if 81*i.val+9*j.val+k.val = 127 then 1 else 0 := by
  decide +kernel

def mask128 : ℕ := 0x362f60e4f1d8d919348059bf73e386289d0294057852083000e3d4178482189669344c9dc2a38680224275182b490996f80f3d72202b127a9ea9f9cc13c2032c5616bb323858422050c423a15ce4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct128Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask128 i j k =
        if 81*i.val+9*j.val+k.val = 128 then 1 else 0 := by
  decide +kernel

def mask129 : ℕ := 0x3100000000000002400000000080000000000000001002280c0000060008000f020000000000d00040000000000000000000080000000000024000000000400108000000000000080042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct129Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask129 i j k =
        if 81*i.val+9*j.val+k.val = 129 then 1 else 0 := by
  decide +kernel

def mask130 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct130Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask130 i j k =
        if 81*i.val+9*j.val+k.val = 130 then 1 else 0 := by
  decide +kernel

def mask131 : ℕ := 0x40236c4044c01603a4e80330101883689c51d205783008000402020004e830d06824051202020c600081cc0080580492240fa0203821100891e2611120520824041700210808c2ae405002c00000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct131Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask131 i j k =
        if 81*i.val+9*j.val+k.val = 131 then 1 else 0 := by
  decide +kernel

def mask132 : ℕ := 0x400000001b2488000000068a60005342000000000000004088005035000000000000040000000000010000001000000026926000101000000000000000048000000025a800800000c00000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct132Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask132 i j k =
        if 81*i.val+9*j.val+k.val = 132 then 1 else 0 := by
  decide +kernel

def mask133 : ℕ := 0x8002000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct133Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask133 i j k =
        if 81*i.val+9*j.val+k.val = 133 then 1 else 0 := by
  decide +kernel

def mask134 : ℕ := 0x800000400004200000100000080000000028020000000c45100a2108000404000000100000080000840000020000000000108000000728e8200000014487000000002011c0000001000000889c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct134Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask134 i j k =
        if 81*i.val+9*j.val+k.val = 134 then 1 else 0 := by
  decide +kernel

def mask135 : ℕ := 0x266100310024000440400340000000db001004f04000000010402809a840806824000f120020000481d40048000016342480a0004100400080001000000822028418000029ea0400da00830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct135Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask135 i j k =
        if 81*i.val+9*j.val+k.val = 135 then 1 else 0 := by
  decide +kernel

def mask136 : ℕ := 0x24710000002880044044e5400231c00801d006d0600400000002000518648860040002000600009490811408f001022e5482a000510048000000106002082001941938800c62e40124b8820000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct136Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask136 i j k =
        if 81*i.val+9*j.val+k.val = 136 then 1 else 0 := by
  decide +kernel

def mask137 : ℕ := 0x10906604440420003a029180902838328a8510225f82420a28221521584c014495012202418908f01046000a1a1a808ea0c4d7c30047b26100d313e042813e3648582a8c2043063ca284100202861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct137Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask137 i j k =
        if 81*i.val+9*j.val+k.val = 137 then 1 else 0 := by
  decide +kernel

def mask138 : ℕ := 0x4200400000000000008040000000240000002020000000000000000000000900000000000000141400000000200040008600000000248980000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct138Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask138 i j k =
        if 81*i.val+9*j.val+k.val = 138 then 1 else 0 := by
  decide +kernel

def mask139 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct139Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask139 i j k =
        if 81*i.val+9*j.val+k.val = 139 then 1 else 0 := by
  decide +kernel

def mask140 : ℕ := 0x226c003100101c84404466023231c11b03500578400000009200a008b8218c4400a02f020600009000500448f00942120480a02251044000c0001100016824879411788008e20c003430010042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct140Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask140 i j k =
        if 81*i.val+9*j.val+k.val = 140 then 1 else 0 := by
  decide +kernel

def mask141 : ℕ := 0x4200004000001e3724080185c227ab609750020108000000508000200140611c08288500124421200201cd11800001140d60007282705490108000000000000004830000a808a80080e620428980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct141Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask141 i j k =
        if 81*i.val+9*j.val+k.val = 141 then 1 else 0 := by
  decide +kernel

def mask142 : ℕ := 0x2a000031002800000000060000000043004000a800000000900008080024082000202d020000000480511040000900154400000011041400000000200040208610000000048980000000090042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct142Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask142 i j k =
        if 81*i.val+9*j.val+k.val = 142 then 1 else 0 := by
  decide +kernel

def mask143 : ℕ := 0x14a2b000400004400040144e1008000009711c021a05000c40080a01301003400282020201002a00018c1040128a80d14342508a10101162a828000003841602087101350800c898010c009030044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct143Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask143 i j k =
        if 81*i.val+9*j.val+k.val = 143 then 1 else 0 := by
  decide +kernel

def mask144 : ℕ := 0x2a000000000834800000044000000040004000a8000000008000280000350c2008a020000000000480811000000900154400002211041400000000200040208610000000048988000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct144Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask144 i j k =
        if 81*i.val+9*j.val+k.val = 144 then 1 else 0 := by
  decide +kernel

def mask145 : ℕ := 0x24710131002400044004e2400231c08802d00548bc0400001242a00c0814806824206f120620009491d40440f009164e2482a0004101090000001000024820879409388024ea440144b6090042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct145Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask145 i j k =
        if 81*i.val+9*j.val+k.val = 145 then 1 else 0 := by
  decide +kernel

def mask146 : ℕ := 0x10906604470420003a029180902838328a8510225f82420a28225521584c014495012202418908f01046000a1a1a808ea0c4d7c30047b26100d313e042813e3648582a8c2043063ca284100202861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct146Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask146 i j k =
        if 81*i.val+9*j.val+k.val = 146 then 1 else 0 := by
  decide +kernel

def mask147 : ℕ := 0x4200400000000000008040020000240000002020000000000000000000000900000000000000141400000000200040008600000000248980000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct147Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask147 i j k =
        if 81*i.val+9*j.val+k.val = 147 then 1 else 0 := by
  decide +kernel

def mask148 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct148Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask148 i j k =
        if 81*i.val+9*j.val+k.val = 148 then 1 else 0 := by
  decide +kernel

def mask149 : ℕ := 0x5d0300a09898c30614e940b091400540a1518621205610325a56b601094b515f0918c99cca65239026a0e8acca490828b477a1300311418e8529ccdc139088ec500111311400004678600922ad47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct149Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask149 i j k =
        if 81*i.val+9*j.val+k.val = 149 then 1 else 0 := by
  decide +kernel

def mask150 : ℕ := 0x16223002044c20a0010200e9090003da9c701c000a824080004c1020804e0144020202130004005219280051081080d944e4e00209001111998936001005240208410011980040062c0e218880000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct150Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask150 i j k =
        if 81*i.val+9*j.val+k.val = 150 then 1 else 0 := by
  decide +kernel

def mask151 : ℕ := 0x2a000000000834800000044000000040004000a8000000008000280000350c2008a020000000000480811000000900154400002211041400000000200040208610000000048980000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct151Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask151 i j k =
        if 81*i.val+9*j.val+k.val = 151 then 1 else 0 := by
  decide +kernel

def mask152 : ℕ := 0xa006c042800420000010d25a29231c118008025d02000645183d231800040445012252a024680009842c804a1f8091232410800000063aa8d400a843c091080810101f8144cc3c010a81028d9c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct152Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask152 i j k =
        if 81*i.val+9*j.val+k.val = 152 then 1 else 0 := by
  decide +kernel

def mask153 : ℕ := 0x20460008000101c84400000000000000803100550000000008140880098118444008002000000000008000000480012000081a0224000400080001000000808428408008021ea4c00a000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct153Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask153 i j k =
        if 81*i.val+9*j.val+k.val = 153 then 1 else 0 := by
  decide +kernel

def mask154 : ℕ := 0x1821c0080000000000000810230000000000001882000000002000001a02400000000000000000000100000000000043c00020000000000004000000000000c400008000004094000a000020000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct154Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask154 i j k =
        if 81*i.val+9*j.val+k.val = 154 then 1 else 0 := by
  decide +kernel

def mask155 : ℕ := 0x69296ce8b9804e1b904b484a123416e939508465d042194152e705e5883e54c74b040d87408008d1a6a3a1340b19092e4642b5710400548e0fc6b49916858b4c5614b15a387d4a04783432c9990d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct155Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask155 i j k =
        if 81*i.val+9*j.val+k.val = 155 then 1 else 0 := by
  decide +kernel

def mask156 : ℕ := 0x4000000000000000500040080000000000000100000000000000000000000010000000000000448000000000000000000000000000200000000000008980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct156Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask156 i j k =
        if 81*i.val+9*j.val+k.val = 156 then 1 else 0 := by
  decide +kernel

def mask157 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct157Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask157 i j k =
        if 81*i.val+9*j.val+k.val = 157 then 1 else 0 := by
  decide +kernel

def mask158 : ℕ := 0x10000000000000001000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct158Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask158 i j k =
        if 81*i.val+9*j.val+k.val = 158 then 1 else 0 := by
  decide +kernel

def mask159 : ℕ := 0x4200004000000c1f24880185c227ab609050420108000000000000280140451c0828a420124421200201cd11800008040d60007282700404108000002000400082830000a80c218080e6204b0000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct159Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask159 i j k =
        if 81*i.val+9*j.val+k.val = 159 then 1 else 0 := by
  decide +kernel

def mask160 : ℕ := 0x2a000031000a00000000060000000044000000a800000050100000080000082000010d0200000004805110400000101544000000115480000000000000002000100000000000000000000089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct160Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask160 i j k =
        if 81*i.val+9*j.val+k.val = 160 then 1 else 0 := by
  decide +kernel

def mask161 : ℕ := 0x20460008000101c84400000000000000803100550000000008140880098118444008002000000000800000002480012000081a0224000400080001000000808428408008021ea4c00a000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct161Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask161 i j k =
        if 81*i.val+9*j.val+k.val = 161 then 1 else 0 := by
  decide +kernel

private def repack (T : Matrix Rows Cols ℤ)
    (er : Rows ≃ Fin 567) (ec : Cols ≃ Fin 625) :
    Matrix (Fin 567) (Fin 625) ℤ :=
  fun i j => T (er.symm i) (ec.symm j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem generic_basis (T : Matrix Rows Cols ℤ)
    (er : Rows ≃ Fin 567) (ec : Cols ≃ Fin 625)
    (mask : ℕ) (row : Fin 567)
    (h : ∀ r : Rows,
      (∑ c : Cols, ((T r c : ℤ) : ZMod 2) *
        fieldBit (mask.testBit (ec c).val)) =
      if er r = row then 1 else 0) :
    ∃ v : Fin 625 → ℤ,
      ((repack T er ec).map
        (Int.castRingHom (ZMod 2))).mulVec
        (fun j => (v j : ZMod 2)) =
      fun i => if i = row then 1 else 0 := by
  refine ⟨fun j => bit (mask.testBit j.val), ?_⟩
  funext i
  change (∑ j : Fin 625,
    ((T (er.symm i) (ec.symm j) : ℤ) : ZMod 2) *
      ((bit (mask.testBit j.val) : ℤ) : ZMod 2)) =
      (if i = row then 1 else 0)
  simp only [bit_cast]
  have he := ec.sum_comp (fun j : Fin 625 =>
    ((T (er.symm i) (ec.symm j) : ℤ) : ZMod 2) *
      fieldBit (mask.testBit j.val))
  simp only [Equiv.symm_apply_apply] at he
  rw [← he]
  simpa only [Equiv.apply_symm_apply] using h (er.symm i)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem basis_of_action (mask : ℕ) (row : Fin 567)
    (h : ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask i j k =
        if 81*i.val+9*j.val+k.val = row.val then 1 else 0) :
    ∃ v : Fin 625 → ℤ,
      (packedA.map (Int.castRingHom (ZMod 2))).mulVec
        (fun c => (v c : ZMod 2)) =
      fun r => if r = row then 1 else 0 := by
  have hb : ∀ r : Rows,
      (∑ c : Cols, ((tangent r c : ℤ) : ZMod 2) *
        fieldBit (mask.testBit (colEquiv c).val)) =
      if rowEquiv r = row then 1 else 0 := by
    intro r
    rcases r with ⟨i,j,k⟩
    rw [bridge]
    have hv : (rowEquiv (i,j,k)).val =
        81*i.val+9*j.val+k.val := by
      simp [rowEquiv, prodFin, finProdFinEquiv]
      omega
    simpa only [Fin.ext_iff, hv] using h i j k
  exact generic_basis tangent rowEquiv colEquiv mask row hb

end OMA.SevenNineBoolBridge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  change ∀ row : Fin 567, (81 ≤ row.val ∧ row.val < 162) →
    ∃ v : Fin 625 → ℤ,
      (OMA.SevenNineBoolBridge.packedA.map
        (Int.castRingHom (ZMod 2))).mulVec
        (fun c => (v c : ZMod 2)) =
      fun r => if r = row then 1 else 0
  intro row hr
  have cases :       row.val = 81 ∨
      row.val = 82 ∨
      row.val = 83 ∨
      row.val = 84 ∨
      row.val = 85 ∨
      row.val = 86 ∨
      row.val = 87 ∨
      row.val = 88 ∨
      row.val = 89 ∨
      row.val = 90 ∨
      row.val = 91 ∨
      row.val = 92 ∨
      row.val = 93 ∨
      row.val = 94 ∨
      row.val = 95 ∨
      row.val = 96 ∨
      row.val = 97 ∨
      row.val = 98 ∨
      row.val = 99 ∨
      row.val = 100 ∨
      row.val = 101 ∨
      row.val = 102 ∨
      row.val = 103 ∨
      row.val = 104 ∨
      row.val = 105 ∨
      row.val = 106 ∨
      row.val = 107 ∨
      row.val = 108 ∨
      row.val = 109 ∨
      row.val = 110 ∨
      row.val = 111 ∨
      row.val = 112 ∨
      row.val = 113 ∨
      row.val = 114 ∨
      row.val = 115 ∨
      row.val = 116 ∨
      row.val = 117 ∨
      row.val = 118 ∨
      row.val = 119 ∨
      row.val = 120 ∨
      row.val = 121 ∨
      row.val = 122 ∨
      row.val = 123 ∨
      row.val = 124 ∨
      row.val = 125 ∨
      row.val = 126 ∨
      row.val = 127 ∨
      row.val = 128 ∨
      row.val = 129 ∨
      row.val = 130 ∨
      row.val = 131 ∨
      row.val = 132 ∨
      row.val = 133 ∨
      row.val = 134 ∨
      row.val = 135 ∨
      row.val = 136 ∨
      row.val = 137 ∨
      row.val = 138 ∨
      row.val = 139 ∨
      row.val = 140 ∨
      row.val = 141 ∨
      row.val = 142 ∨
      row.val = 143 ∨
      row.val = 144 ∨
      row.val = 145 ∨
      row.val = 146 ∨
      row.val = 147 ∨
      row.val = 148 ∨
      row.val = 149 ∨
      row.val = 150 ∨
      row.val = 151 ∨
      row.val = 152 ∨
      row.val = 153 ∨
      row.val = 154 ∨
      row.val = 155 ∨
      row.val = 156 ∨
      row.val = 157 ∨
      row.val = 158 ∨
      row.val = 159 ∨
      row.val = 160 ∨
      row.val = 161 := by omega
  rcases cases with h81 | h82 | h83 | h84 | h85 | h86 | h87 | h88 | h89 | h90 | h91 | h92 | h93 | h94 | h95 | h96 | h97 | h98 | h99 | h100 | h101 | h102 | h103 | h104 | h105 | h106 | h107 | h108 | h109 | h110 | h111 | h112 | h113 | h114 | h115 | h116 | h117 | h118 | h119 | h120 | h121 | h122 | h123 | h124 | h125 | h126 | h127 | h128 | h129 | h130 | h131 | h132 | h133 | h134 | h135 | h136 | h137 | h138 | h139 | h140 | h141 | h142 | h143 | h144 | h145 | h146 | h147 | h148 | h149 | h150 | h151 | h152 | h153 | h154 | h155 | h156 | h157 | h158 | h159 | h160 | h161
  · have heq : row = (81 : Fin 567) := Fin.ext h81
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask81 81
      OMA.SevenNineBoolBridge.direct81Z
  · have heq : row = (82 : Fin 567) := Fin.ext h82
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask82 82
      OMA.SevenNineBoolBridge.direct82Z
  · have heq : row = (83 : Fin 567) := Fin.ext h83
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask83 83
      OMA.SevenNineBoolBridge.direct83Z
  · have heq : row = (84 : Fin 567) := Fin.ext h84
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask84 84
      OMA.SevenNineBoolBridge.direct84Z
  · have heq : row = (85 : Fin 567) := Fin.ext h85
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask85 85
      OMA.SevenNineBoolBridge.direct85Z
  · have heq : row = (86 : Fin 567) := Fin.ext h86
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask86 86
      OMA.SevenNineBoolBridge.direct86Z
  · have heq : row = (87 : Fin 567) := Fin.ext h87
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask87 87
      OMA.SevenNineBoolBridge.direct87Z
  · have heq : row = (88 : Fin 567) := Fin.ext h88
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask88 88
      OMA.SevenNineBoolBridge.direct88Z
  · have heq : row = (89 : Fin 567) := Fin.ext h89
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask89 89
      OMA.SevenNineBoolBridge.direct89Z
  · have heq : row = (90 : Fin 567) := Fin.ext h90
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask90 90
      OMA.SevenNineBoolBridge.direct90Z
  · have heq : row = (91 : Fin 567) := Fin.ext h91
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask91 91
      OMA.SevenNineBoolBridge.direct91Z
  · have heq : row = (92 : Fin 567) := Fin.ext h92
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask92 92
      OMA.SevenNineBoolBridge.direct92Z
  · have heq : row = (93 : Fin 567) := Fin.ext h93
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask93 93
      OMA.SevenNineBoolBridge.direct93Z
  · have heq : row = (94 : Fin 567) := Fin.ext h94
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask94 94
      OMA.SevenNineBoolBridge.direct94Z
  · have heq : row = (95 : Fin 567) := Fin.ext h95
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask95 95
      OMA.SevenNineBoolBridge.direct95Z
  · have heq : row = (96 : Fin 567) := Fin.ext h96
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask96 96
      OMA.SevenNineBoolBridge.direct96Z
  · have heq : row = (97 : Fin 567) := Fin.ext h97
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask97 97
      OMA.SevenNineBoolBridge.direct97Z
  · have heq : row = (98 : Fin 567) := Fin.ext h98
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask98 98
      OMA.SevenNineBoolBridge.direct98Z
  · have heq : row = (99 : Fin 567) := Fin.ext h99
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask99 99
      OMA.SevenNineBoolBridge.direct99Z
  · have heq : row = (100 : Fin 567) := Fin.ext h100
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask100 100
      OMA.SevenNineBoolBridge.direct100Z
  · have heq : row = (101 : Fin 567) := Fin.ext h101
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask101 101
      OMA.SevenNineBoolBridge.direct101Z
  · have heq : row = (102 : Fin 567) := Fin.ext h102
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask102 102
      OMA.SevenNineBoolBridge.direct102Z
  · have heq : row = (103 : Fin 567) := Fin.ext h103
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask103 103
      OMA.SevenNineBoolBridge.direct103Z
  · have heq : row = (104 : Fin 567) := Fin.ext h104
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask104 104
      OMA.SevenNineBoolBridge.direct104Z
  · have heq : row = (105 : Fin 567) := Fin.ext h105
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask105 105
      OMA.SevenNineBoolBridge.direct105Z
  · have heq : row = (106 : Fin 567) := Fin.ext h106
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask106 106
      OMA.SevenNineBoolBridge.direct106Z
  · have heq : row = (107 : Fin 567) := Fin.ext h107
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask107 107
      OMA.SevenNineBoolBridge.direct107Z
  · have heq : row = (108 : Fin 567) := Fin.ext h108
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask108 108
      OMA.SevenNineBoolBridge.direct108Z
  · have heq : row = (109 : Fin 567) := Fin.ext h109
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask109 109
      OMA.SevenNineBoolBridge.direct109Z
  · have heq : row = (110 : Fin 567) := Fin.ext h110
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask110 110
      OMA.SevenNineBoolBridge.direct110Z
  · have heq : row = (111 : Fin 567) := Fin.ext h111
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask111 111
      OMA.SevenNineBoolBridge.direct111Z
  · have heq : row = (112 : Fin 567) := Fin.ext h112
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask112 112
      OMA.SevenNineBoolBridge.direct112Z
  · have heq : row = (113 : Fin 567) := Fin.ext h113
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask113 113
      OMA.SevenNineBoolBridge.direct113Z
  · have heq : row = (114 : Fin 567) := Fin.ext h114
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask114 114
      OMA.SevenNineBoolBridge.direct114Z
  · have heq : row = (115 : Fin 567) := Fin.ext h115
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask115 115
      OMA.SevenNineBoolBridge.direct115Z
  · have heq : row = (116 : Fin 567) := Fin.ext h116
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask116 116
      OMA.SevenNineBoolBridge.direct116Z
  · have heq : row = (117 : Fin 567) := Fin.ext h117
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask117 117
      OMA.SevenNineBoolBridge.direct117Z
  · have heq : row = (118 : Fin 567) := Fin.ext h118
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask118 118
      OMA.SevenNineBoolBridge.direct118Z
  · have heq : row = (119 : Fin 567) := Fin.ext h119
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask119 119
      OMA.SevenNineBoolBridge.direct119Z
  · have heq : row = (120 : Fin 567) := Fin.ext h120
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask120 120
      OMA.SevenNineBoolBridge.direct120Z
  · have heq : row = (121 : Fin 567) := Fin.ext h121
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask121 121
      OMA.SevenNineBoolBridge.direct121Z
  · have heq : row = (122 : Fin 567) := Fin.ext h122
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask122 122
      OMA.SevenNineBoolBridge.direct122Z
  · have heq : row = (123 : Fin 567) := Fin.ext h123
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask123 123
      OMA.SevenNineBoolBridge.direct123Z
  · have heq : row = (124 : Fin 567) := Fin.ext h124
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask124 124
      OMA.SevenNineBoolBridge.direct124Z
  · have heq : row = (125 : Fin 567) := Fin.ext h125
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask125 125
      OMA.SevenNineBoolBridge.direct125Z
  · have heq : row = (126 : Fin 567) := Fin.ext h126
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask126 126
      OMA.SevenNineBoolBridge.direct126Z
  · have heq : row = (127 : Fin 567) := Fin.ext h127
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask127 127
      OMA.SevenNineBoolBridge.direct127Z
  · have heq : row = (128 : Fin 567) := Fin.ext h128
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask128 128
      OMA.SevenNineBoolBridge.direct128Z
  · have heq : row = (129 : Fin 567) := Fin.ext h129
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask129 129
      OMA.SevenNineBoolBridge.direct129Z
  · have heq : row = (130 : Fin 567) := Fin.ext h130
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask130 130
      OMA.SevenNineBoolBridge.direct130Z
  · have heq : row = (131 : Fin 567) := Fin.ext h131
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask131 131
      OMA.SevenNineBoolBridge.direct131Z
  · have heq : row = (132 : Fin 567) := Fin.ext h132
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask132 132
      OMA.SevenNineBoolBridge.direct132Z
  · have heq : row = (133 : Fin 567) := Fin.ext h133
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask133 133
      OMA.SevenNineBoolBridge.direct133Z
  · have heq : row = (134 : Fin 567) := Fin.ext h134
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask134 134
      OMA.SevenNineBoolBridge.direct134Z
  · have heq : row = (135 : Fin 567) := Fin.ext h135
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask135 135
      OMA.SevenNineBoolBridge.direct135Z
  · have heq : row = (136 : Fin 567) := Fin.ext h136
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask136 136
      OMA.SevenNineBoolBridge.direct136Z
  · have heq : row = (137 : Fin 567) := Fin.ext h137
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask137 137
      OMA.SevenNineBoolBridge.direct137Z
  · have heq : row = (138 : Fin 567) := Fin.ext h138
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask138 138
      OMA.SevenNineBoolBridge.direct138Z
  · have heq : row = (139 : Fin 567) := Fin.ext h139
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask139 139
      OMA.SevenNineBoolBridge.direct139Z
  · have heq : row = (140 : Fin 567) := Fin.ext h140
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask140 140
      OMA.SevenNineBoolBridge.direct140Z
  · have heq : row = (141 : Fin 567) := Fin.ext h141
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask141 141
      OMA.SevenNineBoolBridge.direct141Z
  · have heq : row = (142 : Fin 567) := Fin.ext h142
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask142 142
      OMA.SevenNineBoolBridge.direct142Z
  · have heq : row = (143 : Fin 567) := Fin.ext h143
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask143 143
      OMA.SevenNineBoolBridge.direct143Z
  · have heq : row = (144 : Fin 567) := Fin.ext h144
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask144 144
      OMA.SevenNineBoolBridge.direct144Z
  · have heq : row = (145 : Fin 567) := Fin.ext h145
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask145 145
      OMA.SevenNineBoolBridge.direct145Z
  · have heq : row = (146 : Fin 567) := Fin.ext h146
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask146 146
      OMA.SevenNineBoolBridge.direct146Z
  · have heq : row = (147 : Fin 567) := Fin.ext h147
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask147 147
      OMA.SevenNineBoolBridge.direct147Z
  · have heq : row = (148 : Fin 567) := Fin.ext h148
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask148 148
      OMA.SevenNineBoolBridge.direct148Z
  · have heq : row = (149 : Fin 567) := Fin.ext h149
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask149 149
      OMA.SevenNineBoolBridge.direct149Z
  · have heq : row = (150 : Fin 567) := Fin.ext h150
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask150 150
      OMA.SevenNineBoolBridge.direct150Z
  · have heq : row = (151 : Fin 567) := Fin.ext h151
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask151 151
      OMA.SevenNineBoolBridge.direct151Z
  · have heq : row = (152 : Fin 567) := Fin.ext h152
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask152 152
      OMA.SevenNineBoolBridge.direct152Z
  · have heq : row = (153 : Fin 567) := Fin.ext h153
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask153 153
      OMA.SevenNineBoolBridge.direct153Z
  · have heq : row = (154 : Fin 567) := Fin.ext h154
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask154 154
      OMA.SevenNineBoolBridge.direct154Z
  · have heq : row = (155 : Fin 567) := Fin.ext h155
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask155 155
      OMA.SevenNineBoolBridge.direct155Z
  · have heq : row = (156 : Fin 567) := Fin.ext h156
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask156 156
      OMA.SevenNineBoolBridge.direct156Z
  · have heq : row = (157 : Fin 567) := Fin.ext h157
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask157 157
      OMA.SevenNineBoolBridge.direct157Z
  · have heq : row = (158 : Fin 567) := Fin.ext h158
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask158 158
      OMA.SevenNineBoolBridge.direct158Z
  · have heq : row = (159 : Fin 567) := Fin.ext h159
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask159 159
      OMA.SevenNineBoolBridge.direct159Z
  · have heq : row = (160 : Fin 567) := Fin.ext h160
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask160 160
      OMA.SevenNineBoolBridge.direct160Z
  · have heq : row = (161 : Fin 567) := Fin.ext h161
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask161 161
      OMA.SevenNineBoolBridge.direct161Z
