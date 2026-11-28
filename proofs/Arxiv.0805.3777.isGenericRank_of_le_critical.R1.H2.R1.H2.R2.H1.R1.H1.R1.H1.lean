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

def mask0 : ℕ := 0x200800031000c0000004007000000009003000108500000001040a0091070080820202d1200200000015510480008142160000000100141008000002000400086001000002888a000c3008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct0Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask0 i j k =
        if 81*i.val+9*j.val+k.val = 0 then 1 else 0 := by
  decide +kernel

def mask1 : ℕ := 0x200000031000c0000004007000000009003000108500000001040a0091070080820202d1200200000015510480008142160000000100141008000002000400086001000002888a000c3008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct1Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask1 i j k =
        if 81*i.val+9*j.val+k.val = 1 then 1 else 0 := by
  decide +kernel

def mask2 : ℕ := 0x5801000c3120921e2c4b58f1e3e880187750d070805028c25206835b0815055d1620c114d021c92000408428f80005d0ac4188701a3043ad0f26ec158810880400021000007c002e202522e0cdd3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct2Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask2 i j k =
        if 81*i.val+9*j.val+k.val = 2 then 1 else 0 := by
  decide +kernel

def mask3 : ℕ := 0x300400000000000000000290020140000000000000000000000000001a801000000000000000004800000000c4120000100035000050040000001880000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct3Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask3 i j k =
        if 81*i.val+9*j.val+k.val = 3 then 1 else 0 := by
  decide +kernel

def mask4 : ℕ := 0x360560a4bd18d104bc2348b9f3e384089e819605d05210145c77079780cf119c4b20e8be9283868022426ca8eb4901c2ac4b3d72023a528e9eb978ce33c0c30cd006bba27078ca8070c42328d524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct4Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask4 i j k =
        if 81*i.val+9*j.val+k.val = 4 then 1 else 0 := by
  decide +kernel

def mask5 : ℕ := 0x15c2e0ce0dc5adb31340108ce4355a668a1011420a802209286f48e098ca300cf39064d84d86502912226212943190ca8bd452140003110021beeb6c81782826c50160a82386409007808004074c7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct5Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask5 i j k =
        if 81*i.val+9*j.val+k.val = 5 then 1 else 0 := by
  decide +kernel

def mask6 : ℕ := 0x16223000000000a0004000a801002309d87024000a82400005081008800b0544020202120100405588080051081080f144e44002390015084d0800001005040208410001d00040062c0a012888980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct6Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask6 i j k =
        if 81*i.val+9*j.val+k.val = 6 then 1 else 0 := by
  decide +kernel

def mask7 : ℕ := 0x300480000000000000000290020140000000000000000000000000001a801000000000000000004800000000c4120000100035000050040000001880000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct7Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask7 i j k =
        if 81*i.val+9*j.val+k.val = 7 then 1 else 0 := by
  decide +kernel

def mask8 : ℕ := 0x84300400000000000000000290020140000000000000000000000000001a801000000000000000004800000000c5120000100035000050040000001880000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct8Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask8 i j k =
        if 81*i.val+9*j.val+k.val = 8 then 1 else 0 := by
  decide +kernel

def mask9 : ℕ := 0x201000031000c0000004007000000009003000108500000001040a0091070080820202d1200200000015510480008142160000000100141008000002000400086001000002888a000c0088b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct9Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask9 i j k =
        if 81*i.val+9*j.val+k.val = 9 then 1 else 0 := by
  decide +kernel

def mask10 : ℕ := 0x200000031000c0000004007000000009003000108500000001040a0091070080820202d1200200000015510480008142160000000100141008000002000400086001000002888a000c0088b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct10Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask10 i j k =
        if 81*i.val+9*j.val+k.val = 10 then 1 else 0 := by
  decide +kernel

def mask11 : ℕ := 0x580e0d0c00209a02a4cf58b021d7d011b7539071a04428c25295a9320135545932044119c227e92094c0513c395800849f2d8870243146c88f668c14a440882002021a28805c80e42c9011e3cd91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct11Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask11 i j k =
        if 81*i.val+9*j.val+k.val = 11 then 1 else 0 := by
  decide +kernel

def mask12 : ℕ := 0x3c2801e0ad18dd05bc01069c1343862036021420802610440ae6a5ac8433459b1522ec39d2a3068026a7f528834904a8994321720230010113ab97c83b92c248d61701b33049888a68a0018974c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct12Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask12 i j k =
        if 81*i.val+9*j.val+k.val = 12 then 1 else 0 := by
  decide +kernel

def mask13 : ℕ := 0x2a004000000835800000044000022003030200a8000000008040800044210c2208a0200220000000808110400008101544000022110141000000022000402086100000002088a0000000890000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct13Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask13 i j k =
        if 81*i.val+9*j.val+k.val = 13 then 1 else 0 := by
  decide +kernel

def mask14 : ℕ := 0x7d2900a0a998d31a90a9479953400540a250d621887610925a66cc2181525897190669b8e827269026a238ac8ae1003cb8232112304050ca9329d7c836d5c248d39512e3904420ca78600803fd05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct14Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask14 i j k =
        if 81*i.val+9*j.val+k.val = 14 then 1 else 0 := by
  decide +kernel

def mask15 : ℕ := 0x100000000000000010000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct15Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask15 i j k =
        if 81*i.val+9*j.val+k.val = 15 then 1 else 0 := by
  decide +kernel

def mask16 : ℕ := 0xf43a29e48c18c11b99395d1db9c006310ee3662580f3001054f3821c8ce68010cd016ca2c0ebaba026c2a008eae10406f0621d30210a62d40f8f98dd7f924b0cd110a822b8719ac650c300a8d526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct16Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask16 i j k =
        if 81*i.val+9*j.val+k.val = 16 then 1 else 0 := by
  decide +kernel

def mask17 : ℕ := 0x201000031000c0000004007000000009003000108500000001040a0091070080820202d120020000001551048000c142160000000100141008000002000400086001000002888a000c0088b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct17Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask17 i j k =
        if 81*i.val+9*j.val+k.val = 17 then 1 else 0 := by
  decide +kernel

def mask18 : ℕ := 0x2e61000000280004400004400000000801d005f80000000001020004b8648860042022000000000480811000000902154480a0005104480080001120036820849408400005628400a000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct18Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask18 i j k =
        if 81*i.val+9*j.val+k.val = 18 then 1 else 0 := by
  decide +kernel

def mask19 : ℕ := 0x2c61000000280004400004400000000801d005f80000000001020004b8648860042022000000000480811000000902154480a0005104480080001120036820849408400005628400a000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct19Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask19 i j k =
        if 81*i.val+9*j.val+k.val = 19 then 1 else 0 := by
  decide +kernel

def mask20 : ℕ := 0x20050cecacb04105bcc15b8510bab7a1b680445080660064d45637180e8a05810916a831480488c1a2c3b8086a1900801e4099112a6a62f60dc00adfbf924948d286b908546829ce10343269c165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct20Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask20 i j k =
        if 81*i.val+9*j.val+k.val = 20 then 1 else 0 := by
  decide +kernel

def mask21 : ℕ := 0x312c00000000000000042890420440000000000000000000000000001a801100000000000000008000000000c4200000100031000250040000001800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct21Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask21 i j k =
        if 81*i.val+9*j.val+k.val = 21 then 1 else 0 := by
  decide +kernel

def mask22 : ℕ := 0x58060d0c4058071e208b12b5a1d790c14451c060a81028c25284a312088411502228811bc0238920d4c1042c60500080be4d4c21066b46a8876f4804044080640482aa280051a00828f011e0d561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct22Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask22 i j k =
        if 81*i.val+9*j.val+k.val = 22 then 1 else 0 := by
  decide +kernel

def mask23 : ℕ := 0x106600031002800044000b2500230918802d005f8240000001142a00cb824806024202f120400409480d514c0a809164e4680a00041010900000010200248208584091800256284400010880042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct23Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask23 i j k =
        if 81*i.val+9*j.val+k.val = 23 then 1 else 0 := by
  decide +kernel

def mask24 : ℕ := 0x200004000000c1f24880185c22a8a609050420108000000000000280140451c0828a420124421200001cd11800008040d6000248e700404108000002000400082830000a80c218080e6204b0000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct24Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask24 i j k =
        if 81*i.val+9*j.val+k.val = 24 then 1 else 0 := by
  decide +kernel

def mask25 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct25Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask25 i j k =
        if 81*i.val+9*j.val+k.val = 25 then 1 else 0 := by
  decide +kernel

def mask26 : ℕ := 0x8000031000c0000004007000000049000800108400000001102210db030480820000d120020000001551049a000042160000000100008000000002c02000003001311800988c0007a01830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct26Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask26 i j k =
        if 81*i.val+9*j.val+k.val = 26 then 1 else 0 := by
  decide +kernel

def mask27 : ℕ := 0x2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000a000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct27Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask27 i j k =
        if 81*i.val+9*j.val+k.val = 27 then 1 else 0 := by
  decide +kernel

def mask28 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000a000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct28Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask28 i j k =
        if 81*i.val+9*j.val+k.val = 28 then 1 else 0 := by
  decide +kernel

def mask29 : ℕ := 0x408000031000c0000004a0700000000d0030001084000000011008009b070080820000d1200250000015510490800042160005000100000500000402000000002001000800988c0007a00830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct29Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask29 i j k =
        if 81*i.val+9*j.val+k.val = 29 then 1 else 0 := by
  decide +kernel

def mask30 : ℕ := 0x8000000310000000000000240000000428040000000000000902089080024040008202f020000000000d00040000910000000000000113000000001224040808600000108048980000000090042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct30Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask30 i j k =
        if 81*i.val+9*j.val+k.val = 30 then 1 else 0 := by
  decide +kernel

def mask31 : ℕ := 0x360d60acd8c0d804b02216a572a88440be031644580600f0805055930167518b6730cc8e4a02a8c13262751ce2e909be0d601db12a3a0227028684c936d5008c5507aa619478cbc210e5284a1a0e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct31Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask31 i j k =
        if 81*i.val+9*j.val+k.val = 31 then 1 else 0 := by
  decide +kernel

def mask32 : ℕ := 0x10e0c00310004348000441252300040930300002870000000934080081075042828a02d120000400481d40048580810080c00042201014100c000000000402484001820802c0908006c20080042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct32Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask32 i j k =
        if 81*i.val+9*j.val+k.val = 32 then 1 else 0 := by
  decide +kernel

def mask33 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct33Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask33 i j k =
        if 81*i.val+9*j.val+k.val = 33 then 1 else 0 := by
  decide +kernel

def mask34 : ℕ := 0x802a000000002800044000044000000403005000a8000000000040000031140820042022000000000480811000000810154480a00051010100000010200048208290000000242180000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct34Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask34 i j k =
        if 81*i.val+9*j.val+k.val = 34 then 1 else 0 := by
  decide +kernel

def mask35 : ℕ := 0x121060c000000083480000e15523000400302800120240000008202a005a0450c2008a020000025400480811001500840686c00542211040850c000012003602486000860000480e8040c20830000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct35Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask35 i j k =
        if 81*i.val+9*j.val+k.val = 35 then 1 else 0 := by
  decide +kernel

def mask36 : ℕ := 0x8000031000c0000004007000000009003000108400000001040a0091070080820202d1200200000015510480008142160000000100141000000002000400086001000002888a0007a008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct36Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask36 i j k =
        if 81*i.val+9*j.val+k.val = 36 then 1 else 0 := by
  decide +kernel

def mask37 : ℕ := 0x31000c0000004007000000009003000108400000001040a0091070080820202d1200200000015510480008142160000000100141000000002000400086001000002888a0007a008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct37Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask37 i j k =
        if 81*i.val+9*j.val+k.val = 37 then 1 else 0 := by
  decide +kernel

def mask38 : ℕ := 0x28250d0412d1011c84811039f2b6200023004031882010a25e273836850821111c10a03c3884a970046180a421580d043c233c6207004281856254008003e3c48410aa622400086868ed28c29be3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct38Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask38 i j k =
        if 81*i.val+9*j.val+k.val = 38 then 1 else 0 := by
  decide +kernel

def mask39 : ℕ := 0x4010000000000000000000000000100000000000000000000000000000000000000000000000001000000001000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct39Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask39 i j k =
        if 81*i.val+9*j.val+k.val = 39 then 1 else 0 := by
  decide +kernel

def mask40 : ℕ := 0x2a004000000835800000044000022003030200a8000000008040800044210c2208a0200200000000808110400008101544000022110141000000022000402086100000002088a0000000890000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct40Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask40 i j k =
        if 81*i.val+9*j.val+k.val = 40 then 1 else 0 := by
  decide +kernel

def mask41 : ℕ := 0x200000031000c0000000085222000009003000108000000001040a0091070080820242c3000200000011d10c00008140d60000000100141008000002000400086010000002888a000e6208b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct41Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask41 i j k =
        if 81*i.val+9*j.val+k.val = 41 then 1 else 0 := by
  decide +kernel

def mask42 : ℕ := 0x200000031000c0000280185222120009011800108000000001002000d1020080820242c3000208000011d10c00008040d60001200100418008000002003400086030040a00888a000e620830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct42Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask42 i j k =
        if 81*i.val+9*j.val+k.val = 42 then 1 else 0 := by
  decide +kernel

def mask43 : ℕ := 0x4050000000000000000000000000100000000000000000000000000000000000000000000000001000000010000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct43Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask43 i j k =
        if 81*i.val+9*j.val+k.val = 43 then 1 else 0 := by
  decide +kernel

def mask44 : ℕ := 0x4010000000000000000000000000100000000000000000000000000000000000000000000000001000000001000020000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct44Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask44 i j k =
        if 81*i.val+9*j.val+k.val = 44 then 1 else 0 := by
  decide +kernel

def mask45 : ℕ := 0x2e010000000834800000044000000003028000a8000000008002a00400610c2008a02000000000048081100000080015440000221104080080000120036024861000400001888800a000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct45Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask45 i j k =
        if 81*i.val+9*j.val+k.val = 45 then 1 else 0 := by
  decide +kernel

def mask46 : ℕ := 0x6a000000000834800000044000000003028000a8000000008002a00400610c2008a02000000000048081100000080015440000221104080080000120036024861000400001888800a000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct46Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask46 i j k =
        if 81*i.val+9*j.val+k.val = 46 then 1 else 0 := by
  decide +kernel

def mask47 : ℕ := 0x4d2c600424308f36240a108d828381488fd0c0355024203686b5581784b451464212a5ba488485100440193c610009ae58022830326a030d1312ba06a813e204849208c2a41462ea680000a03a42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct47Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask47 i j k =
        if 81*i.val+9*j.val+k.val = 47 then 1 else 0 := by
  decide +kernel

def mask48 : ℕ := 0x3100000000000002400000000382c00000000000001042890c2054040008000f020000000000d00041a801100000000000000008000000000e0200000100031108250040000001800042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct48Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask48 i j k =
        if 81*i.val+9*j.val+k.val = 48 then 1 else 0 := by
  decide +kernel

def mask49 : ℕ := 0x101c844000000000000000015000000000000080000000301d040400c002000000000000000000000000000080a0224000400000001000000804048000000004a82c000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct49Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask49 i j k =
        if 81*i.val+9*j.val+k.val = 49 then 1 else 0 := by
  decide +kernel

def mask50 : ℕ := 0x661000000240004400037522230911801d004f02400000001020005a8548868040402024420409481c80400a80102023680a000510048008000100002082003850918000ceb0440e630030000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct50Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask50 i j k =
        if 81*i.val+9*j.val+k.val = 50 then 1 else 0 := by
  decide +kernel

def mask51 : ℕ := 0x403100001f2488000240068a60005342000000000000104088085035140008800d020400000000d0014000001000000036926000101000000000000000048000000025a800800000c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct51Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask51 i j k =
        if 81*i.val+9*j.val+k.val = 51 then 1 else 0 := by
  decide +kernel

def mask52 : ℕ := 0x101c844000000000000000015000000000000080000000301d0404008002000000000000000000000000000080a0224000400000001000000804048000000004a82c000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct52Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask52 i j k =
        if 81*i.val+9*j.val+k.val = 52 then 1 else 0 := by
  decide +kernel

def mask53 : ℕ := 0x8000031000c0000004007000000049000800108400000001102210db030480820000d120020000001551049a000042160000000100008000000002c02000003001381400988c0007a01830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct53Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask53 i j k =
        if 81*i.val+9*j.val+k.val = 53 then 1 else 0 := by
  decide +kernel

def mask54 : ℕ := 0x266100310024000440400340000000d8005004f04000000011000009a854806824000f120020000481d40048000106342480a000410040008000100000082002841800000ceb0400da00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct54Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask54 i j k =
        if 81*i.val+9*j.val+k.val = 54 then 1 else 0 := by
  decide +kernel

def mask55 : ℕ := 0x66100310024000440400340000000d8005004f04000000011000009a854806824000f120020000481d40048000106342480a000410040008000100000082002841800000ceb0400da00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct55Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask55 i j k =
        if 81*i.val+9*j.val+k.val = 55 then 1 else 0 := by
  decide +kernel

def mask56 : ℕ := 0x82001e8c9404019384048fe6201b7a195800461085228c6027105848b822490110a080c50c021b1a6a238ac4b410d842263a5a1206a150288a25edf3e958acc5696136a7069208678c310ab5a86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct56Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask56 i j k =
        if 81*i.val+9*j.val+k.val = 56 then 1 else 0 := by
  decide +kernel

def mask57 : ℕ := 0x100000000000000008020a10020300000002020000000000000000001a808100000000000001124000000002c41608087000350000088e0000001810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct57Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask57 i j k =
        if 81*i.val+9*j.val+k.val = 57 then 1 else 0 := by
  decide +kernel

def mask58 : ℕ := 0x180a01a0e8584d04bce24de1234ab5c986800621205220a682d7962001de75801336881ce8212881e687bd288be90d90f66c85322a6b00160a8d229b3a85896c5787b2e9943120843c8111cb0ca5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct58Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask58 i j k =
        if 81*i.val+9*j.val+k.val = 58 then 1 else 0 := by
  decide +kernel

def mask59 : ℕ := 0x7d216ca0a998cf0614ed049951723481b9510624582210925ae4c48185fa0913510ae9bae8212690b6a739280211013afe69a160030050a293e9d7d816d7ca4cd21103db104c4a66380c3883fd05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct59Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask59 i j k =
        if 81*i.val+9*j.val+k.val = 59 then 1 else 0 := by
  decide +kernel

def mask60 : ℕ := 0x16223000044c20a0004200e9090003989c701c000a82408000481020804b0144020202130004005219080051081080d944e4e00009001111998936001005240208410011980040062c0e218880000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct60Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask60 i j k =
        if 81*i.val+9*j.val+k.val = 60 then 1 else 0 := by
  decide +kernel

def mask61 : ℕ := 0x2a000031002800000000060000000403005000a800000000904000080034882000202d020000000480511040000810154400000051010100000010200048208290000000242180000000090042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct61Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask61 i j k =
        if 81*i.val+9*j.val+k.val = 61 then 1 else 0 := by
  decide +kernel

def mask62 : ℕ := 0x402c0d4044c20e03a82805e0001792a95453020080040800040200a100f0141008000510120601418401491001f801946a42007520601040914760010c50000405930a28a80ca04a40a811400000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct62Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask62 i j k =
        if 81*i.val+9*j.val+k.val = 62 then 1 else 0 := by
  decide +kernel

def mask63 : ℕ := 0x2a000000000834800000044000000003028000a8000000008002a00400610c2008a020000000000480811000000800154400002211040800000001200360248610004000018888000000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct63Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask63 i j k =
        if 81*i.val+9*j.val+k.val = 63 then 1 else 0 := by
  decide +kernel

def mask64 : ℕ := 0x6a000000000834800000044000000003028000a8000000008002a00400610c2008a020000000000480811000000800154400002211040800000001200360248610004000018888000000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct64Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask64 i j k =
        if 81*i.val+9*j.val+k.val = 64 then 1 else 0 := by
  decide +kernel

def mask65 : ℕ := 0x4d24600415308336240a59c8028381481fd140345870203686a410b78904614e4a32a5b75a84a01004414c2c280809ba38722860327a03310a06ba478810c20486921882243ceb0a6863002b3a00
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct65Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask65 i j k =
        if 81*i.val+9*j.val+k.val = 65 then 1 else 0 := by
  decide +kernel

def mask66 : ℕ := 0x100000000000000008020a00020300000002020000000000000000001a808100000000000001124000000002c41608087000350000088e0000001810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct66Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask66 i j k =
        if 81*i.val+9*j.val+k.val = 66 then 1 else 0 := by
  decide +kernel

def mask67 : ℕ := 0x260d60acd8c0c818346216a572a88440be024644580600f080d055930156648f63300c8c4a02a8c13262751ce2e909be0d609d11087a0267028684d936d508885187aa61947d62ce10e528ca1a0e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct67Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask67 i j k =
        if 81*i.val+9*j.val+k.val = 67 then 1 else 0 := by
  decide +kernel

def mask68 : ℕ := 0x22086c003100101c84404425001231c18b02d004d8400000009242800db8218c4420a42e3004200090001c0448f009120a3a80a0225001090040001000024804878511388020e20c4490100b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct68Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask68 i j k =
        if 81*i.val+9*j.val+k.val = 68 then 1 else 0 := by
  decide +kernel

def mask69 : ℕ := 0x400000403100001f2488000240068b60005342000000000000104088085035140008800d020400000000d0014000001000000032926000101000000000000000048000000025a800800000c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct69Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask69 i j k =
        if 81*i.val+9*j.val+k.val = 69 then 1 else 0 := by
  decide +kernel

def mask70 : ℕ := 0x2a000000000834800000044000000003028000a8000000008002a00400610c2008a02000000000048081100000080015440000221104080000000120036024861000400001888c000000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct70Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask70 i j k =
        if 81*i.val+9*j.val+k.val = 70 then 1 else 0 := by
  decide +kernel

def mask71 : ℕ := 0x210e0c003100043480004e12523000409301800028700000009342210c1035442828a02d120005400481d40048f00810080c00542201014950c000000c02402485001ba1402c0908006c21080042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct71Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask71 i j k =
        if 81*i.val+9*j.val+k.val = 71 then 1 else 0 := by
  decide +kernel

def mask72 : ℕ := 0x22e000080000834800000044000000003028000a8000000008002a00400610c2008a02000000000048081100000080015440000221104080080000120036028c61000400001888800a000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct72Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask72 i j k =
        if 81*i.val+9*j.val+k.val = 72 then 1 else 0 := by
  decide +kernel

def mask73 : ℕ := 0x2ae000080000834800000044000000003028000a8000000008002a00400610c2008a02000000000048081100000080015440000221104080080000120036028c61000400001888800a000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct73Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask73 i j k =
        if 81*i.val+9*j.val+k.val = 73 then 1 else 0 := by
  decide +kernel

def mask74 : ℕ := 0x492c600424300f36240a108d828381488fd0c0355024203686b5581784b451464212a5ba488485100440193c610009ae58022830326a030d1312ba06a813e204849208c2a41462ea680000a03a42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct74Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask74 i j k =
        if 81*i.val+9*j.val+k.val = 74 then 1 else 0 := by
  decide +kernel

def mask75 : ℕ := 0x800000400000000000100000080000000100020000000c4000082900400100000000000000080000040000020000000000008000000324782000001000320800000004000000000100000080044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct75Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask75 i j k =
        if 81*i.val+9*j.val+k.val = 75 then 1 else 0 := by
  decide +kernel

def mask76 : ℕ := 0x1402200000002060004004283000000409701c001a05400005081420205a02400282005101242286100014c8d89a00104342f000005016488583100002002002003101000a02c88c0402200038980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct76Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask76 i j k =
        if 81*i.val+9*j.val+k.val = 76 then 1 else 0 := by
  decide +kernel

def mask77 : ℕ := 0x1402200000002060004004283000000409701c001a05400005081420205a02400282005101242286100014c8589a00104342f000005016488583100002002002003101000a02c88c0402200038980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct77Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask77 i j k =
        if 81*i.val+9*j.val+k.val = 77 then 1 else 0 := by
  decide +kernel

def mask78 : ℕ := 0x4200004000000c1f24880185c227ab609050420108000000000000280140451c0828a420124421200001cd11800008040d60402082700404108000002000400082830000a80c218080e6204b0000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct78Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask78 i j k =
        if 81*i.val+9*j.val+k.val = 78 then 1 else 0 := by
  decide +kernel

def mask79 : ℕ := 0x220004400000000000000401100000000000500000020010208000002120000000000400000000000910000000a0004060d4000000102000480082800000000020a0000000898980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct79Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask79 i j k =
        if 81*i.val+9*j.val+k.val = 79 then 1 else 0 := by
  decide +kernel

def mask80 : ℕ := 0x200a6d00b100240004404e12523000409802d00578700000001242810ca830c06824202f120005400481d4004bb80912080dc12600410109504000100c02482cc78413318028e30400cc21090042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct80Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask80 i j k =
        if 81*i.val+9*j.val+k.val = 80 then 1 else 0 := by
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
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  change ∀ row : Fin 567, (row.val < 81) →
    ∃ v : Fin 625 → ℤ,
      (OMA.SevenNineBoolBridge.packedA.map
        (Int.castRingHom (ZMod 2))).mulVec
        (fun c => (v c : ZMod 2)) =
      fun r => if r = row then 1 else 0
  intro row hr
  have cases :       row.val = 0 ∨
      row.val = 1 ∨
      row.val = 2 ∨
      row.val = 3 ∨
      row.val = 4 ∨
      row.val = 5 ∨
      row.val = 6 ∨
      row.val = 7 ∨
      row.val = 8 ∨
      row.val = 9 ∨
      row.val = 10 ∨
      row.val = 11 ∨
      row.val = 12 ∨
      row.val = 13 ∨
      row.val = 14 ∨
      row.val = 15 ∨
      row.val = 16 ∨
      row.val = 17 ∨
      row.val = 18 ∨
      row.val = 19 ∨
      row.val = 20 ∨
      row.val = 21 ∨
      row.val = 22 ∨
      row.val = 23 ∨
      row.val = 24 ∨
      row.val = 25 ∨
      row.val = 26 ∨
      row.val = 27 ∨
      row.val = 28 ∨
      row.val = 29 ∨
      row.val = 30 ∨
      row.val = 31 ∨
      row.val = 32 ∨
      row.val = 33 ∨
      row.val = 34 ∨
      row.val = 35 ∨
      row.val = 36 ∨
      row.val = 37 ∨
      row.val = 38 ∨
      row.val = 39 ∨
      row.val = 40 ∨
      row.val = 41 ∨
      row.val = 42 ∨
      row.val = 43 ∨
      row.val = 44 ∨
      row.val = 45 ∨
      row.val = 46 ∨
      row.val = 47 ∨
      row.val = 48 ∨
      row.val = 49 ∨
      row.val = 50 ∨
      row.val = 51 ∨
      row.val = 52 ∨
      row.val = 53 ∨
      row.val = 54 ∨
      row.val = 55 ∨
      row.val = 56 ∨
      row.val = 57 ∨
      row.val = 58 ∨
      row.val = 59 ∨
      row.val = 60 ∨
      row.val = 61 ∨
      row.val = 62 ∨
      row.val = 63 ∨
      row.val = 64 ∨
      row.val = 65 ∨
      row.val = 66 ∨
      row.val = 67 ∨
      row.val = 68 ∨
      row.val = 69 ∨
      row.val = 70 ∨
      row.val = 71 ∨
      row.val = 72 ∨
      row.val = 73 ∨
      row.val = 74 ∨
      row.val = 75 ∨
      row.val = 76 ∨
      row.val = 77 ∨
      row.val = 78 ∨
      row.val = 79 ∨
      row.val = 80 := by omega
  rcases cases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51 | h52 | h53 | h54 | h55 | h56 | h57 | h58 | h59 | h60 | h61 | h62 | h63 | h64 | h65 | h66 | h67 | h68 | h69 | h70 | h71 | h72 | h73 | h74 | h75 | h76 | h77 | h78 | h79 | h80
  · have heq : row = (0 : Fin 567) := Fin.ext h0
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask0 0
      OMA.SevenNineBoolBridge.direct0Z
  · have heq : row = (1 : Fin 567) := Fin.ext h1
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask1 1
      OMA.SevenNineBoolBridge.direct1Z
  · have heq : row = (2 : Fin 567) := Fin.ext h2
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask2 2
      OMA.SevenNineBoolBridge.direct2Z
  · have heq : row = (3 : Fin 567) := Fin.ext h3
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask3 3
      OMA.SevenNineBoolBridge.direct3Z
  · have heq : row = (4 : Fin 567) := Fin.ext h4
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask4 4
      OMA.SevenNineBoolBridge.direct4Z
  · have heq : row = (5 : Fin 567) := Fin.ext h5
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask5 5
      OMA.SevenNineBoolBridge.direct5Z
  · have heq : row = (6 : Fin 567) := Fin.ext h6
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask6 6
      OMA.SevenNineBoolBridge.direct6Z
  · have heq : row = (7 : Fin 567) := Fin.ext h7
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask7 7
      OMA.SevenNineBoolBridge.direct7Z
  · have heq : row = (8 : Fin 567) := Fin.ext h8
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask8 8
      OMA.SevenNineBoolBridge.direct8Z
  · have heq : row = (9 : Fin 567) := Fin.ext h9
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask9 9
      OMA.SevenNineBoolBridge.direct9Z
  · have heq : row = (10 : Fin 567) := Fin.ext h10
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask10 10
      OMA.SevenNineBoolBridge.direct10Z
  · have heq : row = (11 : Fin 567) := Fin.ext h11
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask11 11
      OMA.SevenNineBoolBridge.direct11Z
  · have heq : row = (12 : Fin 567) := Fin.ext h12
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask12 12
      OMA.SevenNineBoolBridge.direct12Z
  · have heq : row = (13 : Fin 567) := Fin.ext h13
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask13 13
      OMA.SevenNineBoolBridge.direct13Z
  · have heq : row = (14 : Fin 567) := Fin.ext h14
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask14 14
      OMA.SevenNineBoolBridge.direct14Z
  · have heq : row = (15 : Fin 567) := Fin.ext h15
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask15 15
      OMA.SevenNineBoolBridge.direct15Z
  · have heq : row = (16 : Fin 567) := Fin.ext h16
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask16 16
      OMA.SevenNineBoolBridge.direct16Z
  · have heq : row = (17 : Fin 567) := Fin.ext h17
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask17 17
      OMA.SevenNineBoolBridge.direct17Z
  · have heq : row = (18 : Fin 567) := Fin.ext h18
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask18 18
      OMA.SevenNineBoolBridge.direct18Z
  · have heq : row = (19 : Fin 567) := Fin.ext h19
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask19 19
      OMA.SevenNineBoolBridge.direct19Z
  · have heq : row = (20 : Fin 567) := Fin.ext h20
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask20 20
      OMA.SevenNineBoolBridge.direct20Z
  · have heq : row = (21 : Fin 567) := Fin.ext h21
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask21 21
      OMA.SevenNineBoolBridge.direct21Z
  · have heq : row = (22 : Fin 567) := Fin.ext h22
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask22 22
      OMA.SevenNineBoolBridge.direct22Z
  · have heq : row = (23 : Fin 567) := Fin.ext h23
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask23 23
      OMA.SevenNineBoolBridge.direct23Z
  · have heq : row = (24 : Fin 567) := Fin.ext h24
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask24 24
      OMA.SevenNineBoolBridge.direct24Z
  · have heq : row = (25 : Fin 567) := Fin.ext h25
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask25 25
      OMA.SevenNineBoolBridge.direct25Z
  · have heq : row = (26 : Fin 567) := Fin.ext h26
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask26 26
      OMA.SevenNineBoolBridge.direct26Z
  · have heq : row = (27 : Fin 567) := Fin.ext h27
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask27 27
      OMA.SevenNineBoolBridge.direct27Z
  · have heq : row = (28 : Fin 567) := Fin.ext h28
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask28 28
      OMA.SevenNineBoolBridge.direct28Z
  · have heq : row = (29 : Fin 567) := Fin.ext h29
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask29 29
      OMA.SevenNineBoolBridge.direct29Z
  · have heq : row = (30 : Fin 567) := Fin.ext h30
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask30 30
      OMA.SevenNineBoolBridge.direct30Z
  · have heq : row = (31 : Fin 567) := Fin.ext h31
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask31 31
      OMA.SevenNineBoolBridge.direct31Z
  · have heq : row = (32 : Fin 567) := Fin.ext h32
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask32 32
      OMA.SevenNineBoolBridge.direct32Z
  · have heq : row = (33 : Fin 567) := Fin.ext h33
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask33 33
      OMA.SevenNineBoolBridge.direct33Z
  · have heq : row = (34 : Fin 567) := Fin.ext h34
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask34 34
      OMA.SevenNineBoolBridge.direct34Z
  · have heq : row = (35 : Fin 567) := Fin.ext h35
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask35 35
      OMA.SevenNineBoolBridge.direct35Z
  · have heq : row = (36 : Fin 567) := Fin.ext h36
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask36 36
      OMA.SevenNineBoolBridge.direct36Z
  · have heq : row = (37 : Fin 567) := Fin.ext h37
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask37 37
      OMA.SevenNineBoolBridge.direct37Z
  · have heq : row = (38 : Fin 567) := Fin.ext h38
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask38 38
      OMA.SevenNineBoolBridge.direct38Z
  · have heq : row = (39 : Fin 567) := Fin.ext h39
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask39 39
      OMA.SevenNineBoolBridge.direct39Z
  · have heq : row = (40 : Fin 567) := Fin.ext h40
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask40 40
      OMA.SevenNineBoolBridge.direct40Z
  · have heq : row = (41 : Fin 567) := Fin.ext h41
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask41 41
      OMA.SevenNineBoolBridge.direct41Z
  · have heq : row = (42 : Fin 567) := Fin.ext h42
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask42 42
      OMA.SevenNineBoolBridge.direct42Z
  · have heq : row = (43 : Fin 567) := Fin.ext h43
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask43 43
      OMA.SevenNineBoolBridge.direct43Z
  · have heq : row = (44 : Fin 567) := Fin.ext h44
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask44 44
      OMA.SevenNineBoolBridge.direct44Z
  · have heq : row = (45 : Fin 567) := Fin.ext h45
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask45 45
      OMA.SevenNineBoolBridge.direct45Z
  · have heq : row = (46 : Fin 567) := Fin.ext h46
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask46 46
      OMA.SevenNineBoolBridge.direct46Z
  · have heq : row = (47 : Fin 567) := Fin.ext h47
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask47 47
      OMA.SevenNineBoolBridge.direct47Z
  · have heq : row = (48 : Fin 567) := Fin.ext h48
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask48 48
      OMA.SevenNineBoolBridge.direct48Z
  · have heq : row = (49 : Fin 567) := Fin.ext h49
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask49 49
      OMA.SevenNineBoolBridge.direct49Z
  · have heq : row = (50 : Fin 567) := Fin.ext h50
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask50 50
      OMA.SevenNineBoolBridge.direct50Z
  · have heq : row = (51 : Fin 567) := Fin.ext h51
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask51 51
      OMA.SevenNineBoolBridge.direct51Z
  · have heq : row = (52 : Fin 567) := Fin.ext h52
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask52 52
      OMA.SevenNineBoolBridge.direct52Z
  · have heq : row = (53 : Fin 567) := Fin.ext h53
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask53 53
      OMA.SevenNineBoolBridge.direct53Z
  · have heq : row = (54 : Fin 567) := Fin.ext h54
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask54 54
      OMA.SevenNineBoolBridge.direct54Z
  · have heq : row = (55 : Fin 567) := Fin.ext h55
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask55 55
      OMA.SevenNineBoolBridge.direct55Z
  · have heq : row = (56 : Fin 567) := Fin.ext h56
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask56 56
      OMA.SevenNineBoolBridge.direct56Z
  · have heq : row = (57 : Fin 567) := Fin.ext h57
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask57 57
      OMA.SevenNineBoolBridge.direct57Z
  · have heq : row = (58 : Fin 567) := Fin.ext h58
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask58 58
      OMA.SevenNineBoolBridge.direct58Z
  · have heq : row = (59 : Fin 567) := Fin.ext h59
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask59 59
      OMA.SevenNineBoolBridge.direct59Z
  · have heq : row = (60 : Fin 567) := Fin.ext h60
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask60 60
      OMA.SevenNineBoolBridge.direct60Z
  · have heq : row = (61 : Fin 567) := Fin.ext h61
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask61 61
      OMA.SevenNineBoolBridge.direct61Z
  · have heq : row = (62 : Fin 567) := Fin.ext h62
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask62 62
      OMA.SevenNineBoolBridge.direct62Z
  · have heq : row = (63 : Fin 567) := Fin.ext h63
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask63 63
      OMA.SevenNineBoolBridge.direct63Z
  · have heq : row = (64 : Fin 567) := Fin.ext h64
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask64 64
      OMA.SevenNineBoolBridge.direct64Z
  · have heq : row = (65 : Fin 567) := Fin.ext h65
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask65 65
      OMA.SevenNineBoolBridge.direct65Z
  · have heq : row = (66 : Fin 567) := Fin.ext h66
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask66 66
      OMA.SevenNineBoolBridge.direct66Z
  · have heq : row = (67 : Fin 567) := Fin.ext h67
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask67 67
      OMA.SevenNineBoolBridge.direct67Z
  · have heq : row = (68 : Fin 567) := Fin.ext h68
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask68 68
      OMA.SevenNineBoolBridge.direct68Z
  · have heq : row = (69 : Fin 567) := Fin.ext h69
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask69 69
      OMA.SevenNineBoolBridge.direct69Z
  · have heq : row = (70 : Fin 567) := Fin.ext h70
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask70 70
      OMA.SevenNineBoolBridge.direct70Z
  · have heq : row = (71 : Fin 567) := Fin.ext h71
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask71 71
      OMA.SevenNineBoolBridge.direct71Z
  · have heq : row = (72 : Fin 567) := Fin.ext h72
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask72 72
      OMA.SevenNineBoolBridge.direct72Z
  · have heq : row = (73 : Fin 567) := Fin.ext h73
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask73 73
      OMA.SevenNineBoolBridge.direct73Z
  · have heq : row = (74 : Fin 567) := Fin.ext h74
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask74 74
      OMA.SevenNineBoolBridge.direct74Z
  · have heq : row = (75 : Fin 567) := Fin.ext h75
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask75 75
      OMA.SevenNineBoolBridge.direct75Z
  · have heq : row = (76 : Fin 567) := Fin.ext h76
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask76 76
      OMA.SevenNineBoolBridge.direct76Z
  · have heq : row = (77 : Fin 567) := Fin.ext h77
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask77 77
      OMA.SevenNineBoolBridge.direct77Z
  · have heq : row = (78 : Fin 567) := Fin.ext h78
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask78 78
      OMA.SevenNineBoolBridge.direct78Z
  · have heq : row = (79 : Fin 567) := Fin.ext h79
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask79 79
      OMA.SevenNineBoolBridge.direct79Z
  · have heq : row = (80 : Fin 567) := Fin.ext h80
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask80 80
      OMA.SevenNineBoolBridge.direct80Z
