import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1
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

private def packedA : Matrix (Fin 567) (Fin 625) ℤ :=
  fun r c => tangent (rowEquiv.symm r) (colEquiv.symm c)

private instance : DecidableEq (ZMod 2) := ZMod.decidableEq 2

private def mask486 : ℕ := 0x2000000000000008100800000000000000000000000000000000000000102000000000000000000000000000000000000000000008300000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct486Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask486 i j k =
        if 81*i.val+9*j.val+k.val = 486 then 1 else 0 := by
  decide +kernel

private def mask487 : ℕ := 0x1000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct487Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask487 i j k =
        if 81*i.val+9*j.val+k.val = 487 then 1 else 0 := by
  decide +kernel

private def mask488 : ℕ := 0x69296ce8b9c04e1b904b484a123416e939508465d042194106e705e5883e54c74b040d16708008d1a6a3a1340b19092e4642b5710400104e0fc6b49916858b4c5614b15a387d4a04783432c9108d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct488Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask488 i j k =
        if 81*i.val+9*j.val+k.val = 488 then 1 else 0 := by
  decide +kernel

private def mask489 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct489Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask489 i j k =
        if 81*i.val+9*j.val+k.val = 489 then 1 else 0 := by
  decide +kernel

private def mask490 : ℕ := 0x550e600865989b02a4ca5f95434881008c5310447070280550924203010d14587a0265a2aa252c204400c938c8a00986ad6d9403383160d21c3b42510c01e9208303b94140314204042101c38fa6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct490Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask490 i j k =
        if 81*i.val+9*j.val+k.val = 490 then 1 else 0 := by
  decide +kernel

private def mask491 : ℕ := 0x1000000002000000002200000000000000000000000000000000000000000000808000000000000000000000000000000000000000880000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct491Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask491 i j k =
        if 81*i.val+9*j.val+k.val = 491 then 1 else 0 := by
  decide +kernel

private def mask492 : ℕ := 0x200002000001c04b4200187622082229010910108000000000042082540310c0828a420124020800201cd10800008940d6000222230010d008000002003440086010040a12888a000e620c30000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct492Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask492 i j k =
        if 81*i.val+9*j.val+k.val = 492 then 1 else 0 := by
  decide +kernel

private def mask493 : ℕ := 0x2000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct493Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask493 i j k =
        if 81*i.val+9*j.val+k.val = 493 then 1 else 0 := by
  decide +kernel

private def mask494 : ℕ := 0x8286df4ecc04a1b8861033d22b11cba885083245a06c8c4054382da2148249860240d220042a1bcb6c08501a2180b9226f9898b2410025a126270913418280cc016023e9424c3c6d4ac30020044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct494Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask494 i j k =
        if 81*i.val+9*j.val+k.val = 494 then 1 else 0 := by
  decide +kernel

private def mask495 : ℕ := 0x201000031000c000000400700000000d00300010850000000100080091070080820002d1200200000015510480000042160000000100000008000002000000096001000000888a000c008830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct495Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask495 i j k =
        if 81*i.val+9*j.val+k.val = 495 then 1 else 0 := by
  decide +kernel

private def mask496 : ℕ := 0x1000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct496Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask496 i j k =
        if 81*i.val+9*j.val+k.val = 496 then 1 else 0 := by
  decide +kernel

private def mask497 : ℕ := 0x69296ce889004e1b904b484a123416e939508465d042194106e305e5883e54c74b040d9a40c008d1a6a3a1340b19092e4642b571040a104e0fc6b49916858b4c5614b15a387d4a04783432c91a0f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct497Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask497 i j k =
        if 81*i.val+9*j.val+k.val = 497 then 1 else 0 := by
  decide +kernel

private def mask498 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct498Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask498 i j k =
        if 81*i.val+9*j.val+k.val = 498 then 1 else 0 := by
  decide +kernel

private def mask499 : ℕ := 0x5c060d0c74589702a4e812b521d790c1e4d09060a8101145061481d20cb40c5726204184ca638c20d4e1042c205000a8be4d8803242102089169cd540442886000020a288004090428f011602483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct499Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask499 i j k =
        if 81*i.val+9*j.val+k.val = 499 then 1 else 0 := by
  decide +kernel

private def mask500 : ℕ := 0x10a0460e8fd02480710cb062a7000063d2e518465d202489702e5072098ae51936700ac2748020c803222231103e1053a00c0b5430600040c0781f5983b804948d104ab333070cb8c38a0010810c9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct500Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask500 i j k =
        if 81*i.val+9*j.val+k.val = 500 then 1 else 0 := by
  decide +kernel

private def mask501 : ℕ := 0x44c200001428041080060e020002810000008800544002800450400000000010104402084000000100000280000a000e140044c801076008000200000000010481000000804100008980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct501Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask501 i j k =
        if 81*i.val+9*j.val+k.val = 501 then 1 else 0 := by
  decide +kernel

private def mask502 : ℕ := 0x800000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct502Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask502 i j k =
        if 81*i.val+9*j.val+k.val = 502 then 1 else 0 := by
  decide +kernel

private def mask503 : ℕ := 0x201000031000c000000400700000000d00300010850000000100080091070080820002d1200200000015510480100042160000000100000008000002000000096001000000888a000c008830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct503Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask503 i j k =
        if 81*i.val+9*j.val+k.val = 503 then 1 else 0 := by
  decide +kernel

private def mask504 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8091064080820000d1200200000015510480001142160000000100000000000002000000002001000002c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct504Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask504 i j k =
        if 81*i.val+9*j.val+k.val = 504 then 1 else 0 := by
  decide +kernel

private def mask505 : ℕ := 0x661000000280004400494422000000801d005f80400000001020005b86488600420220000200004808110000009021d6c80a0005104480080001120036820848408400005628404a420800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct505Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask505 i j k =
        if 81*i.val+9*j.val+k.val = 505 then 1 else 0 := by
  decide +kernel

private def mask506 : ℕ := 0x310000000000000000000000000000000000000000040000000000000000000c400000000000000000000000000000000000000000000000000000000000000000000000000000000002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct506Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask506 i j k =
        if 81*i.val+9*j.val+k.val = 506 then 1 else 0 := by
  decide +kernel

private def mask507 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct507Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask507 i j k =
        if 81*i.val+9*j.val+k.val = 507 then 1 else 0 := by
  decide +kernel

private def mask508 : ℕ := 0x310000000000000000000000000000000000000000100000000000000000000c400000000000000000000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct508Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask508 i j k =
        if 81*i.val+9*j.val+k.val = 508 then 1 else 0 := by
  decide +kernel

private def mask509 : ℕ := 0x40236c4075c01603a4e80330501883689c51d20578300800041202001ce830d06824011e22020c600081d40040580492240fa0203821100891e2611120520824041700210808c2ae405002c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct509Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask509 i j k =
        if 81*i.val+9*j.val+k.val = 509 then 1 else 0 := by
  decide +kernel

private def mask510 : ℕ := 0x200004000000c1f24880185c22a8a609050420108000000000000282140451c0828a420124421200001cd11800008040d6000268e700404108000002000400082830000a80c218080e6204b0000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct510Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask510 i j k =
        if 81*i.val+9*j.val+k.val = 510 then 1 else 0 := by
  decide +kernel

private def mask511 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct511Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask511 i j k =
        if 81*i.val+9*j.val+k.val = 511 then 1 else 0 := by
  decide +kernel

private def mask512 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8899064080820000d1200200000015510480801142160000000100000000000002000000002001000002c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct512Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask512 i j k =
        if 81*i.val+9*j.val+k.val = 512 then 1 else 0 := by
  decide +kernel

private def mask513 : ℕ := 0x1144c003100240004404073423231c083025001c35000000010408009284080a824000f120600009481d40448b80010720c80a00041005400c0001140012820058401780021e804006c308a0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct513Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask513 i j k =
        if 81*i.val+9*j.val+k.val = 513 then 1 else 0 := by
  decide +kernel

private def mask514 : ℕ := 0x31000c0000004007000000008003000118c00000001040a0091070080820202d1200200000015510480008142160000000100141000000006000400086001000002888a0007a008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct514Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask514 i j k =
        if 81*i.val+9*j.val+k.val = 514 then 1 else 0 := by
  decide +kernel

private def mask515 : ℕ := 0x40260cecdc20420714ce5c104290072881504441204208f084d315d2011e05da1712a9be4802a1a132c23884ebb905101c758913031b03038ae4ea9c1fc04828d51518811460082c107200aa5a86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct515Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask515 i j k =
        if 81*i.val+9*j.val+k.val = 515 then 1 else 0 := by
  decide +kernel

private def mask516 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct516Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask516 i j k =
        if 81*i.val+9*j.val+k.val = 516 then 1 else 0 := by
  decide +kernel

private def mask517 : ℕ := 0x4a2e60e0cc004e0714cb1132200236e9a9514465f82208375255550904a675d34b388d00da0401a1a227f50043490c2e4e4595130301549000a4e498178209685614aba85474420c38a01001990b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct517Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask517 i j k =
        if 81*i.val+9*j.val+k.val = 517 then 1 else 0 := by
  decide +kernel

private def mask518 : ℕ := 0x492c0c1c11c00e348426049102b0000134834261082400530604c11209a621070b0085075a00a00104e36b0521f8013cbc681c543200122385c68401000001c40110a80080d908482c0c2082108d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct518Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask518 i j k =
        if 81*i.val+9*j.val+k.val = 518 then 1 else 0 := by
  decide +kernel

private def mask519 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct519Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask519 i j k =
        if 81*i.val+9*j.val+k.val = 519 then 1 else 0 := by
  decide +kernel

private def mask520 : ℕ := 0x2a004000000835800000044000022003328020a8000000008004a00440710c2008a0200000000000808110000008001544000022110438000000012003602086100040000088a0000000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct520Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask520 i j k =
        if 81*i.val+9*j.val+k.val = 520 then 1 else 0 := by
  decide +kernel

private def mask521 : ℕ := 0x22760b4a8024e182449023962a68f0b9983850c4006c0c451408611210800c44c2009301250a28d22414d00a2400e1618ef8989146163aa83a51090168508a8c6950b46b408ea6c90a428cb89c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct521Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask521 i j k =
        if 81*i.val+9*j.val+k.val = 521 then 1 else 0 := by
  decide +kernel

private def mask522 : ℕ := 0x8000031000c000000400700000000d00300010840000000100080091070080820000d1200200000015510480000042160000000100000000000002000000006001000000888a0007a00830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct522Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask522 i j k =
        if 81*i.val+9*j.val+k.val = 522 then 1 else 0 := by
  decide +kernel

private def mask523 : ℕ := 0x31000c0000004007000000009003000128400000001040a0091070080820202d1200200000015510480008142160000000100141000000006000400086001000002888a0007a008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct523Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask523 i j k =
        if 81*i.val+9*j.val+k.val = 523 then 1 else 0 := by
  decide +kernel

private def mask524 : ℕ := 0x69296ce88d804e1b904b484a123416e939508465d042194106e305e5883e54c74b040d1a40c008d1a6a3a1340b19092e4642b571040a104e0fc6b49916858b4c5614b15a387d4a04783432c91a0f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct524Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask524 i j k =
        if 81*i.val+9*j.val+k.val = 524 then 1 else 0 := by
  decide +kernel

private def mask525 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct525Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask525 i j k =
        if 81*i.val+9*j.val+k.val = 525 then 1 else 0 := by
  decide +kernel

private def mask526 : ℕ := 0x5c060d0c74589702a4e812b521d790c1e4d09060a8101145061481d20cb40c5726204184c2638c20d4e1042c205000a8be4d8803242102089169cd540442886000020a288004090428f011602483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct526Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask526 i j k =
        if 81*i.val+9*j.val+k.val = 526 then 1 else 0 := by
  decide +kernel

private def mask527 : ℕ := 0x7e0d0ca0a998db06182d04a823500411b150d620801210925ac7cc0190525d933d02e9b8e82506d02226b92c82b90038284b2112124050ca9369d7c816d5c04cd1840ac310c9a04278f00280fd05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct527Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask527 i j k =
        if 81*i.val+9*j.val+k.val = 527 then 1 else 0 := by
  decide +kernel

private def mask528 : ℕ := 0x2031001004b40800024001a420000110000000000000104008285011040008800d020000000200d00040000090000000302220004000000008000004000002000001200000000000400042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct528Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask528 i j k =
        if 81*i.val+9*j.val+k.val = 528 then 1 else 0 := by
  decide +kernel

private def mask529 : ℕ := 0x2a004000000835800000044000022003518200a8000000008002200440710c2008a0200000000000808110000008001544000022110418000000012003602086100040000088a0000000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct529Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask529 i j k =
        if 81*i.val+9*j.val+k.val = 529 then 1 else 0 := by
  decide +kernel

private def mask530 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct530Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask530 i j k =
        if 81*i.val+9*j.val+k.val = 530 then 1 else 0 := by
  decide +kernel

private def mask531 : ℕ := 0x8600031000c000000400700000000d80140045840000000104008099054084820000d1200200000015510484800162160000000100000000000002000000004001000802c82a0007a00820042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct531Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask531 i j k =
        if 81*i.val+9*j.val+k.val = 531 then 1 else 0 := by
  decide +kernel

private def mask532 : ℕ := 0x1140000310004348000041340000000d3030001e0040000009000a009105104a828800d120000000481d40040000004340c00002201000000000000000000240000100000080108004100020042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct532Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask532 i j k =
        if 81*i.val+9*j.val+k.val = 532 then 1 else 0 := by
  decide +kernel

private def mask533 : ℕ := 0x362f60e4f9d8d919348059bf73e386289d0294057852083000e3d4178482189669344c9dc2a38680224275182b490996f80f3d72202b127a9ea9f9cc13c2032c5616bb323858422050c423a15ce4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct533Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask533 i j k =
        if 81*i.val+9*j.val+k.val = 533 then 1 else 0 := by
  decide +kernel

private def mask534 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct534Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask534 i j k =
        if 81*i.val+9*j.val+k.val = 534 then 1 else 0 := by
  decide +kernel

private def mask535 : ℕ := 0x310000000000000240000000000000000000000000100000080800000014000f020000000000d00040000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct535Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask535 i j k =
        if 81*i.val+9*j.val+k.val = 535 then 1 else 0 := by
  decide +kernel

private def mask536 : ℕ := 0x3e2e60e0dc58cd05bcc104d0734886692d010425f8222092d6d5c4818cbb4543512ae8a6ca270ab022a76d2cc2e104aa0c4481362a6140e2028bb6d93687c868d5930ae218c063cc38a00040fd47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct536Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask536 i j k =
        if 81*i.val+9*j.val+k.val = 536 then 1 else 0 := by
  decide +kernel

private def mask537 : ℕ := 0x22a00403100061f348802c1422a8a60d7500201a000000050d04000290051142828a52c3004212000819c01c000090418240026ce615084108000002000402082930000a82820a080e620cb89c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct537Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask537 i j k =
        if 81*i.val+9*j.val+k.val = 537 then 1 else 0 := by
  decide +kernel

private def mask538 : ℕ := 0x310000000000000240000000000000000000000000100000080800000004000f020000000000d00040000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct538Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask538 i j k =
        if 81*i.val+9*j.val+k.val = 538 then 1 else 0 := by
  decide +kernel

private def mask539 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8899064080820000d1200200000015510480801142160000000100000000000002000000002001002002c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct539Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask539 i j k =
        if 81*i.val+9*j.val+k.val = 539 then 1 else 0 := by
  decide +kernel

private def mask540 : ℕ := 0x300400000000000000140280000140000000000000000000000000000000110000000000000000000000000000000000000000000240020000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct540Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask540 i j k =
        if 81*i.val+9*j.val+k.val = 540 then 1 else 0 := by
  decide +kernel

private def mask541 : ℕ := 0x86c000000101c84404460023231c00b03500550400000008200a000b821844400a022000600009000000408f00906460080a02240044000c0001100016804878411788008e20c003430010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct541Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask541 i j k =
        if 81*i.val+9*j.val+k.val = 541 then 1 else 0 := by
  decide +kernel

private def mask542 : ℕ := 0x10906604450420003a029180902838328a8510225f82420a28221521584c014495012202418908f01046000a1a1a808ea0c4d7c30047b26100d313e042813e3648582a8c2043063ca284100202861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct542Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask542 i j k =
        if 81*i.val+9*j.val+k.val = 542 then 1 else 0 := by
  decide +kernel

private def mask543 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct543Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask543 i j k =
        if 81*i.val+9*j.val+k.val = 543 then 1 else 0 := by
  decide +kernel

private def mask544 : ℕ := 0x1c2001e0ed58d505b0014ea7634797e92502542188522032d6d7942005aa498b313ae8abc8212d81e6233ca88be905a8a2380110273040a21c8ba7c91a87c048d51712e9144500083c8111c2fd05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct544Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask544 i j k =
        if 81*i.val+9*j.val+k.val = 544 then 1 else 0 := by
  decide +kernel

private def mask545 : ℕ := 0x86c000000101c84404460023231c00b0350055040000000a000a000b821844400a022000600009000000408f00906c60080a02240044000c0001100016804878411788080e20c003430010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct545Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask545 i j k =
        if 81*i.val+9*j.val+k.val = 545 then 1 else 0 := by
  decide +kernel

private def mask546 : ℕ := 0x2a000031000a0004000006000a084047004000a800000050d04002081014082000010d020400000080511140000180154400348c116480100000000000002000120000012500008000008089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct546Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask546 i j k =
        if 81*i.val+9*j.val+k.val = 546 then 1 else 0 := by
  decide +kernel

private def mask547 : ℕ := 0x300400000000000008040280000140000000000000000000000000000000110000000000000000000000000000000000000000000250000000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct547Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask547 i j k =
        if 81*i.val+9*j.val+k.val = 547 then 1 else 0 := by
  decide +kernel

private def mask548 : ℕ := 0x210e0c003100043480004e12523000409001c00028700000019302090c3021442828a02d120005400481d40049f00900080c00542201014950c000000c024024850019a144080868006c21880042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct548Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask548 i j k =
        if 81*i.val+9*j.val+k.val = 548 then 1 else 0 := by
  decide +kernel

private def mask549 : ℕ := 0x300400000000000000040280000140000000000000000000000000000000110000000000000000000000000000000000000000000240020000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct549Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask549 i j k =
        if 81*i.val+9*j.val+k.val = 549 then 1 else 0 := by
  decide +kernel

private def mask550 : ℕ := 0x86c000000101c84404460023231c00b03500550400000008000a000b821844400a022000600009000000408f00906460080a02240044000c0001100016804878411788008e20c003430010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct550Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask550 i j k =
        if 81*i.val+9*j.val+k.val = 550 then 1 else 0 := by
  decide +kernel

private def mask551 : ℕ := 0x10906604450420003a029180902838328a8510225f82420a28225521584c014495012202418908f01046000a1a1a808ea0c4d7c30047b26100d313e042813e3648582a8c2043063ca284100202861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct551Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask551 i j k =
        if 81*i.val+9*j.val+k.val = 551 then 1 else 0 := by
  decide +kernel

private def mask552 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct552Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask552 i j k =
        if 81*i.val+9*j.val+k.val = 552 then 1 else 0 := by
  decide +kernel

private def mask553 : ℕ := 0x1c2001e0ed58d505b0014ea7634797e92502542188522032d6c7942005aa498b313ae8abc8212d81e6233ca88be905a8a2380110273040a21c8ba7c91a87c048d51712e9144500083c8111c2fd05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct553Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask553 i j k =
        if 81*i.val+9*j.val+k.val = 553 then 1 else 0 := by
  decide +kernel

private def mask554 : ℕ := 0x86c000000101c84404460023231c00b03500550400000008000a000b821844400a022000600009000000408f00906c60080a02240044000c0001100016804878411788080e20c003430010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct554Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask554 i j k =
        if 81*i.val+9*j.val+k.val = 554 then 1 else 0 := by
  decide +kernel

private def mask555 : ℕ := 0x2a000031000a0004000006000a084047004000a800000050904002081014082000010d020400000080511140000180154400348c116480100000000000002000120000012500008000008089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct555Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask555 i j k =
        if 81*i.val+9*j.val+k.val = 555 then 1 else 0 := by
  decide +kernel

private def mask556 : ℕ := 0x300400000000000000040280000140000000000000000000000000000000110000000000000000000000000000000000000000000250000000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct556Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask556 i j k =
        if 81*i.val+9*j.val+k.val = 556 then 1 else 0 := by
  decide +kernel

private def mask557 : ℕ := 0x210e0c003100043480004e12523000409001c00028700000009302090c3021442828a02d120005400481d40049f00900080c00542201014950c000000c024024850019a144080868006c21880042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct557Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask557 i j k =
        if 81*i.val+9*j.val+k.val = 557 then 1 else 0 := by
  decide +kernel

private def mask558 : ℕ := 0x2a60000000280004400004400000004b031005f8000000000100880098308860042022000000000488811000480802154481a000510101000000102000482884940800800062c4000000080000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct558Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask558 i j k =
        if 81*i.val+9*j.val+k.val = 558 then 1 else 0 := by
  decide +kernel

private def mask559 : ℕ := 0x2ae00008000083480000004400000000302800088000400008002a00400610c2008a02000000000048081100000080015440000221104080080000160036028c61000400001888801b088810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct559Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask559 i j k =
        if 81*i.val+9*j.val+k.val = 559 then 1 else 0 := by
  decide +kernel

private def mask560 : ℕ := 0x69296ce8f9804e1b904b484a123416e939508465d042194152e705e5883e54c74b040d87408008d1a6a3a1340b19092e4642b5710400548e0fc6b49916858b4c5614b15a387d4a04783432c9990d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct560Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask560 i j k =
        if 81*i.val+9*j.val+k.val = 560 then 1 else 0 := by
  decide +kernel

private def mask561 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct561Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask561 i j k =
        if 81*i.val+9*j.val+k.val = 561 then 1 else 0 := by
  decide +kernel

private def mask562 : ℕ := 0x550e600821589b02a4ca5f95434881008c531044707010050c92c103010d14587a0265b392252c204400c938c8a00986ad6d9403383124321c3b42510c01e9208303b94140314204042101c30626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct562Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask562 i j k =
        if 81*i.val+9*j.val+k.val = 562 then 1 else 0 := by
  decide +kernel

private def mask563 : ℕ := 0x550e600821589b02a4ca5f95434881008c531044707010050c92c103010d14587a0265b392252c204400cb38c8a00986ad6d9403383124321c3b42510c01e9208303b94140314204042101c30626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct563Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask563 i j k =
        if 81*i.val+9*j.val+k.val = 563 then 1 else 0 := by
  decide +kernel

private def mask564 : ℕ := 0x14000000000a08400000000000000000004000000050000000000000000400000000000100000080000000348c00000010000000000000000002000001000000800000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct564Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask564 i j k =
        if 81*i.val+9*j.val+k.val = 564 then 1 else 0 := by
  decide +kernel

private def mask565 : ℕ := 0x2a000031000a00000000060000000044000000a800000050100000084000082000010d0200000000805110400000101544000000115480000000000000002000100000000000000000000089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct565Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask565 i j k =
        if 81*i.val+9*j.val+k.val = 565 then 1 else 0 := by
  decide +kernel

private def mask566 : ℕ := 0x82760f49900420700e1113ce0832c6b0b51032d4804c0c451d0a21a2c48219c4400a92e200481bc22c41805e2e903821585898f061142a61200109114126828d3160b061400426ed00002898986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem direct566Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask566 i j k =
        if 81*i.val+9*j.val+k.val = 566 then 1 else 0 := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem basis_of_action (mask : ℕ) (row : Fin 567)
    (h : ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask i j k =
        if 81*i.val+9*j.val+k.val = row.val then 1 else 0) :
    ∃ v : Fin 625 → ℤ,
      (packedA.map (Int.castRingHom (ZMod 2))).mulVec
        (fun c => (v c : ZMod 2)) =
      fun r => if r = row then 1 else 0 := by
  refine ⟨fun c => bit (mask.testBit c.val), ?_⟩
  funext r
  obtain ⟨⟨i,j,k⟩,rfl⟩ := rowEquiv.surjective r
  change (∑ q : Fin 625,
    ((tangent (i,j,k) (colEquiv.symm q) : ℤ) : ZMod 2) *
      ((bit (mask.testBit q.val) : ℤ) : ZMod 2)) =
      (if rowEquiv (i,j,k) = row then 1 else 0)
  simp only [bit_cast]
  have he := colEquiv.sum_comp (fun q : Fin 625 =>
    ((tangent (i,j,k) (colEquiv.symm q) : ℤ) : ZMod 2) *
      fieldBit (mask.testBit q.val))
  simp only [Equiv.symm_apply_apply] at he
  rw [he, bridge]
  have hv : (rowEquiv (i,j,k)).val = 81*i.val+9*j.val+k.val := by rfl
  simpa only [Fin.ext_iff, hv] using h i j k

end OMA.SevenNineBoolBridge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.H4 := by
  classical
  change ∀ row : Fin 567, 486 ≤ row.val →
    ∃ v : Fin 625 → ℤ,
      (OMA.SevenNineBoolBridge.packedA.map
        (Int.castRingHom (ZMod 2))).mulVec
        (fun c => (v c : ZMod 2)) =
      fun r => if r = row then 1 else 0
  intro row hr
  have cases : row.val = 486 ∨
      row.val = 487 ∨
      row.val = 488 ∨
      row.val = 489 ∨
      row.val = 490 ∨
      row.val = 491 ∨
      row.val = 492 ∨
      row.val = 493 ∨
      row.val = 494 ∨
      row.val = 495 ∨
      row.val = 496 ∨
      row.val = 497 ∨
      row.val = 498 ∨
      row.val = 499 ∨
      row.val = 500 ∨
      row.val = 501 ∨
      row.val = 502 ∨
      row.val = 503 ∨
      row.val = 504 ∨
      row.val = 505 ∨
      row.val = 506 ∨
      row.val = 507 ∨
      row.val = 508 ∨
      row.val = 509 ∨
      row.val = 510 ∨
      row.val = 511 ∨
      row.val = 512 ∨
      row.val = 513 ∨
      row.val = 514 ∨
      row.val = 515 ∨
      row.val = 516 ∨
      row.val = 517 ∨
      row.val = 518 ∨
      row.val = 519 ∨
      row.val = 520 ∨
      row.val = 521 ∨
      row.val = 522 ∨
      row.val = 523 ∨
      row.val = 524 ∨
      row.val = 525 ∨
      row.val = 526 ∨
      row.val = 527 ∨
      row.val = 528 ∨
      row.val = 529 ∨
      row.val = 530 ∨
      row.val = 531 ∨
      row.val = 532 ∨
      row.val = 533 ∨
      row.val = 534 ∨
      row.val = 535 ∨
      row.val = 536 ∨
      row.val = 537 ∨
      row.val = 538 ∨
      row.val = 539 ∨
      row.val = 540 ∨
      row.val = 541 ∨
      row.val = 542 ∨
      row.val = 543 ∨
      row.val = 544 ∨
      row.val = 545 ∨
      row.val = 546 ∨
      row.val = 547 ∨
      row.val = 548 ∨
      row.val = 549 ∨
      row.val = 550 ∨
      row.val = 551 ∨
      row.val = 552 ∨
      row.val = 553 ∨
      row.val = 554 ∨
      row.val = 555 ∨
      row.val = 556 ∨
      row.val = 557 ∨
      row.val = 558 ∨
      row.val = 559 ∨
      row.val = 560 ∨
      row.val = 561 ∨
      row.val = 562 ∨
      row.val = 563 ∨
      row.val = 564 ∨
      row.val = 565 ∨
      row.val = 566 := by
    have hlt := row.isLt
    omega
  rcases cases with h486 | h487 | h488 | h489 | h490 | h491 | h492 | h493 | h494 | h495 | h496 | h497 | h498 | h499 | h500 | h501 | h502 | h503 | h504 | h505 | h506 | h507 | h508 | h509 | h510 | h511 | h512 | h513 | h514 | h515 | h516 | h517 | h518 | h519 | h520 | h521 | h522 | h523 | h524 | h525 | h526 | h527 | h528 | h529 | h530 | h531 | h532 | h533 | h534 | h535 | h536 | h537 | h538 | h539 | h540 | h541 | h542 | h543 | h544 | h545 | h546 | h547 | h548 | h549 | h550 | h551 | h552 | h553 | h554 | h555 | h556 | h557 | h558 | h559 | h560 | h561 | h562 | h563 | h564 | h565 | h566
  · have heq : row = (486 : Fin 567) := Fin.ext h486
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask486 486
      OMA.SevenNineBoolBridge.direct486Z
  · have heq : row = (487 : Fin 567) := Fin.ext h487
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask487 487
      OMA.SevenNineBoolBridge.direct487Z
  · have heq : row = (488 : Fin 567) := Fin.ext h488
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask488 488
      OMA.SevenNineBoolBridge.direct488Z
  · have heq : row = (489 : Fin 567) := Fin.ext h489
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask489 489
      OMA.SevenNineBoolBridge.direct489Z
  · have heq : row = (490 : Fin 567) := Fin.ext h490
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask490 490
      OMA.SevenNineBoolBridge.direct490Z
  · have heq : row = (491 : Fin 567) := Fin.ext h491
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask491 491
      OMA.SevenNineBoolBridge.direct491Z
  · have heq : row = (492 : Fin 567) := Fin.ext h492
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask492 492
      OMA.SevenNineBoolBridge.direct492Z
  · have heq : row = (493 : Fin 567) := Fin.ext h493
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask493 493
      OMA.SevenNineBoolBridge.direct493Z
  · have heq : row = (494 : Fin 567) := Fin.ext h494
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask494 494
      OMA.SevenNineBoolBridge.direct494Z
  · have heq : row = (495 : Fin 567) := Fin.ext h495
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask495 495
      OMA.SevenNineBoolBridge.direct495Z
  · have heq : row = (496 : Fin 567) := Fin.ext h496
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask496 496
      OMA.SevenNineBoolBridge.direct496Z
  · have heq : row = (497 : Fin 567) := Fin.ext h497
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask497 497
      OMA.SevenNineBoolBridge.direct497Z
  · have heq : row = (498 : Fin 567) := Fin.ext h498
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask498 498
      OMA.SevenNineBoolBridge.direct498Z
  · have heq : row = (499 : Fin 567) := Fin.ext h499
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask499 499
      OMA.SevenNineBoolBridge.direct499Z
  · have heq : row = (500 : Fin 567) := Fin.ext h500
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask500 500
      OMA.SevenNineBoolBridge.direct500Z
  · have heq : row = (501 : Fin 567) := Fin.ext h501
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask501 501
      OMA.SevenNineBoolBridge.direct501Z
  · have heq : row = (502 : Fin 567) := Fin.ext h502
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask502 502
      OMA.SevenNineBoolBridge.direct502Z
  · have heq : row = (503 : Fin 567) := Fin.ext h503
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask503 503
      OMA.SevenNineBoolBridge.direct503Z
  · have heq : row = (504 : Fin 567) := Fin.ext h504
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask504 504
      OMA.SevenNineBoolBridge.direct504Z
  · have heq : row = (505 : Fin 567) := Fin.ext h505
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask505 505
      OMA.SevenNineBoolBridge.direct505Z
  · have heq : row = (506 : Fin 567) := Fin.ext h506
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask506 506
      OMA.SevenNineBoolBridge.direct506Z
  · have heq : row = (507 : Fin 567) := Fin.ext h507
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask507 507
      OMA.SevenNineBoolBridge.direct507Z
  · have heq : row = (508 : Fin 567) := Fin.ext h508
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask508 508
      OMA.SevenNineBoolBridge.direct508Z
  · have heq : row = (509 : Fin 567) := Fin.ext h509
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask509 509
      OMA.SevenNineBoolBridge.direct509Z
  · have heq : row = (510 : Fin 567) := Fin.ext h510
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask510 510
      OMA.SevenNineBoolBridge.direct510Z
  · have heq : row = (511 : Fin 567) := Fin.ext h511
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask511 511
      OMA.SevenNineBoolBridge.direct511Z
  · have heq : row = (512 : Fin 567) := Fin.ext h512
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask512 512
      OMA.SevenNineBoolBridge.direct512Z
  · have heq : row = (513 : Fin 567) := Fin.ext h513
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask513 513
      OMA.SevenNineBoolBridge.direct513Z
  · have heq : row = (514 : Fin 567) := Fin.ext h514
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask514 514
      OMA.SevenNineBoolBridge.direct514Z
  · have heq : row = (515 : Fin 567) := Fin.ext h515
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask515 515
      OMA.SevenNineBoolBridge.direct515Z
  · have heq : row = (516 : Fin 567) := Fin.ext h516
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask516 516
      OMA.SevenNineBoolBridge.direct516Z
  · have heq : row = (517 : Fin 567) := Fin.ext h517
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask517 517
      OMA.SevenNineBoolBridge.direct517Z
  · have heq : row = (518 : Fin 567) := Fin.ext h518
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask518 518
      OMA.SevenNineBoolBridge.direct518Z
  · have heq : row = (519 : Fin 567) := Fin.ext h519
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask519 519
      OMA.SevenNineBoolBridge.direct519Z
  · have heq : row = (520 : Fin 567) := Fin.ext h520
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask520 520
      OMA.SevenNineBoolBridge.direct520Z
  · have heq : row = (521 : Fin 567) := Fin.ext h521
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask521 521
      OMA.SevenNineBoolBridge.direct521Z
  · have heq : row = (522 : Fin 567) := Fin.ext h522
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask522 522
      OMA.SevenNineBoolBridge.direct522Z
  · have heq : row = (523 : Fin 567) := Fin.ext h523
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask523 523
      OMA.SevenNineBoolBridge.direct523Z
  · have heq : row = (524 : Fin 567) := Fin.ext h524
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask524 524
      OMA.SevenNineBoolBridge.direct524Z
  · have heq : row = (525 : Fin 567) := Fin.ext h525
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask525 525
      OMA.SevenNineBoolBridge.direct525Z
  · have heq : row = (526 : Fin 567) := Fin.ext h526
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask526 526
      OMA.SevenNineBoolBridge.direct526Z
  · have heq : row = (527 : Fin 567) := Fin.ext h527
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask527 527
      OMA.SevenNineBoolBridge.direct527Z
  · have heq : row = (528 : Fin 567) := Fin.ext h528
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask528 528
      OMA.SevenNineBoolBridge.direct528Z
  · have heq : row = (529 : Fin 567) := Fin.ext h529
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask529 529
      OMA.SevenNineBoolBridge.direct529Z
  · have heq : row = (530 : Fin 567) := Fin.ext h530
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask530 530
      OMA.SevenNineBoolBridge.direct530Z
  · have heq : row = (531 : Fin 567) := Fin.ext h531
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask531 531
      OMA.SevenNineBoolBridge.direct531Z
  · have heq : row = (532 : Fin 567) := Fin.ext h532
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask532 532
      OMA.SevenNineBoolBridge.direct532Z
  · have heq : row = (533 : Fin 567) := Fin.ext h533
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask533 533
      OMA.SevenNineBoolBridge.direct533Z
  · have heq : row = (534 : Fin 567) := Fin.ext h534
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask534 534
      OMA.SevenNineBoolBridge.direct534Z
  · have heq : row = (535 : Fin 567) := Fin.ext h535
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask535 535
      OMA.SevenNineBoolBridge.direct535Z
  · have heq : row = (536 : Fin 567) := Fin.ext h536
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask536 536
      OMA.SevenNineBoolBridge.direct536Z
  · have heq : row = (537 : Fin 567) := Fin.ext h537
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask537 537
      OMA.SevenNineBoolBridge.direct537Z
  · have heq : row = (538 : Fin 567) := Fin.ext h538
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask538 538
      OMA.SevenNineBoolBridge.direct538Z
  · have heq : row = (539 : Fin 567) := Fin.ext h539
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask539 539
      OMA.SevenNineBoolBridge.direct539Z
  · have heq : row = (540 : Fin 567) := Fin.ext h540
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask540 540
      OMA.SevenNineBoolBridge.direct540Z
  · have heq : row = (541 : Fin 567) := Fin.ext h541
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask541 541
      OMA.SevenNineBoolBridge.direct541Z
  · have heq : row = (542 : Fin 567) := Fin.ext h542
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask542 542
      OMA.SevenNineBoolBridge.direct542Z
  · have heq : row = (543 : Fin 567) := Fin.ext h543
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask543 543
      OMA.SevenNineBoolBridge.direct543Z
  · have heq : row = (544 : Fin 567) := Fin.ext h544
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask544 544
      OMA.SevenNineBoolBridge.direct544Z
  · have heq : row = (545 : Fin 567) := Fin.ext h545
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask545 545
      OMA.SevenNineBoolBridge.direct545Z
  · have heq : row = (546 : Fin 567) := Fin.ext h546
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask546 546
      OMA.SevenNineBoolBridge.direct546Z
  · have heq : row = (547 : Fin 567) := Fin.ext h547
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask547 547
      OMA.SevenNineBoolBridge.direct547Z
  · have heq : row = (548 : Fin 567) := Fin.ext h548
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask548 548
      OMA.SevenNineBoolBridge.direct548Z
  · have heq : row = (549 : Fin 567) := Fin.ext h549
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask549 549
      OMA.SevenNineBoolBridge.direct549Z
  · have heq : row = (550 : Fin 567) := Fin.ext h550
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask550 550
      OMA.SevenNineBoolBridge.direct550Z
  · have heq : row = (551 : Fin 567) := Fin.ext h551
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask551 551
      OMA.SevenNineBoolBridge.direct551Z
  · have heq : row = (552 : Fin 567) := Fin.ext h552
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask552 552
      OMA.SevenNineBoolBridge.direct552Z
  · have heq : row = (553 : Fin 567) := Fin.ext h553
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask553 553
      OMA.SevenNineBoolBridge.direct553Z
  · have heq : row = (554 : Fin 567) := Fin.ext h554
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask554 554
      OMA.SevenNineBoolBridge.direct554Z
  · have heq : row = (555 : Fin 567) := Fin.ext h555
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask555 555
      OMA.SevenNineBoolBridge.direct555Z
  · have heq : row = (556 : Fin 567) := Fin.ext h556
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask556 556
      OMA.SevenNineBoolBridge.direct556Z
  · have heq : row = (557 : Fin 567) := Fin.ext h557
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask557 557
      OMA.SevenNineBoolBridge.direct557Z
  · have heq : row = (558 : Fin 567) := Fin.ext h558
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask558 558
      OMA.SevenNineBoolBridge.direct558Z
  · have heq : row = (559 : Fin 567) := Fin.ext h559
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask559 559
      OMA.SevenNineBoolBridge.direct559Z
  · have heq : row = (560 : Fin 567) := Fin.ext h560
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask560 560
      OMA.SevenNineBoolBridge.direct560Z
  · have heq : row = (561 : Fin 567) := Fin.ext h561
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask561 561
      OMA.SevenNineBoolBridge.direct561Z
  · have heq : row = (562 : Fin 567) := Fin.ext h562
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask562 562
      OMA.SevenNineBoolBridge.direct562Z
  · have heq : row = (563 : Fin 567) := Fin.ext h563
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask563 563
      OMA.SevenNineBoolBridge.direct563Z
  · have heq : row = (564 : Fin 567) := Fin.ext h564
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask564 564
      OMA.SevenNineBoolBridge.direct564Z
  · have heq : row = (565 : Fin 567) := Fin.ext h565
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask565 565
      OMA.SevenNineBoolBridge.direct565Z
  · have heq : row = (566 : Fin 567) := Fin.ext h566
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask566 566
      OMA.SevenNineBoolBridge.direct566Z

#print axioms OMA.solution
