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

def packedA : Matrix (Fin 567) (Fin 625) ℤ :=
  fun r c => tangent (rowEquiv.symm r) (colEquiv.symm c)

private instance : DecidableEq (ZMod 2) := ZMod.decidableEq 2

def mask162 : ℕ := 0x3c2981e0a998dd05bc2107bc134386203500d420802610920ae6cc018013119b1522e8b8f823068026a7bd2882e115a8994321720230010f93a9d7c836d5c248d71702e3904c88ca7aa002017485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct162Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask162 i j k =
        if 81*i.val+9*j.val+k.val = 162 then 1 else 0 := by
  decide +kernel

def mask163 : ℕ := 0x200000031000c0000004007000000009003000108500000001040a0091070080820202d1200200000015510480008142160000000100141008000002000400086001000002888a004c1008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct163Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask163 i j k =
        if 81*i.val+9*j.val+k.val = 163 then 1 else 0 := by
  decide +kernel

def mask164 : ℕ := 0x11c2e0ca0ed5ad906100908cc03562500a550d620a8022092d6648c0080d345cb3d02eca8fa2102812226f12d82b10438bd4521203251409e9bee96c93bd0c26cd3940902f06028c238080149fd05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct164Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask164 i j k =
        if 81*i.val+9*j.val+k.val = 164 then 1 else 0 := by
  decide +kernel

def mask165 : ℕ := 0x2000000000000000028000000000c4000000c40400400000000000000000000000000000000000000000000000000a000000000002800000000000a0000000000000000044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct165Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask165 i j k =
        if 81*i.val+9*j.val+k.val = 165 then 1 else 0 := by
  decide +kernel

def mask166 : ℕ := 0x44c0000000001000000000000000000000002000d4008300000000000000000010c00000008000a00000000000000000000044e000000000000000000000000000000000000000008980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct166Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask166 i j k =
        if 81*i.val+9*j.val+k.val = 166 then 1 else 0 := by
  decide +kernel

def mask167 : ℕ := 0x10e0c000000043480004064423231c11300000028500000008300200010350c2808a020000600009481800408f00840120c00002211040000c000010001602485001978800c0908006c30000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct167Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask167 i j k =
        if 81*i.val+9*j.val+k.val = 167 then 1 else 0 := by
  decide +kernel

def mask168 : ℕ := 0x22a000044c204000c2005910226200090030001a0000800540040a001004010282004100204232840814c0080000214182e0015b00141811187600100012020001101442828000004a4204a8980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct168Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask168 i j k =
        if 81*i.val+9*j.val+k.val = 168 then 1 else 0 := by
  decide +kernel

def mask169 : ℕ := 0x200000000000000002a000000000c4000000c40400400000000000000000000000000000000000000000000000000a000000000002800000000000a0000000000000000044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct169Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask169 i j k =
        if 81*i.val+9*j.val+k.val = 169 then 1 else 0 := by
  decide +kernel

def mask170 : ℕ := 0x3d2900e09898d105bc2144f993438628a6011421887610920af6c4a88d221d931d02c894ca63268026a2e8a8cb4908acb8232172022000761329d7c91a87824850171163584001087860090a74c7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct170Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask170 i j k =
        if 81*i.val+9*j.val+k.val = 170 then 1 else 0 := by
  decide +kernel

def mask171 : ℕ := 0x3c2801e0a998dd05bc2107bc134386203500d420802610920ae6cc018013119b1522e8b8f823068026a7bd2882e115a8994321720230010f93a9d7c836d5c248d71702e3904c88ca78a000017485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct171Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask171 i j k =
        if 81*i.val+9*j.val+k.val = 171 then 1 else 0 := by
  decide +kernel

def mask172 : ℕ := 0x200000031000c0000004007000000009003000108500000001040a0091070080820202d1200200000015510480008142160000000100141008000002000400086001000002888a000c1028b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct172Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask172 i j k =
        if 81*i.val+9*j.val+k.val = 172 then 1 else 0 := by
  decide +kernel

def mask173 : ℕ := 0x3c2801e0a998dd05bc21079c134386203500d420802610920ae6cc018013119b1522e8b8f823068026a7bd2802e105a8994321720230010f93a997c836d5c248d71702e3904c88ca78a000017485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct173Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask173 i j k =
        if 81*i.val+9*j.val+k.val = 173 then 1 else 0 := by
  decide +kernel

def mask174 : ℕ := 0x3c2801e0ad18dd05bc21069c134386203500d420802610800ae6c5018013119b1522ec39d2a3068026a7f52882e105a8994321720230010f93ab97c836d54248d71702e3904c88ca78a000017485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct174Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask174 i j k =
        if 81*i.val+9*j.val+k.val = 174 then 1 else 0 := by
  decide +kernel

def mask175 : ℕ := 0x362f60e4f9d8d91934a358bdb3e386289d8294057852081400f7c417808a18906928489e806386802242ed18ab490996f80f3d72202b127a9eb978cc13c0832c5616bba27058422050c423a15ca4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct175Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask175 i j k =
        if 81*i.val+9*j.val+k.val = 175 then 1 else 0 := by
  decide +kernel

def mask176 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct176Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask176 i j k =
        if 81*i.val+9*j.val+k.val = 176 then 1 else 0 := by
  decide +kernel

def mask177 : ℕ := 0x40000040310002372408000240038360075302000000000050904080085011040008a12d020400000000d000400009800000006132605084000000002000400082820000002020a00000008989c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct177Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask177 i j k =
        if 81*i.val+9*j.val+k.val = 177 then 1 else 0 := by
  decide +kernel

def mask178 : ℕ := 0xf43a29e48c18c11b99195d1db9c006350de20e2580f300d454f3a0118cc69410cd016ca2c0ebaba026c2a008eb490516f0621d30210a62c68f8f98dc73d2cb0cd010ab3218549a8750c30128d562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct178Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask178 i j k =
        if 81*i.val+9*j.val+k.val = 178 then 1 else 0 := by
  decide +kernel

def mask179 : ℕ := 0x3c2801e0a998dd05bc2107bc134386203500d420802610920ae6cc018013119b1522e8b8f823068026a7bd2882e105a8994321720230010f93a9d7c836d5c248d71702e3904c88ca78a000017485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct179Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask179 i j k =
        if 81*i.val+9*j.val+k.val = 179 then 1 else 0 := by
  decide +kernel

def mask180 : ℕ := 0x90b6404148008348020399060a231c1bb820024f00010465e0522b101a8050b700784140a86bd2094e4c92020f0512e1b2d7c00261b6385acb24e04084001640651ab29c0394218280c38a3a1a5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct180Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask180 i j k =
        if 81*i.val+9*j.val+k.val = 180 then 1 else 0 := by
  decide +kernel

def mask181 : ℕ := 0x2c61000000280004400004400000000801d005f80000000001020004b8648860042022000000000480811000000902154480a0005104480080001120036820849408400005628400a400800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct181Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask181 i j k =
        if 81*i.val+9*j.val+k.val = 181 then 1 else 0 := by
  decide +kernel

def mask182 : ℕ := 0x120060d4000020403ac080e5010188320d0500200282400000082002100c05450282000001002092104810405005001802407208028610010096580000c00002404830b31080ca00840a801400000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct182Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask182 i j k =
        if 81*i.val+9*j.val+k.val = 182 then 1 else 0 := by
  decide +kernel

def mask183 : ℕ := 0xc4000002440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct183Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask183 i j k =
        if 81*i.val+9*j.val+k.val = 183 then 1 else 0 := by
  decide +kernel

def mask184 : ℕ := 0x120060d4000020403ac080e5010188320d0500200282400c00096006500c05450282000001002092104810405005001802407208028610010096580000c00002404830b31080ca00840a801400004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct184Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask184 i j k =
        if 81*i.val+9*j.val+k.val = 184 then 1 else 0 := by
  decide +kernel

def mask185 : ℕ := 0x40236c4075c01603a4ec0030501883689c51d20578300800041202000ce830d06824011e22020c600081d40040580492240fa0203821100891e2611120520824041700210808c2ae405002c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct185Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask185 i j k =
        if 81*i.val+9*j.val+k.val = 185 then 1 else 0 := by
  decide +kernel

def mask186 : ℕ := 0x422a00403100061f208802c14225a230d7500201a000000050904000095051142828a52c3000212000819c00c00009841824005002615084108000002000402082930000a82820a000e620cb89c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct186Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask186 i j k =
        if 81*i.val+9*j.val+k.val = 186 then 1 else 0 := by
  decide +kernel

def mask187 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct187Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask187 i j k =
        if 81*i.val+9*j.val+k.val = 187 then 1 else 0 := by
  decide +kernel

def mask188 : ℕ := 0x16025610075c2220000600d20400000484c01d00550000800049002210c2864804004011e320005410400d00540080512000880a010401018989360112c52080000940b10000462a600e209800042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct188Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask188 i j k =
        if 81*i.val+9*j.val+k.val = 188 then 1 else 0 := by
  decide +kernel

def mask189 : ℕ := 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000a800000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct189Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask189 i j k =
        if 81*i.val+9*j.val+k.val = 189 then 1 else 0 := by
  decide +kernel

def mask190 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000a800000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct190Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask190 i j k =
        if 81*i.val+9*j.val+k.val = 190 then 1 else 0 := by
  decide +kernel

def mask191 : ℕ := 0x200000000010080000000000000000000000000000000000000000000040002400d200000480080000000000160000400000000300000000000000000000020000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct191Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask191 i j k =
        if 81*i.val+9*j.val+k.val = 191 then 1 else 0 := by
  decide +kernel

def mask192 : ℕ := 0x70d4814b805010c005d1d437412b12301c000a840286d0024140784da0011213424ae9ac20c309420cca088f80d38924720322501213a1e625d052842c2a487011bab640081884094326924c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct192Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask192 i j k =
        if 81*i.val+9*j.val+k.val = 192 then 1 else 0 := by
  decide +kernel

def mask193 : ℕ := 0x90f6044049a09010c01113d21e622600b00c024702010a25ea230b681627018791204100a84a11004c54924a008040681661c36301b46a994065201200083e40400a8820415ca88684528c28561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct193Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask193 i j k =
        if 81*i.val+9*j.val+k.val = 193 then 1 else 0 := by
  decide +kernel

def mask194 : ℕ := 0x121060c000002083480000c57423000400302800120240000008202a005a0450c2008a420024028600480c91081500840686d20862611040819e500012003602486000840200480e8040c20830000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct194Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask194 i j k =
        if 81*i.val+9*j.val+k.val = 194 then 1 else 0 := by
  decide +kernel

def mask195 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct195Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask195 i j k =
        if 81*i.val+9*j.val+k.val = 195 then 1 else 0 := by
  decide +kernel

def mask196 : ℕ := 0x21a44000000101c844004e1081231c010015001d8a0000000830000013a35848400a022000600009000000400f008007a0080a022400440004000114001680481841978800cf02c00a810820000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct196Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask196 i j k =
        if 81*i.val+9*j.val+k.val = 196 then 1 else 0 := by
  decide +kernel

def mask197 : ℕ := 0x121060c000000083480000e15423000400302800120240000008202a005a0450c2008a020000025400480811001500840686c00542211040850c000012003602486000840000480e8040c20830000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct197Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask197 i j k =
        if 81*i.val+9*j.val+k.val = 197 then 1 else 0 := by
  decide +kernel

def mask198 : ℕ := 0x3c2b08e09898d91934a1406cd1738620a6015420a85210920a7584818c020c9f39064894ca63168022266928ce891db8914f2172203100669329d7c836d7826c52471ae3106081c27864220974c7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct198Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask198 i j k =
        if 81*i.val+9*j.val+k.val = 198 then 1 else 0 := by
  decide +kernel

def mask199 : ℕ := 0x31000c0000004007000000009003000108400000001040a0091070080820202d1200200000015510480008142160000000100141000000002000400086001000002888a0006a008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct199Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask199 i j k =
        if 81*i.val+9*j.val+k.val = 199 then 1 else 0 := by
  decide +kernel

def mask200 : ℕ := 0x2001000000000000028000000000000000028004004000000004000240000000004800800000000000000000000008000200000002000000000000a0000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct200Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask200 i j k =
        if 81*i.val+9*j.val+k.val = 200 then 1 else 0 := by
  decide +kernel

def mask201 : ℕ := 0x2000000000000000028000000000000000028004004000000000000000000000000000000000000000000000000008000000000002800000000000a0000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct201Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask201 i j k =
        if 81*i.val+9*j.val+k.val = 201 then 1 else 0 := by
  decide +kernel

def mask202 : ℕ := 0x362f60e4f9d8d91934a358bdb3e386289d8294057852081400f7c417808a18906928489e80e386802242ed18ab490996f80f3d72202b127a9eb978cc13c0832c5616bba27058422050c423a15ca4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct202Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask202 i j k =
        if 81*i.val+9*j.val+k.val = 202 then 1 else 0 := by
  decide +kernel

def mask203 : ℕ := 0x100000000000000000000000000000000000000000000000400024000000000480080000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct203Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask203 i j k =
        if 81*i.val+9*j.val+k.val = 203 then 1 else 0 := by
  decide +kernel

def mask204 : ℕ := 0x200000031000c0000200185222000009011800108000000001002000d1020080820242c3000208000011d10c00008040d60000800100418008000002003400086010040a00888a000e620830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct204Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask204 i j k =
        if 81*i.val+9*j.val+k.val = 204 then 1 else 0 := by
  decide +kernel

def mask205 : ℕ := 0x350a6ca4bd18d91834915ab831d1b5c11ed05604f04600d454e0ac1085ee32986d016caee2a5aba0b642f11caa1104969f261da0243b62861fcf98cd1f92c328d206b18a50584a4a5072102bd520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct205Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask205 i j k =
        if 81*i.val+9*j.val+k.val = 205 then 1 else 0 := by
  decide +kernel

def mask206 : ℕ := 0x2000000000000000028000000000000000028004004000000000000000000000000000000000000000000000000008000000000002000000000000a0000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct206Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask206 i j k =
        if 81*i.val+9*j.val+k.val = 206 then 1 else 0 := by
  decide +kernel

def mask207 : ℕ := 0x35206ce48c18d105bc015abe31d1b7e11d81d404584600d45470a4b089aa49944901cc80c0e5aba0b6c2a00cea110c968a621da0062a63eb3f8f98cc3e9583085416b1ca5058c2fa507210aad562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct207Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask207 i j k =
        if 81*i.val+9*j.val+k.val = 207 then 1 else 0 := by
  decide +kernel

def mask208 : ℕ := 0x6a000000000834800000044000000003028000a8000000008002a00400610c2008a020000000000480811000000800154400002211040800800001200360248610004000018888008000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct208Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask208 i j k =
        if 81*i.val+9*j.val+k.val = 208 then 1 else 0 := by
  decide +kernel

def mask209 : ℕ := 0x120060d4000020403ac080c1210188320d0500200282400000082002100c05450282004001242092104814c05805001802407208028610010096100000c00002404830b31280ca00840a801400000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct209Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask209 i j k =
        if 81*i.val+9*j.val+k.val = 209 then 1 else 0 := by
  decide +kernel

def mask210 : ℕ := 0x31000000002100024000000000800000000000c4001000440c0000060008000f020000000000d000400000000000000000000000000000000002800000000000a0000000000000000006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct210Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask210 i j k =
        if 81*i.val+9*j.val+k.val = 210 then 1 else 0 := by
  decide +kernel

def mask211 : ℕ := 0x35206ce48c18d105bc015abe31d1b7e11d81d404584600d45470a4b089aa49944900cc80c0e5aba0b6c2a00cea110c968a621da0062a63eb1fcf98cc3e9583085416b1ca5058c2ea507210aad562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct211Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask211 i j k =
        if 81*i.val+9*j.val+k.val = 211 then 1 else 0 := by
  decide +kernel

def mask212 : ℕ := 0x40236c4075c01603a4e80132501883689c51d20578300800041202000ce830d06824051f00020c6000819c00c0580492240fa0203821100891e2611120520824041700210808c2ae405002c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct212Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask212 i j k =
        if 81*i.val+9*j.val+k.val = 212 then 1 else 0 := by
  decide +kernel

def mask213 : ℕ := 0x402a004000000a1f208800044005a23047530200a8000000508000a00040211c2008810000000000008081100000019015440042027154901000000000000020049200000000a800000000408980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct213Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask213 i j k =
        if 81*i.val+9*j.val+k.val = 213 then 1 else 0 := by
  decide +kernel

def mask214 : ℕ := 0x35206ce48c18d105bc015abe31d1b7e11d81d404584600d45470a4b089aa49944901cc80c0e5aba0b6c2a00cea110c968a621da0062a63eb1fcf98cc3e9583085416b1ca5058c2ea507210aad562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct214Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask214 i j k =
        if 81*i.val+9*j.val+k.val = 214 then 1 else 0 := by
  decide +kernel

def mask215 : ℕ := 0x16025610075c2220000600d20400000484c01d00550000800049002210c2864804004011e320005410400d00540080512000880a010401018989360112c52080000940b10200462a600e209800042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct215Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask215 i j k =
        if 81*i.val+9*j.val+k.val = 215 then 1 else 0 := by
  decide +kernel

def mask216 : ℕ := 0x35206ce48c18d105bc017abe31d1b7e11d835404584600d45470a6308daa09944901cc80c0e5aba0b6c2a00cea790c968a621da0062a63e33f8f98cc3e9783085456b15a1858c2fa507210aad562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct216Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask216 i j k =
        if 81*i.val+9*j.val+k.val = 216 then 1 else 0 := by
  decide +kernel

def mask217 : ℕ := 0x66100310024000440400340000000d8005004f04000000011000009a854806824000f120020000481d40048000106342480a000410040008000100000082002841800000ceb04009a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct217Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask217 i j k =
        if 81*i.val+9*j.val+k.val = 217 then 1 else 0 := by
  decide +kernel

def mask218 : ℕ := 0x11c2e0ca0a998d906102908cc83562410a5525620a80210920a64840084d305cb3d02ecb9ca2502816226f12d82b10438bd452103325101239ae1d6c93bd2c26cd3940902706028c2380801497485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct218Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask218 i j k =
        if 81*i.val+9*j.val+k.val = 218 then 1 else 0 := by
  decide +kernel

def mask219 : ℕ := 0x31000000002100024000000000800000000000c4001000400c0000060008000f020000000000d000400000000000000000000000020000000002800000000000a0000000000000000006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct219Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask219 i j k =
        if 81*i.val+9*j.val+k.val = 219 then 1 else 0 := by
  decide +kernel

def mask220 : ℕ := 0xa086c0425820c0000205d222292700128810024d86010865e82023509b8700f5c2224391882a000d0651d24e8f0093e13201c27001a62c4894f4e04084041408301b329c0144a2028d210aba1e7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct220Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask220 i j k =
        if 81*i.val+9*j.val+k.val = 220 then 1 else 0 := by
  decide +kernel

def mask221 : ℕ := 0x86c0000001c1c84404060023231c11b01d005d04000000082022004a851844c008002000600009001011408f00106464080a02240004800c00010200208040184113880086aac003430800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct221Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask221 i j k =
        if 81*i.val+9*j.val+k.val = 221 then 1 else 0 := by
  decide +kernel

def mask222 : ℕ := 0x22a0000000004000c00018182262000d0030001a00000000000008001004010282004001240212000814c00800000041824001230010000108000000000002000110000a808000000e620420000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct222Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask222 i j k =
        if 81*i.val+9*j.val+k.val = 222 then 1 else 0 := by
  decide +kernel

def mask223 : ℕ := 0x8230444031002801002004e7081233e013317821432000c40013242509780688a000000d020e000090805116415800102e54000000510076804000106c41a82406941a68202c78cd00a8110b0006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct223Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask223 i j k =
        if 81*i.val+9*j.val+k.val = 223 then 1 else 0 := by
  decide +kernel

def mask224 : ℕ := 0x11c2660a0a998c51a946948ac81645411be538625784210920ae68620807b544f71026cbbca2300f0a223f0a98a41057aba05a1710111016b9a29d6d91bd0ca68d21018aa3868426e383c31c97485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct224Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask224 i j k =
        if 81*i.val+9*j.val+k.val = 224 then 1 else 0 := by
  decide +kernel

def mask225 : ℕ := 0x35206ce48c18d105bc015abe31d1b7e11d81d404584600d45470a4b089aa49944901cc80c0e5aba0b6c2a00cea110c968a621da0062a63eb3fcf98cc3e9583085416b1ca5058c2fa507210aad562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct225Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask225 i j k =
        if 81*i.val+9*j.val+k.val = 225 then 1 else 0 := by
  decide +kernel

def mask226 : ℕ := 0x6a000000000834800000044000000003028000a8000000008002a00400610c2008a020000000000480811000000800154400002211040800000001200360248610004000018888008000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct226Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask226 i j k =
        if 81*i.val+9*j.val+k.val = 226 then 1 else 0 := by
  decide +kernel

def mask227 : ℕ := 0x120060d4000020403ac080c1210188320d0500200282400000082002100c05450282004001242092104814c05805001802407208028610010086100000c00002404830b31280ca00840a801400000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct227Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask227 i j k =
        if 81*i.val+9*j.val+k.val = 227 then 1 else 0 := by
  decide +kernel

def mask228 : ℕ := 0x31000000002100024000000000800000000000c4001000440c0000060008000f020000000000d000400000000000000000000000020000000002800000000000a0000000000000000006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct228Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask228 i j k =
        if 81*i.val+9*j.val+k.val = 228 then 1 else 0 := by
  decide +kernel

def mask229 : ℕ := 0x35206ce48c18d105bc015abe31d1b7e11d81d404584600d45470a4b089aa49944900cc80c0e5aba0b6c2a00cea110c968a621da0062a63eb1bcf98cc3e9583085416b1ca5058c2ea507210aad562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct229Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask229 i j k =
        if 81*i.val+9*j.val+k.val = 229 then 1 else 0 := by
  decide +kernel

def mask230 : ℕ := 0x40236c4075c01603a4e80132501883689c51d20578300800041202000ce830d06824051f00020c6000819c00c0580492240fa02038211008d0e2601120520824041700210808c2ae405002c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct230Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask230 i j k =
        if 81*i.val+9*j.val+k.val = 230 then 1 else 0 := by
  decide +kernel

def mask231 : ℕ := 0x402a004000000a1f208800044005a23047530200a8000000508000a00040211c2008810000000000008081100000019015440042027154900000000000000020049200000000a800000000408980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct231Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask231 i j k =
        if 81*i.val+9*j.val+k.val = 231 then 1 else 0 := by
  decide +kernel

def mask232 : ℕ := 0x35206ce48c18d105bc015abe31d1b7e11d81d404584600d45470a4b089aa49944901cc80c0e5aba0b6c2a00cea110c968a621da0062a63eb3fcf98cc3e9583085416b1ca5058c2ea507210aad562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct232Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask232 i j k =
        if 81*i.val+9*j.val+k.val = 232 then 1 else 0 := by
  decide +kernel

def mask233 : ℕ := 0x16025610075c2220000600d20400000484c01d00550000800049002210c2864804004011e320005410400d00540080512000880a010401018d89360112c52080000940b10200462a600e209800042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct233Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask233 i j k =
        if 81*i.val+9*j.val+k.val = 233 then 1 else 0 := by
  decide +kernel

def mask234 : ℕ := 0x3e09e8e09898c1193861406891738620ad02c425505612920af5c629889b541759026896ca63168026aae8a8cec114a8840be0002060042e93a9d7d917d0ca4446d312a3904060067ac4220974c7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct234Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask234 i j k =
        if 81*i.val+9*j.val+k.val = 234 then 1 else 0 := by
  decide +kernel

def mask235 : ℕ := 0x2ae000080000834800000044000000003028000a8000000008002a00400610c2008a02000000000048081100000080015440000221104080080000120036028c61000400001888801a000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct235Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask235 i j k =
        if 81*i.val+9*j.val+k.val = 235 then 1 else 0 := by
  decide +kernel

def mask236 : ℕ := 0x120060d4000020403ac080e501015a320d0500200282400000082002100c05450282000001002040104810405005001802406008021610010085100000c00002404830b31080ca00840a801400000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct236Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask236 i j k =
        if 81*i.val+9*j.val+k.val = 236 then 1 else 0 := by
  decide +kernel

def mask237 : ℕ := 0x3c2801e0ad18dd05bc21069c134386203500d420802600440ae624058013119b1522ec39d2a3068026a7f52882e105a8994321720230012d93ab97c836d54248d71702e3904c88ca78a0000174c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct237Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask237 i j k =
        if 81*i.val+9*j.val+k.val = 237 then 1 else 0 := by
  decide +kernel

def mask238 : ℕ := 0x100000000000000000000000000000000000000000000000001000000000008000a000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct238Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask238 i j k =
        if 81*i.val+9*j.val+k.val = 238 then 1 else 0 := by
  decide +kernel

def mask239 : ℕ := 0x1000000000000000000000000000000000000000000000000010000000000080008000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct239Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask239 i j k =
        if 81*i.val+9*j.val+k.val = 239 then 1 else 0 := by
  decide +kernel

def mask240 : ℕ := 0x422a00403100061f208802c142288230d7500201a000000050904000095051142828a52c3000212000819c00c0000984182400501a615084008000002000402082930000a82820a000e620cb89c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct240Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask240 i j k =
        if 81*i.val+9*j.val+k.val = 240 then 1 else 0 := by
  decide +kernel

def mask241 : ℕ := 0xc230440000001a1e252804e5481cd01014627a21432000c4508304e50128178ca008a120000e000090808116015809902e5400422a3150f2904000104c41e82484161a68200c586d00a8118289c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct241Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask241 i j k =
        if 81*i.val+9*j.val+k.val = 241 then 1 else 0 := by
  decide +kernel

def mask242 : ℕ := 0x120060d4000020403ac081e501015a320d0500200282400000082002100c05450282000101002040104010485005001802406008021610010087100000c00002404830b31080ca00840a801400000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct242Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask242 i j k =
        if 81*i.val+9*j.val+k.val = 242 then 1 else 0 := by
  decide +kernel

def mask243 : ℕ := 0x400000000000008140080000000000000000000000000000000000000112000000000000000000000000000000000000000000208100000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct243Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask243 i j k =
        if 81*i.val+9*j.val+k.val = 243 then 1 else 0 := by
  decide +kernel

def mask244 : ℕ := 0x200000031000c0000000006002000009003000108200000001040a0091070080820202d1200200000015510400008141560000000100141008000002000400086000000002888a000e6208b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct244Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask244 i j k =
        if 81*i.val+9*j.val+k.val = 244 then 1 else 0 := by
  decide +kernel

def mask245 : ℕ := 0x17925604c049a070104231a8551e233edaf018264d80020c20686c3b1094c30886aa0410ef021af5084c08429e0a005228e330ca1141a2219462822002c5080c4051428882070ca8a684539060c49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct245Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask245 i j k =
        if 81*i.val+9*j.val+k.val = 245 then 1 else 0 := by
  decide +kernel

def mask246 : ℕ := 0x40080000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct246Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask246 i j k =
        if 81*i.val+9*j.val+k.val = 246 then 1 else 0 := by
  decide +kernel

def mask247 : ℕ := 0x592c600c71580b1e208b159603c881041f504065d02428c25297819304ac75dc62a8c512c065892044c11d38a1a801b299490c210b7a5384872f42010c0280c403972901c05cea4828410145850b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct247Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask247 i j k =
        if 81*i.val+9*j.val+k.val = 247 then 1 else 0 := by
  decide +kernel

def mask248 : ℕ := 0x200000031000c0000000006002000009003000108200000001040a0091070080820202d1200200000015510400008141460000000100141008000002000400086000000002888a000e6208b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct248Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask248 i j k =
        if 81*i.val+9*j.val+k.val = 248 then 1 else 0 := by
  decide +kernel

def mask249 : ℕ := 0x40000040310002372408000240038b60075302000000000050904080085011040008a12d020400000000d0014000098000000060b2605084000000002000400082820000002020a08000008989c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct249Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask249 i j k =
        if 81*i.val+9*j.val+k.val = 249 then 1 else 0 := by
  decide +kernel

def mask250 : ℕ := 0x400000000000000040080000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct250Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask250 i j k =
        if 81*i.val+9*j.val+k.val = 250 then 1 else 0 := by
  decide +kernel

def mask251 : ℕ := 0x1602d0d0000000e3484004af4523000409703000080600000500200810080754c082881001002054014018511085006101d48002732105480504000000c00000400101a31800c080800d629008980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct251Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask251 i j k =
        if 81*i.val+9*j.val+k.val = 251 then 1 else 0 := by
  decide +kernel

def mask252 : ℕ := 0x201000031000c0000004007000000009003000108500000001040a0091070080820202d120020000001551448002c142160000000100141008000002000400086001008002888a000c0088b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct252Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask252 i j k =
        if 81*i.val+9*j.val+k.val = 252 then 1 else 0 := by
  decide +kernel

def mask253 : ℕ := 0x200000031000c0000000006002000009003000108200000001040a0091070080820202d1200200000015510400008141560000000100141008000002000400086000000002888a000e6308b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct253Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask253 i j k =
        if 81*i.val+9*j.val+k.val = 253 then 1 else 0 := by
  decide +kernel

def mask254 : ℕ := 0x69036ca8cdf0400618cb484e523414c93a49067578421941426307c58c7a25cb6d40acbf078008d1a62320260b19015a1206b571261301430fc6b4983782cb6cd004b11a386cc3847834324c390f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct254Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask254 i j k =
        if 81*i.val+9*j.val+k.val = 254 then 1 else 0 := by
  decide +kernel

def mask255 : ℕ := 0x2a0040000008358000000440000220430b0200a8000000008000a00044210c2248a1200600000000808112000008001544000022110080000000002000402086100000000088a0000000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct255Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask255 i j k =
        if 81*i.val+9*j.val+k.val = 255 then 1 else 0 := by
  decide +kernel

def mask256 : ℕ := 0x2006c403100043580000465621233e1d8010205d0200000009320a1086c11006602a428534600009080980481f80932324000002208112400400a042841608081010369c00cc3c000a810243242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct256Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask256 i j k =
        if 81*i.val+9*j.val+k.val = 256 then 1 else 0 := by
  decide +kernel

def mask257 : ℕ := 0x200000031000c0000000006002000009003000108200000001040a0091070080820202d1200200000015510400008141760000000100141008000002000400086000000002888a000e6308b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct257Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask257 i j k =
        if 81*i.val+9*j.val+k.val = 257 then 1 else 0 := by
  decide +kernel

def mask258 : ℕ := 0x40000040310002372408000240039360075302000000000050904080085011040008a12d020400000000d001400009800000006132605084000000002000400082820000002020a00000008989c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct258Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask258 i j k =
        if 81*i.val+9*j.val+k.val = 258 then 1 else 0 := by
  decide +kernel

def mask259 : ℕ := 0x2800000000000000002800400c00000002000000000000000000600002c00000000000000040800000001000360001000004800000400000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct259Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask259 i j k =
        if 81*i.val+9*j.val+k.val = 259 then 1 else 0 := by
  decide +kernel

def mask260 : ℕ := 0x201000031000c0000004007000000009003000108500000001040a0091070080820202d120020000001551448000c142160000000100141008000002000400086001008002888a000c0088b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct260Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask260 i j k =
        if 81*i.val+9*j.val+k.val = 260 then 1 else 0 := by
  decide +kernel

def mask261 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8091040080820000d1200200000015510480001142160000000100000000000002000000002001000002c8080007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct261Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask261 i j k =
        if 81*i.val+9*j.val+k.val = 261 then 1 else 0 := by
  decide +kernel

def mask262 : ℕ := 0x10e0c0031000434800040f2403231c09301800028700000009342000c1035042828a02d120600009481d40448f008144e0c00002201014900c000000002402485001938802c0908006c30080042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct262Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask262 i j k =
        if 81*i.val+9*j.val+k.val = 262 then 1 else 0 := by
  decide +kernel

def mask263 : ℕ := 0x14d206ca8cc42d21830a744194013840429039664d86611410676054d81ee401243060998508429d0368238254a110dae102831012520101a96c1d0c937d08348541390031074c3ca3c30000200cf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct263Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask263 i j k =
        if 81*i.val+9*j.val+k.val = 263 then 1 else 0 := by
  decide +kernel

def mask264 : ℕ := 0x10000000000000000000280000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct264Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask264 i j k =
        if 81*i.val+9*j.val+k.val = 264 then 1 else 0 := by
  decide +kernel

def mask265 : ℕ := 0x58060d0c7158071e208b12b5a1d790c14451c060a81028c25294a31200841dd02622c11780238920d4c1042c60500080be4d4c21066b46a8876f48040440806404862a280051a00828f011e0d523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct265Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask265 i j k =
        if 81*i.val+9*j.val+k.val = 265 then 1 else 0 := by
  decide +kernel

def mask266 : ℕ := 0x10e0c0031000434800040f2403231c09301800028700000009342000c1035042828a02d120600009481d40448f008144a0c00002201014900c000000002402485001938802c0908006c30080042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct266Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask266 i j k =
        if 81*i.val+9*j.val+k.val = 266 then 1 else 0 := by
  decide +kernel

def mask267 : ℕ := 0x402a000031000a00040000060002294047004000a800000050904002081014082000010d020400000080511140000180154400a081116480000000000000002000100000002500008000008089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct267Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask267 i j k =
        if 81*i.val+9*j.val+k.val = 267 then 1 else 0 := by
  decide +kernel

def mask268 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct268Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask268 i j k =
        if 81*i.val+9*j.val+k.val = 268 then 1 else 0 := by
  decide +kernel

def mask269 : ℕ := 0x302c00000000000000042890420544000000000000000000000000001a801100000000000000008000000000c0200000100030180250040000001800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct269Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask269 i j k =
        if 81*i.val+9*j.val+k.val = 269 then 1 else 0 := by
  decide +kernel

def mask270 : ℕ := 0xe0900310004348000449242200000930300002870000000934080081075042828a02d120000000481d40048480810080c000022010141008000000000402484001800802c090800c420080042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct270Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask270 i j k =
        if 81*i.val+9*j.val+k.val = 270 then 1 else 0 := by
  decide +kernel

def mask271 : ℕ := 0x80020000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct271Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask271 i j k =
        if 81*i.val+9*j.val+k.val = 271 then 1 else 0 := by
  decide +kernel

def mask272 : ℕ := 0x622660ec9c0a420714ca5d1250c006788a524444704208f084d21572013635df5318adbe4a42a9c132e270846ae90412b474a943161b03039b80ec9c1fc04828d3151a213474434c10da002b4a86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct272Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask272 i j k =
        if 81*i.val+9*j.val+k.val = 272 then 1 else 0 := by
  decide +kernel

def mask273 : ℕ := 0x400000000000000000000000002104020000000005080c220000034000000212000000000000000000000091000000000000062a400000000200040008600000000048980000000098980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct273Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask273 i j k =
        if 81*i.val+9*j.val+k.val = 273 then 1 else 0 := by
  decide +kernel

def mask274 : ℕ := 0x49296ca0d95a4b0618e84d2f627624580ad10625506220c6d271cc04887a35c46904ad379a8602c0660371304bb10106dc03d521220a40c319e4389c3ec5cbccd115b0439054c38478342260d567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct274Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask274 i j k =
        if 81*i.val+9*j.val+k.val = 274 then 1 else 0 := by
  decide +kernel

def mask275 : ℕ := 0x80020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct275Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask275 i j k =
        if 81*i.val+9*j.val+k.val = 275 then 1 else 0 := by
  decide +kernel

def mask276 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct276Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask276 i j k =
        if 81*i.val+9*j.val+k.val = 276 then 1 else 0 := by
  decide +kernel

def mask277 : ℕ := 0x230444000002801044004e5401233e01333d02143200000000304a005784488a0040002000600009080811400f000002e5480a000510078004000106002082407941938800c788c00a810030000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct277Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask277 i j k =
        if 81*i.val+9*j.val+k.val = 277 then 1 else 0 := by
  decide +kernel

def mask278 : ℕ := 0x12008000031000c0000004a8710000040d0030001085400000011008009b070080820000d1200254000015510490800406060005400100000500000002000000002001000800988c0046000830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct278Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask278 i j k =
        if 81*i.val+9*j.val+k.val = 278 then 1 else 0 := by
  decide +kernel

def mask279 : ℕ := 0x8000031000c000000400700000000d303000108400000009000a0091040080820000d1200200000015510480000042160000000100000000000002000000002801000000c0180007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct279Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask279 i j k =
        if 81*i.val+9*j.val+k.val = 279 then 1 else 0 := by
  decide +kernel

def mask280 : ℕ := 0x200000031000c0000000086022000009003000108000000001040a0091070080820202d1200200000015510400008141d60000000100141008000002000400086000000002888a000e6208b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct280Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask280 i j k =
        if 81*i.val+9*j.val+k.val = 280 then 1 else 0 := by
  decide +kernel

def mask281 : ℕ := 0x10906604434320103a029180902838328a8510235f82420a28225521584c014495012202858908f01046000a1a1a808e20c4d7c30047926100d313e042813e3648582a8c2042063ca284100242863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct281Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask281 i j k =
        if 81*i.val+9*j.val+k.val = 281 then 1 else 0 := by
  decide +kernel

def mask282 : ℕ := 0x10000000000000000040200000100000000000000000000000000000000010000000000000000400000000000000000000000000200000000000080000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct282Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask282 i j k =
        if 81*i.val+9*j.val+k.val = 282 then 1 else 0 := by
  decide +kernel

def mask283 : ℕ := 0x2006c403100043580000465621233e1d8010205d0200000009320a1086c11006602a428524600009080980481f80932324000002208112400400a042841608081010369c00cc3c000a810243242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct283Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask283 i j k =
        if 81*i.val+9*j.val+k.val = 283 then 1 else 0 := by
  decide +kernel

def mask284 : ℕ := 0x200000031000c0000000086022000009003000108000000001040a0091070080820202d1200200000015510400008140d60000000100141008000002000400086000000002888a000e6208b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct284Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask284 i j k =
        if 81*i.val+9*j.val+k.val = 284 then 1 else 0 := by
  decide +kernel

def mask285 : ℕ := 0x800000001a0000000000000000000000000000000000000000000000000000000000000000000000000120000000000000000000000000002000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct285Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask285 i j k =
        if 81*i.val+9*j.val+k.val = 285 then 1 else 0 := by
  decide +kernel

def mask286 : ℕ := 0x2a004000000835800000044000022000518200a8000000000002000440410c2008a020000000000080811000000800154400002211041800000001200360208290004000042180000000010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct286Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask286 i j k =
        if 81*i.val+9*j.val+k.val = 286 then 1 else 0 := by
  decide +kernel

def mask287 : ℕ := 0x10000000000000000040200000100000000000000000000000000000000010000000000000000400000000000100000000000000200000000000080000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct287Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask287 i j k =
        if 81*i.val+9*j.val+k.val = 287 then 1 else 0 := by
  decide +kernel

def mask288 : ℕ := 0x8600031001c1c8440400700000000d8001004584000000090400809a8458c4c20800f120020000001551048480016216080a02250004000000010200008040084100080286a8c007a00020042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct288Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask288 i j k =
        if 81*i.val+9*j.val+k.val = 288 then 1 else 0 := by
  decide +kernel

def mask289 : ℕ := 0xe0d000000083480004075421231c00302800120640000008302a00500450c20088000000620009480811408f00000267c00002211000800400000200200240300193880058088049010830000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct289Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask289 i j k =
        if 81*i.val+9*j.val+k.val = 289 then 1 else 0 := by
  decide +kernel

def mask290 : ℕ := 0x8070d041480100000c15d1d42b4109123021020a84010a25ea4529d84884091103624361a828c309460cca0a8f80d289247bc40344b62849c625d142842cb608385bbab64252884689432e9a1e1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct290Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask290 i j k =
        if 81*i.val+9*j.val+k.val = 290 then 1 else 0 := by
  decide +kernel

def mask291 : ℕ := 0x2280400000200000000000000000000000000000000000000000000000000000000024000000000400108000000000000080000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct291Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask291 i j k =
        if 81*i.val+9*j.val+k.val = 291 then 1 else 0 := by
  decide +kernel

def mask292 : ℕ := 0x3100101c844000024000000000015000000000000090000008301184000a800d020000000000d00040000000000080a0224000400000001000000804048400000004a82c000000800042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct292Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask292 i j k =
        if 81*i.val+9*j.val+k.val = 292 then 1 else 0 := by
  decide +kernel

def mask293 : ℕ := 0xe0d000000083480004075421231c00302800120640000008302a00500450c20088000000620009480811408f00000067c00002211000800400000200200240300193880058088049010830000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct293Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask293 i j k =
        if 81*i.val+9*j.val+k.val = 293 then 1 else 0 := by
  decide +kernel

def mask294 : ℕ := 0x402a000031000a00040000060002294047004000a800000050904002081014082000010d0204000000805111400001801544006090116480000000000000002000120000002500008000008089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct294Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask294 i j k =
        if 81*i.val+9*j.val+k.val = 294 then 1 else 0 := by
  decide +kernel

def mask295 : ℕ := 0x3100101c8440000240000000000150000000000000900000083011840008800d020000000000d00040000000000080a0224000400000001000000804048400000004a82c000000800042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct295Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask295 i j k =
        if 81*i.val+9*j.val+k.val = 295 then 1 else 0 := by
  decide +kernel

def mask296 : ℕ := 0x302c00000000000000042890420544000000000000000000000000001a801100000000000000008000000000c02000001000301c0250040000001800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct296Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask296 i j k =
        if 81*i.val+9*j.val+k.val = 296 then 1 else 0 := by
  decide +kernel

def mask297 : ℕ := 0x400000000000008140080000000000000000000000000000000000000110000000000000000000000000000000000000000000208100000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct297Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask297 i j k =
        if 81*i.val+9*j.val+k.val = 297 then 1 else 0 := by
  decide +kernel

def mask298 : ℕ := 0x200000031000c0000000006002000009003000108200000001040a0091070080820202d1200200000015510400008101560000000100141008000002000400086000000002888a000e6208b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct298Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask298 i j k =
        if 81*i.val+9*j.val+k.val = 298 then 1 else 0 := by
  decide +kernel

def mask299 : ℕ := 0x17925604c049a070104231a8551e233edaf018264d80020c20686c3b1094c30886aa0410ef021af5084c08429e0a0052a8e330ca1141a2219462822002c5080c4051428882070ca8a684539060c49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct299Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask299 i j k =
        if 81*i.val+9*j.val+k.val = 299 then 1 else 0 := by
  decide +kernel

def mask300 : ℕ := 0x40080000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct300Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask300 i j k =
        if 81*i.val+9*j.val+k.val = 300 then 1 else 0 := by
  decide +kernel

def mask301 : ℕ := 0x592c600c71580b1e208b159603c881041f504065d02428c25297819304ac75dc62a8c512c065892044c11d38a1a8019299490c210b7a5384872f42010c0280c403972901c05cea4828410145850b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct301Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask301 i j k =
        if 81*i.val+9*j.val+k.val = 301 then 1 else 0 := by
  decide +kernel

def mask302 : ℕ := 0x200000031000c0000000006002000009003000108200000001040a0091070080820202d1200200000015510400008101470000000100141008000002000400086000000002888a000e6208b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct302Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask302 i j k =
        if 81*i.val+9*j.val+k.val = 302 then 1 else 0 := by
  decide +kernel

def mask303 : ℕ := 0x40000040310002372408000240038b60075302000000000050904080085011040008a12d020400000000d0014000090000000060b2605084000000002000400082820000002020a08000008989c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct303Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask303 i j k =
        if 81*i.val+9*j.val+k.val = 303 then 1 else 0 := by
  decide +kernel

def mask304 : ℕ := 0x400000000000000040080000000000000000000000000000000000000110000000000000000000000000000000000000000000200000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct304Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask304 i j k =
        if 81*i.val+9*j.val+k.val = 304 then 1 else 0 := by
  decide +kernel

def mask305 : ℕ := 0x1602d0d0000000e3484004af4523000409703000080600000500200810080754c082881001002054014018511085004101d48002732105480504000000c00000400101a31800c080800d629008980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct305Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask305 i j k =
        if 81*i.val+9*j.val+k.val = 305 then 1 else 0 := by
  decide +kernel

def mask306 : ℕ := 0x300400000000000000040280000140000000000000000000000000000000110000000000000000000000000000000000000000000200020000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct306Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask306 i j k =
        if 81*i.val+9*j.val+k.val = 306 then 1 else 0 := by
  decide +kernel

def mask307 : ℕ := 0x86c000000101c84404460023231c00b03500550400000008000a000b821844400a022000600009000000408f00906460080a02240044000c0001100016804878411788000e20c003430010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct307Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask307 i j k =
        if 81*i.val+9*j.val+k.val = 307 then 1 else 0 := by
  decide +kernel

def mask308 : ℕ := 0x10906604450420003a029180902838328a8510225f82420a28225521584c014495012202418908f01046000a1a1a808ea0c4d7c30047b26100d313e042813e3648582a8c2042063ca284100202861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct308Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask308 i j k =
        if 81*i.val+9*j.val+k.val = 308 then 1 else 0 := by
  decide +kernel

def mask309 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct309Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask309 i j k =
        if 81*i.val+9*j.val+k.val = 309 then 1 else 0 := by
  decide +kernel

def mask310 : ℕ := 0x1c2001e0ed58d505b0014ea7634797e92502542188522032d6c7942005aa498b313ae8abc8212d81e6233ca88be905a8a2380110273040a21c8ba7c91a87c048d51712e9140500083c8111c2fd05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct310Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask310 i j k =
        if 81*i.val+9*j.val+k.val = 310 then 1 else 0 := by
  decide +kernel

def mask311 : ℕ := 0x86c000000101c84404460023231c00b03500550400000008000a000b821844400a022000600009000000408f00906c60080a02240044000c0001100016804878411788000e20c003430010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct311Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask311 i j k =
        if 81*i.val+9*j.val+k.val = 311 then 1 else 0 := by
  decide +kernel

def mask312 : ℕ := 0x2a000031000a0004000006000a084047004000a800000050904002081014082000010d020400000080511140000180154400348c116480100000000000002000120000002500008000008089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct312Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask312 i j k =
        if 81*i.val+9*j.val+k.val = 312 then 1 else 0 := by
  decide +kernel

def mask313 : ℕ := 0x300400000000000000040280000140000000000000000000000000000000110000000000000000000000000000000000000000000200000000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct313Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask313 i j k =
        if 81*i.val+9*j.val+k.val = 313 then 1 else 0 := by
  decide +kernel

def mask314 : ℕ := 0x210e0c003100043480004e12523000409001c00028700000009302090c3021442828a02d120005400481d40049f00900080c00542201014950c000000c024024850019a140080868006c21880042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct314Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask314 i j k =
        if 81*i.val+9*j.val+k.val = 314 then 1 else 0 := by
  decide +kernel

def mask315 : ℕ := 0x402a604031001a1f264800060004a2304f501205f8000000501140020898358c6400810f0200000004885110404801821544c1302a316185100000100000082806160800802643440000000189c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct315Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask315 i j k =
        if 81*i.val+9*j.val+k.val = 315 then 1 else 0 := by
  decide +kernel

def mask316 : ℕ := 0x128060d44404c0503a029190990d3827843518220a83020a28220101580e8644c101424301ac68511044048e120f809d1a44c1c60007b260c1c4139052810c3648382aa22241428aa28f000a998e1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct316Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask316 i j k =
        if 81*i.val+9*j.val+k.val = 316 then 1 else 0 := by
  decide +kernel

def mask317 : ℕ := 0x482901e8b98e4e1b904b4a08006416a9325284608042194152e60545881664c20b020986628000b1a683e9348a49082cee43d5250000548e1ea2b29916858b4c5014b36ad0780044789c3248890d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct317Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask317 i j k =
        if 81*i.val+9*j.val+k.val = 317 then 1 else 0 := by
  decide +kernel

def mask318 : ℕ := 0x20000000000000000000000000000000000000040080000000000000000000000000000000000000000000000000000500000000000000000000000000000200000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct318Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask318 i j k =
        if 81*i.val+9*j.val+k.val = 318 then 1 else 0 := by
  decide +kernel

def mask319 : ℕ := 0x128060d44404c0503a029190990d3827843518220a83020a28220101580e8644c101424301ac68511044048a120f809d0a44c1c60007b260c1c4139052810c3648382aa22241428aa28f000a998e1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct319Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask319 i j k =
        if 81*i.val+9*j.val+k.val = 319 then 1 else 0 := by
  decide +kernel

def mask320 : ℕ := 0x128060d44404c0503a029190990d3827843518220a83020a28220101580e8644c101424301ac68511044048e120f809d0a44c1c60007b260c1c4139052810c3648382aa22241428aa28f000a998e1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct320Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask320 i j k =
        if 81*i.val+9*j.val+k.val = 320 then 1 else 0 := by
  decide +kernel

def mask321 : ℕ := 0x2a000031000a0004000006000a084047004000a800000050904002081014082000010d0204000000805111400001801544002684116480100000000000002000100000002500008000008089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct321Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask321 i j k =
        if 81*i.val+9*j.val+k.val = 321 then 1 else 0 := by
  decide +kernel

def mask322 : ℕ := 0x402a004000000837220800044004a23000518200a8000000000002000440450c2008a020000000000080811000000980154400422a71041810000001200360208292004000042180000000010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct322Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask322 i j k =
        if 81*i.val+9*j.val+k.val = 322 then 1 else 0 := by
  decide +kernel

def mask323 : ℕ := 0x210e0c003100043480004e12523000409001c00028700000009302090c3021442828a02d120005400481d40049f00900080d00542201014950c000000c02402485001f3100080868006c21880042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct323Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask323 i j k =
        if 81*i.val+9*j.val+k.val = 323 then 1 else 0 := by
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
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  change ∀ row : Fin 567, (162 ≤ row.val ∧ row.val < 324) →
    ∃ v : Fin 625 → ℤ,
      (OMA.SevenNineBoolBridge.packedA.map
        (Int.castRingHom (ZMod 2))).mulVec
        (fun c => (v c : ZMod 2)) =
      fun r => if r = row then 1 else 0
  intro row hr
  have cases : row.val = 162 ∨
      row.val = 163 ∨
      row.val = 164 ∨
      row.val = 165 ∨
      row.val = 166 ∨
      row.val = 167 ∨
      row.val = 168 ∨
      row.val = 169 ∨
      row.val = 170 ∨
      row.val = 171 ∨
      row.val = 172 ∨
      row.val = 173 ∨
      row.val = 174 ∨
      row.val = 175 ∨
      row.val = 176 ∨
      row.val = 177 ∨
      row.val = 178 ∨
      row.val = 179 ∨
      row.val = 180 ∨
      row.val = 181 ∨
      row.val = 182 ∨
      row.val = 183 ∨
      row.val = 184 ∨
      row.val = 185 ∨
      row.val = 186 ∨
      row.val = 187 ∨
      row.val = 188 ∨
      row.val = 189 ∨
      row.val = 190 ∨
      row.val = 191 ∨
      row.val = 192 ∨
      row.val = 193 ∨
      row.val = 194 ∨
      row.val = 195 ∨
      row.val = 196 ∨
      row.val = 197 ∨
      row.val = 198 ∨
      row.val = 199 ∨
      row.val = 200 ∨
      row.val = 201 ∨
      row.val = 202 ∨
      row.val = 203 ∨
      row.val = 204 ∨
      row.val = 205 ∨
      row.val = 206 ∨
      row.val = 207 ∨
      row.val = 208 ∨
      row.val = 209 ∨
      row.val = 210 ∨
      row.val = 211 ∨
      row.val = 212 ∨
      row.val = 213 ∨
      row.val = 214 ∨
      row.val = 215 ∨
      row.val = 216 ∨
      row.val = 217 ∨
      row.val = 218 ∨
      row.val = 219 ∨
      row.val = 220 ∨
      row.val = 221 ∨
      row.val = 222 ∨
      row.val = 223 ∨
      row.val = 224 ∨
      row.val = 225 ∨
      row.val = 226 ∨
      row.val = 227 ∨
      row.val = 228 ∨
      row.val = 229 ∨
      row.val = 230 ∨
      row.val = 231 ∨
      row.val = 232 ∨
      row.val = 233 ∨
      row.val = 234 ∨
      row.val = 235 ∨
      row.val = 236 ∨
      row.val = 237 ∨
      row.val = 238 ∨
      row.val = 239 ∨
      row.val = 240 ∨
      row.val = 241 ∨
      row.val = 242 ∨
      row.val = 243 ∨
      row.val = 244 ∨
      row.val = 245 ∨
      row.val = 246 ∨
      row.val = 247 ∨
      row.val = 248 ∨
      row.val = 249 ∨
      row.val = 250 ∨
      row.val = 251 ∨
      row.val = 252 ∨
      row.val = 253 ∨
      row.val = 254 ∨
      row.val = 255 ∨
      row.val = 256 ∨
      row.val = 257 ∨
      row.val = 258 ∨
      row.val = 259 ∨
      row.val = 260 ∨
      row.val = 261 ∨
      row.val = 262 ∨
      row.val = 263 ∨
      row.val = 264 ∨
      row.val = 265 ∨
      row.val = 266 ∨
      row.val = 267 ∨
      row.val = 268 ∨
      row.val = 269 ∨
      row.val = 270 ∨
      row.val = 271 ∨
      row.val = 272 ∨
      row.val = 273 ∨
      row.val = 274 ∨
      row.val = 275 ∨
      row.val = 276 ∨
      row.val = 277 ∨
      row.val = 278 ∨
      row.val = 279 ∨
      row.val = 280 ∨
      row.val = 281 ∨
      row.val = 282 ∨
      row.val = 283 ∨
      row.val = 284 ∨
      row.val = 285 ∨
      row.val = 286 ∨
      row.val = 287 ∨
      row.val = 288 ∨
      row.val = 289 ∨
      row.val = 290 ∨
      row.val = 291 ∨
      row.val = 292 ∨
      row.val = 293 ∨
      row.val = 294 ∨
      row.val = 295 ∨
      row.val = 296 ∨
      row.val = 297 ∨
      row.val = 298 ∨
      row.val = 299 ∨
      row.val = 300 ∨
      row.val = 301 ∨
      row.val = 302 ∨
      row.val = 303 ∨
      row.val = 304 ∨
      row.val = 305 ∨
      row.val = 306 ∨
      row.val = 307 ∨
      row.val = 308 ∨
      row.val = 309 ∨
      row.val = 310 ∨
      row.val = 311 ∨
      row.val = 312 ∨
      row.val = 313 ∨
      row.val = 314 ∨
      row.val = 315 ∨
      row.val = 316 ∨
      row.val = 317 ∨
      row.val = 318 ∨
      row.val = 319 ∨
      row.val = 320 ∨
      row.val = 321 ∨
      row.val = 322 ∨
      row.val = 323 := by
    have hlt := row.isLt
    omega
  rcases cases with h162 | h163 | h164 | h165 | h166 | h167 | h168 | h169 | h170 | h171 | h172 | h173 | h174 | h175 | h176 | h177 | h178 | h179 | h180 | h181 | h182 | h183 | h184 | h185 | h186 | h187 | h188 | h189 | h190 | h191 | h192 | h193 | h194 | h195 | h196 | h197 | h198 | h199 | h200 | h201 | h202 | h203 | h204 | h205 | h206 | h207 | h208 | h209 | h210 | h211 | h212 | h213 | h214 | h215 | h216 | h217 | h218 | h219 | h220 | h221 | h222 | h223 | h224 | h225 | h226 | h227 | h228 | h229 | h230 | h231 | h232 | h233 | h234 | h235 | h236 | h237 | h238 | h239 | h240 | h241 | h242 | h243 | h244 | h245 | h246 | h247 | h248 | h249 | h250 | h251 | h252 | h253 | h254 | h255 | h256 | h257 | h258 | h259 | h260 | h261 | h262 | h263 | h264 | h265 | h266 | h267 | h268 | h269 | h270 | h271 | h272 | h273 | h274 | h275 | h276 | h277 | h278 | h279 | h280 | h281 | h282 | h283 | h284 | h285 | h286 | h287 | h288 | h289 | h290 | h291 | h292 | h293 | h294 | h295 | h296 | h297 | h298 | h299 | h300 | h301 | h302 | h303 | h304 | h305 | h306 | h307 | h308 | h309 | h310 | h311 | h312 | h313 | h314 | h315 | h316 | h317 | h318 | h319 | h320 | h321 | h322 | h323
  · have heq : row = (162 : Fin 567) := Fin.ext h162
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask162 162
      OMA.SevenNineBoolBridge.direct162Z
  · have heq : row = (163 : Fin 567) := Fin.ext h163
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask163 163
      OMA.SevenNineBoolBridge.direct163Z
  · have heq : row = (164 : Fin 567) := Fin.ext h164
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask164 164
      OMA.SevenNineBoolBridge.direct164Z
  · have heq : row = (165 : Fin 567) := Fin.ext h165
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask165 165
      OMA.SevenNineBoolBridge.direct165Z
  · have heq : row = (166 : Fin 567) := Fin.ext h166
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask166 166
      OMA.SevenNineBoolBridge.direct166Z
  · have heq : row = (167 : Fin 567) := Fin.ext h167
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask167 167
      OMA.SevenNineBoolBridge.direct167Z
  · have heq : row = (168 : Fin 567) := Fin.ext h168
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask168 168
      OMA.SevenNineBoolBridge.direct168Z
  · have heq : row = (169 : Fin 567) := Fin.ext h169
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask169 169
      OMA.SevenNineBoolBridge.direct169Z
  · have heq : row = (170 : Fin 567) := Fin.ext h170
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask170 170
      OMA.SevenNineBoolBridge.direct170Z
  · have heq : row = (171 : Fin 567) := Fin.ext h171
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask171 171
      OMA.SevenNineBoolBridge.direct171Z
  · have heq : row = (172 : Fin 567) := Fin.ext h172
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask172 172
      OMA.SevenNineBoolBridge.direct172Z
  · have heq : row = (173 : Fin 567) := Fin.ext h173
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask173 173
      OMA.SevenNineBoolBridge.direct173Z
  · have heq : row = (174 : Fin 567) := Fin.ext h174
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask174 174
      OMA.SevenNineBoolBridge.direct174Z
  · have heq : row = (175 : Fin 567) := Fin.ext h175
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask175 175
      OMA.SevenNineBoolBridge.direct175Z
  · have heq : row = (176 : Fin 567) := Fin.ext h176
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask176 176
      OMA.SevenNineBoolBridge.direct176Z
  · have heq : row = (177 : Fin 567) := Fin.ext h177
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask177 177
      OMA.SevenNineBoolBridge.direct177Z
  · have heq : row = (178 : Fin 567) := Fin.ext h178
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask178 178
      OMA.SevenNineBoolBridge.direct178Z
  · have heq : row = (179 : Fin 567) := Fin.ext h179
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask179 179
      OMA.SevenNineBoolBridge.direct179Z
  · have heq : row = (180 : Fin 567) := Fin.ext h180
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask180 180
      OMA.SevenNineBoolBridge.direct180Z
  · have heq : row = (181 : Fin 567) := Fin.ext h181
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask181 181
      OMA.SevenNineBoolBridge.direct181Z
  · have heq : row = (182 : Fin 567) := Fin.ext h182
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask182 182
      OMA.SevenNineBoolBridge.direct182Z
  · have heq : row = (183 : Fin 567) := Fin.ext h183
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask183 183
      OMA.SevenNineBoolBridge.direct183Z
  · have heq : row = (184 : Fin 567) := Fin.ext h184
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask184 184
      OMA.SevenNineBoolBridge.direct184Z
  · have heq : row = (185 : Fin 567) := Fin.ext h185
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask185 185
      OMA.SevenNineBoolBridge.direct185Z
  · have heq : row = (186 : Fin 567) := Fin.ext h186
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask186 186
      OMA.SevenNineBoolBridge.direct186Z
  · have heq : row = (187 : Fin 567) := Fin.ext h187
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask187 187
      OMA.SevenNineBoolBridge.direct187Z
  · have heq : row = (188 : Fin 567) := Fin.ext h188
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask188 188
      OMA.SevenNineBoolBridge.direct188Z
  · have heq : row = (189 : Fin 567) := Fin.ext h189
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask189 189
      OMA.SevenNineBoolBridge.direct189Z
  · have heq : row = (190 : Fin 567) := Fin.ext h190
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask190 190
      OMA.SevenNineBoolBridge.direct190Z
  · have heq : row = (191 : Fin 567) := Fin.ext h191
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask191 191
      OMA.SevenNineBoolBridge.direct191Z
  · have heq : row = (192 : Fin 567) := Fin.ext h192
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask192 192
      OMA.SevenNineBoolBridge.direct192Z
  · have heq : row = (193 : Fin 567) := Fin.ext h193
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask193 193
      OMA.SevenNineBoolBridge.direct193Z
  · have heq : row = (194 : Fin 567) := Fin.ext h194
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask194 194
      OMA.SevenNineBoolBridge.direct194Z
  · have heq : row = (195 : Fin 567) := Fin.ext h195
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask195 195
      OMA.SevenNineBoolBridge.direct195Z
  · have heq : row = (196 : Fin 567) := Fin.ext h196
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask196 196
      OMA.SevenNineBoolBridge.direct196Z
  · have heq : row = (197 : Fin 567) := Fin.ext h197
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask197 197
      OMA.SevenNineBoolBridge.direct197Z
  · have heq : row = (198 : Fin 567) := Fin.ext h198
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask198 198
      OMA.SevenNineBoolBridge.direct198Z
  · have heq : row = (199 : Fin 567) := Fin.ext h199
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask199 199
      OMA.SevenNineBoolBridge.direct199Z
  · have heq : row = (200 : Fin 567) := Fin.ext h200
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask200 200
      OMA.SevenNineBoolBridge.direct200Z
  · have heq : row = (201 : Fin 567) := Fin.ext h201
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask201 201
      OMA.SevenNineBoolBridge.direct201Z
  · have heq : row = (202 : Fin 567) := Fin.ext h202
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask202 202
      OMA.SevenNineBoolBridge.direct202Z
  · have heq : row = (203 : Fin 567) := Fin.ext h203
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask203 203
      OMA.SevenNineBoolBridge.direct203Z
  · have heq : row = (204 : Fin 567) := Fin.ext h204
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask204 204
      OMA.SevenNineBoolBridge.direct204Z
  · have heq : row = (205 : Fin 567) := Fin.ext h205
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask205 205
      OMA.SevenNineBoolBridge.direct205Z
  · have heq : row = (206 : Fin 567) := Fin.ext h206
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask206 206
      OMA.SevenNineBoolBridge.direct206Z
  · have heq : row = (207 : Fin 567) := Fin.ext h207
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask207 207
      OMA.SevenNineBoolBridge.direct207Z
  · have heq : row = (208 : Fin 567) := Fin.ext h208
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask208 208
      OMA.SevenNineBoolBridge.direct208Z
  · have heq : row = (209 : Fin 567) := Fin.ext h209
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask209 209
      OMA.SevenNineBoolBridge.direct209Z
  · have heq : row = (210 : Fin 567) := Fin.ext h210
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask210 210
      OMA.SevenNineBoolBridge.direct210Z
  · have heq : row = (211 : Fin 567) := Fin.ext h211
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask211 211
      OMA.SevenNineBoolBridge.direct211Z
  · have heq : row = (212 : Fin 567) := Fin.ext h212
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask212 212
      OMA.SevenNineBoolBridge.direct212Z
  · have heq : row = (213 : Fin 567) := Fin.ext h213
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask213 213
      OMA.SevenNineBoolBridge.direct213Z
  · have heq : row = (214 : Fin 567) := Fin.ext h214
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask214 214
      OMA.SevenNineBoolBridge.direct214Z
  · have heq : row = (215 : Fin 567) := Fin.ext h215
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask215 215
      OMA.SevenNineBoolBridge.direct215Z
  · have heq : row = (216 : Fin 567) := Fin.ext h216
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask216 216
      OMA.SevenNineBoolBridge.direct216Z
  · have heq : row = (217 : Fin 567) := Fin.ext h217
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask217 217
      OMA.SevenNineBoolBridge.direct217Z
  · have heq : row = (218 : Fin 567) := Fin.ext h218
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask218 218
      OMA.SevenNineBoolBridge.direct218Z
  · have heq : row = (219 : Fin 567) := Fin.ext h219
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask219 219
      OMA.SevenNineBoolBridge.direct219Z
  · have heq : row = (220 : Fin 567) := Fin.ext h220
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask220 220
      OMA.SevenNineBoolBridge.direct220Z
  · have heq : row = (221 : Fin 567) := Fin.ext h221
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask221 221
      OMA.SevenNineBoolBridge.direct221Z
  · have heq : row = (222 : Fin 567) := Fin.ext h222
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask222 222
      OMA.SevenNineBoolBridge.direct222Z
  · have heq : row = (223 : Fin 567) := Fin.ext h223
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask223 223
      OMA.SevenNineBoolBridge.direct223Z
  · have heq : row = (224 : Fin 567) := Fin.ext h224
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask224 224
      OMA.SevenNineBoolBridge.direct224Z
  · have heq : row = (225 : Fin 567) := Fin.ext h225
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask225 225
      OMA.SevenNineBoolBridge.direct225Z
  · have heq : row = (226 : Fin 567) := Fin.ext h226
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask226 226
      OMA.SevenNineBoolBridge.direct226Z
  · have heq : row = (227 : Fin 567) := Fin.ext h227
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask227 227
      OMA.SevenNineBoolBridge.direct227Z
  · have heq : row = (228 : Fin 567) := Fin.ext h228
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask228 228
      OMA.SevenNineBoolBridge.direct228Z
  · have heq : row = (229 : Fin 567) := Fin.ext h229
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask229 229
      OMA.SevenNineBoolBridge.direct229Z
  · have heq : row = (230 : Fin 567) := Fin.ext h230
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask230 230
      OMA.SevenNineBoolBridge.direct230Z
  · have heq : row = (231 : Fin 567) := Fin.ext h231
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask231 231
      OMA.SevenNineBoolBridge.direct231Z
  · have heq : row = (232 : Fin 567) := Fin.ext h232
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask232 232
      OMA.SevenNineBoolBridge.direct232Z
  · have heq : row = (233 : Fin 567) := Fin.ext h233
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask233 233
      OMA.SevenNineBoolBridge.direct233Z
  · have heq : row = (234 : Fin 567) := Fin.ext h234
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask234 234
      OMA.SevenNineBoolBridge.direct234Z
  · have heq : row = (235 : Fin 567) := Fin.ext h235
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask235 235
      OMA.SevenNineBoolBridge.direct235Z
  · have heq : row = (236 : Fin 567) := Fin.ext h236
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask236 236
      OMA.SevenNineBoolBridge.direct236Z
  · have heq : row = (237 : Fin 567) := Fin.ext h237
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask237 237
      OMA.SevenNineBoolBridge.direct237Z
  · have heq : row = (238 : Fin 567) := Fin.ext h238
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask238 238
      OMA.SevenNineBoolBridge.direct238Z
  · have heq : row = (239 : Fin 567) := Fin.ext h239
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask239 239
      OMA.SevenNineBoolBridge.direct239Z
  · have heq : row = (240 : Fin 567) := Fin.ext h240
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask240 240
      OMA.SevenNineBoolBridge.direct240Z
  · have heq : row = (241 : Fin 567) := Fin.ext h241
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask241 241
      OMA.SevenNineBoolBridge.direct241Z
  · have heq : row = (242 : Fin 567) := Fin.ext h242
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask242 242
      OMA.SevenNineBoolBridge.direct242Z
  · have heq : row = (243 : Fin 567) := Fin.ext h243
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask243 243
      OMA.SevenNineBoolBridge.direct243Z
  · have heq : row = (244 : Fin 567) := Fin.ext h244
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask244 244
      OMA.SevenNineBoolBridge.direct244Z
  · have heq : row = (245 : Fin 567) := Fin.ext h245
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask245 245
      OMA.SevenNineBoolBridge.direct245Z
  · have heq : row = (246 : Fin 567) := Fin.ext h246
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask246 246
      OMA.SevenNineBoolBridge.direct246Z
  · have heq : row = (247 : Fin 567) := Fin.ext h247
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask247 247
      OMA.SevenNineBoolBridge.direct247Z
  · have heq : row = (248 : Fin 567) := Fin.ext h248
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask248 248
      OMA.SevenNineBoolBridge.direct248Z
  · have heq : row = (249 : Fin 567) := Fin.ext h249
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask249 249
      OMA.SevenNineBoolBridge.direct249Z
  · have heq : row = (250 : Fin 567) := Fin.ext h250
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask250 250
      OMA.SevenNineBoolBridge.direct250Z
  · have heq : row = (251 : Fin 567) := Fin.ext h251
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask251 251
      OMA.SevenNineBoolBridge.direct251Z
  · have heq : row = (252 : Fin 567) := Fin.ext h252
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask252 252
      OMA.SevenNineBoolBridge.direct252Z
  · have heq : row = (253 : Fin 567) := Fin.ext h253
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask253 253
      OMA.SevenNineBoolBridge.direct253Z
  · have heq : row = (254 : Fin 567) := Fin.ext h254
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask254 254
      OMA.SevenNineBoolBridge.direct254Z
  · have heq : row = (255 : Fin 567) := Fin.ext h255
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask255 255
      OMA.SevenNineBoolBridge.direct255Z
  · have heq : row = (256 : Fin 567) := Fin.ext h256
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask256 256
      OMA.SevenNineBoolBridge.direct256Z
  · have heq : row = (257 : Fin 567) := Fin.ext h257
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask257 257
      OMA.SevenNineBoolBridge.direct257Z
  · have heq : row = (258 : Fin 567) := Fin.ext h258
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask258 258
      OMA.SevenNineBoolBridge.direct258Z
  · have heq : row = (259 : Fin 567) := Fin.ext h259
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask259 259
      OMA.SevenNineBoolBridge.direct259Z
  · have heq : row = (260 : Fin 567) := Fin.ext h260
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask260 260
      OMA.SevenNineBoolBridge.direct260Z
  · have heq : row = (261 : Fin 567) := Fin.ext h261
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask261 261
      OMA.SevenNineBoolBridge.direct261Z
  · have heq : row = (262 : Fin 567) := Fin.ext h262
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask262 262
      OMA.SevenNineBoolBridge.direct262Z
  · have heq : row = (263 : Fin 567) := Fin.ext h263
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask263 263
      OMA.SevenNineBoolBridge.direct263Z
  · have heq : row = (264 : Fin 567) := Fin.ext h264
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask264 264
      OMA.SevenNineBoolBridge.direct264Z
  · have heq : row = (265 : Fin 567) := Fin.ext h265
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask265 265
      OMA.SevenNineBoolBridge.direct265Z
  · have heq : row = (266 : Fin 567) := Fin.ext h266
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask266 266
      OMA.SevenNineBoolBridge.direct266Z
  · have heq : row = (267 : Fin 567) := Fin.ext h267
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask267 267
      OMA.SevenNineBoolBridge.direct267Z
  · have heq : row = (268 : Fin 567) := Fin.ext h268
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask268 268
      OMA.SevenNineBoolBridge.direct268Z
  · have heq : row = (269 : Fin 567) := Fin.ext h269
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask269 269
      OMA.SevenNineBoolBridge.direct269Z
  · have heq : row = (270 : Fin 567) := Fin.ext h270
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask270 270
      OMA.SevenNineBoolBridge.direct270Z
  · have heq : row = (271 : Fin 567) := Fin.ext h271
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask271 271
      OMA.SevenNineBoolBridge.direct271Z
  · have heq : row = (272 : Fin 567) := Fin.ext h272
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask272 272
      OMA.SevenNineBoolBridge.direct272Z
  · have heq : row = (273 : Fin 567) := Fin.ext h273
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask273 273
      OMA.SevenNineBoolBridge.direct273Z
  · have heq : row = (274 : Fin 567) := Fin.ext h274
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask274 274
      OMA.SevenNineBoolBridge.direct274Z
  · have heq : row = (275 : Fin 567) := Fin.ext h275
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask275 275
      OMA.SevenNineBoolBridge.direct275Z
  · have heq : row = (276 : Fin 567) := Fin.ext h276
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask276 276
      OMA.SevenNineBoolBridge.direct276Z
  · have heq : row = (277 : Fin 567) := Fin.ext h277
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask277 277
      OMA.SevenNineBoolBridge.direct277Z
  · have heq : row = (278 : Fin 567) := Fin.ext h278
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask278 278
      OMA.SevenNineBoolBridge.direct278Z
  · have heq : row = (279 : Fin 567) := Fin.ext h279
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask279 279
      OMA.SevenNineBoolBridge.direct279Z
  · have heq : row = (280 : Fin 567) := Fin.ext h280
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask280 280
      OMA.SevenNineBoolBridge.direct280Z
  · have heq : row = (281 : Fin 567) := Fin.ext h281
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask281 281
      OMA.SevenNineBoolBridge.direct281Z
  · have heq : row = (282 : Fin 567) := Fin.ext h282
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask282 282
      OMA.SevenNineBoolBridge.direct282Z
  · have heq : row = (283 : Fin 567) := Fin.ext h283
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask283 283
      OMA.SevenNineBoolBridge.direct283Z
  · have heq : row = (284 : Fin 567) := Fin.ext h284
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask284 284
      OMA.SevenNineBoolBridge.direct284Z
  · have heq : row = (285 : Fin 567) := Fin.ext h285
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask285 285
      OMA.SevenNineBoolBridge.direct285Z
  · have heq : row = (286 : Fin 567) := Fin.ext h286
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask286 286
      OMA.SevenNineBoolBridge.direct286Z
  · have heq : row = (287 : Fin 567) := Fin.ext h287
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask287 287
      OMA.SevenNineBoolBridge.direct287Z
  · have heq : row = (288 : Fin 567) := Fin.ext h288
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask288 288
      OMA.SevenNineBoolBridge.direct288Z
  · have heq : row = (289 : Fin 567) := Fin.ext h289
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask289 289
      OMA.SevenNineBoolBridge.direct289Z
  · have heq : row = (290 : Fin 567) := Fin.ext h290
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask290 290
      OMA.SevenNineBoolBridge.direct290Z
  · have heq : row = (291 : Fin 567) := Fin.ext h291
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask291 291
      OMA.SevenNineBoolBridge.direct291Z
  · have heq : row = (292 : Fin 567) := Fin.ext h292
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask292 292
      OMA.SevenNineBoolBridge.direct292Z
  · have heq : row = (293 : Fin 567) := Fin.ext h293
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask293 293
      OMA.SevenNineBoolBridge.direct293Z
  · have heq : row = (294 : Fin 567) := Fin.ext h294
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask294 294
      OMA.SevenNineBoolBridge.direct294Z
  · have heq : row = (295 : Fin 567) := Fin.ext h295
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask295 295
      OMA.SevenNineBoolBridge.direct295Z
  · have heq : row = (296 : Fin 567) := Fin.ext h296
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask296 296
      OMA.SevenNineBoolBridge.direct296Z
  · have heq : row = (297 : Fin 567) := Fin.ext h297
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask297 297
      OMA.SevenNineBoolBridge.direct297Z
  · have heq : row = (298 : Fin 567) := Fin.ext h298
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask298 298
      OMA.SevenNineBoolBridge.direct298Z
  · have heq : row = (299 : Fin 567) := Fin.ext h299
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask299 299
      OMA.SevenNineBoolBridge.direct299Z
  · have heq : row = (300 : Fin 567) := Fin.ext h300
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask300 300
      OMA.SevenNineBoolBridge.direct300Z
  · have heq : row = (301 : Fin 567) := Fin.ext h301
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask301 301
      OMA.SevenNineBoolBridge.direct301Z
  · have heq : row = (302 : Fin 567) := Fin.ext h302
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask302 302
      OMA.SevenNineBoolBridge.direct302Z
  · have heq : row = (303 : Fin 567) := Fin.ext h303
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask303 303
      OMA.SevenNineBoolBridge.direct303Z
  · have heq : row = (304 : Fin 567) := Fin.ext h304
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask304 304
      OMA.SevenNineBoolBridge.direct304Z
  · have heq : row = (305 : Fin 567) := Fin.ext h305
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask305 305
      OMA.SevenNineBoolBridge.direct305Z
  · have heq : row = (306 : Fin 567) := Fin.ext h306
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask306 306
      OMA.SevenNineBoolBridge.direct306Z
  · have heq : row = (307 : Fin 567) := Fin.ext h307
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask307 307
      OMA.SevenNineBoolBridge.direct307Z
  · have heq : row = (308 : Fin 567) := Fin.ext h308
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask308 308
      OMA.SevenNineBoolBridge.direct308Z
  · have heq : row = (309 : Fin 567) := Fin.ext h309
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask309 309
      OMA.SevenNineBoolBridge.direct309Z
  · have heq : row = (310 : Fin 567) := Fin.ext h310
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask310 310
      OMA.SevenNineBoolBridge.direct310Z
  · have heq : row = (311 : Fin 567) := Fin.ext h311
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask311 311
      OMA.SevenNineBoolBridge.direct311Z
  · have heq : row = (312 : Fin 567) := Fin.ext h312
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask312 312
      OMA.SevenNineBoolBridge.direct312Z
  · have heq : row = (313 : Fin 567) := Fin.ext h313
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask313 313
      OMA.SevenNineBoolBridge.direct313Z
  · have heq : row = (314 : Fin 567) := Fin.ext h314
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask314 314
      OMA.SevenNineBoolBridge.direct314Z
  · have heq : row = (315 : Fin 567) := Fin.ext h315
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask315 315
      OMA.SevenNineBoolBridge.direct315Z
  · have heq : row = (316 : Fin 567) := Fin.ext h316
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask316 316
      OMA.SevenNineBoolBridge.direct316Z
  · have heq : row = (317 : Fin 567) := Fin.ext h317
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask317 317
      OMA.SevenNineBoolBridge.direct317Z
  · have heq : row = (318 : Fin 567) := Fin.ext h318
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask318 318
      OMA.SevenNineBoolBridge.direct318Z
  · have heq : row = (319 : Fin 567) := Fin.ext h319
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask319 319
      OMA.SevenNineBoolBridge.direct319Z
  · have heq : row = (320 : Fin 567) := Fin.ext h320
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask320 320
      OMA.SevenNineBoolBridge.direct320Z
  · have heq : row = (321 : Fin 567) := Fin.ext h321
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask321 321
      OMA.SevenNineBoolBridge.direct321Z
  · have heq : row = (322 : Fin 567) := Fin.ext h322
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask322 322
      OMA.SevenNineBoolBridge.direct322Z
  · have heq : row = (323 : Fin 567) := Fin.ext h323
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask323 323
      OMA.SevenNineBoolBridge.direct323Z
