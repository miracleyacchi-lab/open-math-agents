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

def mask324 : ℕ := 0x40240d4075c20203a82846a5801792a1845002018844080004130000094064180020051d0006214184001c0048f203900a320075207010501147600020000004079318ac6005288a40d210c30042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct324Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask324 i j k =
        if 81*i.val+9*j.val+k.val = 324 then 1 else 0 := by
  decide +kernel

def mask325 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000020000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct325Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask325 i j k =
        if 81*i.val+9*j.val+k.val = 325 then 1 else 0 := by
  decide +kernel

def mask326 : ℕ := 0x622e60ec9c004e0714ea9615508006789a524445780208f0f4c7175a0e8605d75b18a8af1802869062276d0493e10416d4058943030b42ca93a2699d3ec54828d1150a61147ccaac10a000a0c346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct326Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask326 i j k =
        if 81*i.val+9*j.val+k.val = 326 then 1 else 0 := by
  decide +kernel

def mask327 : ℕ := 0x2800000000000000000800000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct327Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask327 i j k =
        if 81*i.val+9*j.val+k.val = 327 then 1 else 0 := by
  decide +kernel

def mask328 : ℕ := 0xc003000000000000000000800000400000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct328Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask328 i j k =
        if 81*i.val+9*j.val+k.val = 328 then 1 else 0 := by
  decide +kernel

def mask329 : ℕ := 0x10e0c000000043480004074423231c11300000028500000008300200010350c2808a020000600009481800408f00840120c00002211040000c000010001602485001978800c0908006c30000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct329Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask329 i j k =
        if 81*i.val+9*j.val+k.val = 329 then 1 else 0 := by
  decide +kernel

def mask330 : ℕ := 0x16223000000000a0004000a801002309d87024000a82400005081008800b0544020202120100405588080051081080f144e44002310015084d0800001005040208410001d00040062c0a012888980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct330Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask330 i j k =
        if 81*i.val+9*j.val+k.val = 330 then 1 else 0 := by
  decide +kernel

def mask331 : ℕ := 0x2000000000000000000800000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct331Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask331 i j k =
        if 81*i.val+9*j.val+k.val = 331 then 1 else 0 := by
  decide +kernel

def mask332 : ℕ := 0x40240d4075c20203a82846a5801792a1845002018844080004130000094064180020051d0006214184001c0048f003900a320075207010501147600020000004079318ac6005288a40d210c30042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct332Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask332 i j k =
        if 81*i.val+9*j.val+k.val = 332 then 1 else 0 := by
  decide +kernel

def mask333 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct333Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask333 i j k =
        if 81*i.val+9*j.val+k.val = 333 then 1 else 0 := by
  decide +kernel

def mask334 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct334Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask334 i j k =
        if 81*i.val+9*j.val+k.val = 334 then 1 else 0 := by
  decide +kernel

def mask335 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct335Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask335 i j k =
        if 81*i.val+9*j.val+k.val = 335 then 1 else 0 := by
  decide +kernel

def mask336 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct336Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask336 i j k =
        if 81*i.val+9*j.val+k.val = 336 then 1 else 0 := by
  decide +kernel

def mask337 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct337Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask337 i j k =
        if 81*i.val+9*j.val+k.val = 337 then 1 else 0 := by
  decide +kernel

def mask338 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct338Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask338 i j k =
        if 81*i.val+9*j.val+k.val = 338 then 1 else 0 := by
  decide +kernel

def mask339 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct339Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask339 i j k =
        if 81*i.val+9*j.val+k.val = 339 then 1 else 0 := by
  decide +kernel

def mask340 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct340Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask340 i j k =
        if 81*i.val+9*j.val+k.val = 340 then 1 else 0 := by
  decide +kernel

def mask341 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct341Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask341 i j k =
        if 81*i.val+9*j.val+k.val = 341 then 1 else 0 := by
  decide +kernel

def mask342 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8099064080820000d1200200000015510480001142160000000100000000000002000000002001000002c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct342Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask342 i j k =
        if 81*i.val+9*j.val+k.val = 342 then 1 else 0 := by
  decide +kernel

def mask343 : ℕ := 0x661000000280004400494422000000801d005f80400000001020004b86488600420220000200004808110000009021d6c80a0005104480080001120036820848408400005628404a420800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct343Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask343 i j k =
        if 81*i.val+9*j.val+k.val = 343 then 1 else 0 := by
  decide +kernel

def mask344 : ℕ := 0x310000000000000000000000000000000000000000040000020000000000000c400000000000000000000000000000000000000000000000000000000000000000000000000000000002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct344Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask344 i j k =
        if 81*i.val+9*j.val+k.val = 344 then 1 else 0 := by
  decide +kernel

def mask345 : ℕ := 0x2000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct345Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask345 i j k =
        if 81*i.val+9*j.val+k.val = 345 then 1 else 0 := by
  decide +kernel

def mask346 : ℕ := 0x310000000000000000000000000000000000000000100000080000000000000c400000000000000000000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct346Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask346 i j k =
        if 81*i.val+9*j.val+k.val = 346 then 1 else 0 := by
  decide +kernel

def mask347 : ℕ := 0x40236c4075c01603a4e80330501883689c51d20578300800041202000ce830d06824011e22020c600081d40040580492240fa0203821100891e2611120520824041700210808c2ae405002c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct347Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask347 i j k =
        if 81*i.val+9*j.val+k.val = 347 then 1 else 0 := by
  decide +kernel

def mask348 : ℕ := 0x200004000000c1f24880185c22a8a609050420108000000000000280140451c0828a420124421200001cd11800008040d6000268e700404108000002000400082830000a80c218080e6204b0000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct348Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask348 i j k =
        if 81*i.val+9*j.val+k.val = 348 then 1 else 0 := by
  decide +kernel

def mask349 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct349Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask349 i j k =
        if 81*i.val+9*j.val+k.val = 349 then 1 else 0 := by
  decide +kernel

def mask350 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8099064080820000d1200200000015510480801142160000000100000000000002000000002001000002c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct350Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask350 i j k =
        if 81*i.val+9*j.val+k.val = 350 then 1 else 0 := by
  decide +kernel

def mask351 : ℕ := 0x10e0c00310004348000449242300000930300002870000000934080081075042828a02d120000000481d40048480810080c00002201014100c000000000402484001800802c0908006c20080042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct351Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask351 i j k =
        if 81*i.val+9*j.val+k.val = 351 then 1 else 0 := by
  decide +kernel

def mask352 : ℕ := 0x2000000000000000000008002200000000000000000000000000000000000000000000000000000000000000000000008000000000000000080000000000000000000000000000000a800000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct352Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask352 i j k =
        if 81*i.val+9*j.val+k.val = 352 then 1 else 0 := by
  decide +kernel

def mask353 : ℕ := 0x622660ec9c08420714ce5c10508006788a524444704208f084d21572013635df5318a9be4802a69062e23884eae90412b4758943031b03039bb0ec9c1fc04828d3151a211474434c10da002b4a86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct353Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask353 i j k =
        if 81*i.val+9*j.val+k.val = 353 then 1 else 0 := by
  decide +kernel

def mask354 : ℕ := 0x70d4c14b805010c005d1d43f412b121118020a840286d50a4d62784da34112134058e9ac20c309420cca088f80428924720322501439e1e625d05084282a401011bab6404080840943260ad44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct354Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask354 i j k =
        if 81*i.val+9*j.val+k.val = 354 then 1 else 0 := by
  decide +kernel

def mask355 : ℕ := 0x40260ce4ddc0420714e95c124290072801d1c6012042086404d39672091845dc1016a9279002a1a132c23884ebb905001c7589130311064a8de26a9d1ec54828d51518c19440082c107200a25006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct355Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask355 i j k =
        if 81*i.val+9*j.val+k.val = 355 then 1 else 0 := by
  decide +kernel

def mask356 : ℕ := 0x121060c000002083480000cd7423000400302800120240000008202a005a0450c2008a420024028600480c91081500840686d20862611040819e500012003602486000840200480e8040c20830000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct356Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask356 i j k =
        if 81*i.val+9*j.val+k.val = 356 then 1 else 0 := by
  decide +kernel

def mask357 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct357Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask357 i j k =
        if 81*i.val+9*j.val+k.val = 357 then 1 else 0 := by
  decide +kernel

def mask358 : ℕ := 0x2a004000000835800000044000022003328020a8000000008004a00442710c2008a0200000000000808110000008001544000022110438000000012003602086100040000088a0000000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct358Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask358 i j k =
        if 81*i.val+9*j.val+k.val = 358 then 1 else 0 := by
  decide +kernel

def mask359 : ℕ := 0x10e0c00310004348000449242300000930300002870000000934080081075042828a02d120000000481d40048580810080c00002201014100c000000000402484001800802c0908006c20080042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct359Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask359 i j k =
        if 81*i.val+9*j.val+k.val = 359 then 1 else 0 := by
  decide +kernel

def mask360 : ℕ := 0x2800000000000000002800400400000000000000000000000000000200000000000000000000800000000000200000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct360Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask360 i j k =
        if 81*i.val+9*j.val+k.val = 360 then 1 else 0 := by
  decide +kernel

def mask361 : ℕ := 0x2000000000000000000008002200000000000000040000000000000000000000000000000000000000000000800000008000000000000000080000000000000000000000000000000a820000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct361Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask361 i j k =
        if 81*i.val+9*j.val+k.val = 361 then 1 else 0 := by
  decide +kernel

def mask362 : ℕ := 0x8070d042580001c84a1dd1dc2b410912301c020a84010a25e20501d82b811101430a4385a828c309460cca0a8f80d2892473c32070b62cc9c70dc042840c3648701bb3b2c20818868943269b1e3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct362Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask362 i j k =
        if 81*i.val+9*j.val+k.val = 362 then 1 else 0 := by
  decide +kernel

def mask363 : ℕ := 0x2800000000000000002800400400000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct363Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask363 i j k =
        if 81*i.val+9*j.val+k.val = 363 then 1 else 0 := by
  decide +kernel

def mask364 : ℕ := 0x20000000000000040000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct364Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask364 i j k =
        if 81*i.val+9*j.val+k.val = 364 then 1 else 0 := by
  decide +kernel

def mask365 : ℕ := 0x400024000000000480080000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct365Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask365 i j k =
        if 81*i.val+9*j.val+k.val = 365 then 1 else 0 := by
  decide +kernel

def mask366 : ℕ := 0x200000031000c0000280185222120009011800108000000001002000d1020080820242c3000208000011d10c00008040d60001a00100418008000002003400086030040a00888a000e620830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct366Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask366 i j k =
        if 81*i.val+9*j.val+k.val = 366 then 1 else 0 := by
  decide +kernel

def mask367 : ℕ := 0x2a004000000835800000044000022003518200a8000000008002200444710c2008a0200000000000808110000008001544000022110418000000012003602086100040000088a0000000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct367Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask367 i j k =
        if 81*i.val+9*j.val+k.val = 367 then 1 else 0 := by
  decide +kernel

def mask368 : ℕ := 0x2800000000000000002800400400000000000000000000000000000000000000000000000000800000000000200000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct368Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask368 i j k =
        if 81*i.val+9*j.val+k.val = 368 then 1 else 0 := by
  decide +kernel

def mask369 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8099064080820000d1200200000015510484801142160000000100000000000002000000002001000802c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct369Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask369 i j k =
        if 81*i.val+9*j.val+k.val = 369 then 1 else 0 := by
  decide +kernel

def mask370 : ℕ := 0x1140000310004348000041340000000d3030001a0040000009000a0091051042828800d120000000481d40040000004340c00002201000000000000000000240000100000080108004100020042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct370Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask370 i j k =
        if 81*i.val+9*j.val+k.val = 370 then 1 else 0 := by
  decide +kernel

def mask371 : ℕ := 0x8070d041480001c84815d1d42b4109123034020a84010a25e24529d84b851101430a4341a828c309460cca0a8f80d2892473c32070b62c49c625d042842c3648701bbab6420818868943269b1e1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct371Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask371 i j k =
        if 81*i.val+9*j.val+k.val = 371 then 1 else 0 := by
  decide +kernel

def mask372 : ℕ := 0x310000000000000240000000008000000000000000100000080000060008000f020000000000d00040000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct372Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask372 i j k =
        if 81*i.val+9*j.val+k.val = 372 then 1 else 0 := by
  decide +kernel

def mask373 : ℕ := 0x310000000000000240000000000000000000000000100000080000000000000f020000000000d00040000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct373Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask373 i j k =
        if 81*i.val+9*j.val+k.val = 373 then 1 else 0 := by
  decide +kernel

def mask374 : ℕ := 0x1602a6c0000021a1c80400c21023231818c0010047000000050034008010875846420810210062a10c0800511815000027265a0a0274154c019e5001000000824029401382024e26c044d30838980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct374Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask374 i j k =
        if 81*i.val+9*j.val+k.val = 374 then 1 else 0 := by
  decide +kernel

def mask375 : ℕ := 0x403100001f2488000240068a60005342000000000000104088085035140008800d020400000000d0014000001000000026926000101000000000000000048000000025a800800000c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct375Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask375 i j k =
        if 81*i.val+9*j.val+k.val = 375 then 1 else 0 := by
  decide +kernel

def mask376 : ℕ := 0x310000000000000240000000000000000000000000100000080000000004000f020000000000d00040000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct376Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask376 i j k =
        if 81*i.val+9*j.val+k.val = 376 then 1 else 0 := by
  decide +kernel

def mask377 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8099064080820000d1200200000015510480801142160000000100000000000002000000002001000802c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct377Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask377 i j k =
        if 81*i.val+9*j.val+k.val = 377 then 1 else 0 := by
  decide +kernel

def mask378 : ℕ := 0x8000031000c000000400700000000930340010840000000110088099064080820000d1200200000015510482001042160000000100014000000012001200003001040000c8880007a000b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct378Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask378 i j k =
        if 81*i.val+9*j.val+k.val = 378 then 1 else 0 := by
  decide +kernel

def mask379 : ℕ := 0x10660000000280004400414400000000801d005f80400000001020004b8648860042022000000000480811008000902156c80a00051044800000011200368208484084000056284004120800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct379Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask379 i j k =
        if 81*i.val+9*j.val+k.val = 379 then 1 else 0 := by
  decide +kernel

def mask380 : ℕ := 0x160560e4f9d8d51934805ddc03e1b6b98e001405507208900075a6168aba589f7120489ae0a583c0b242bc0cabe109c2360b3d22203a020388a9f4c91b80038c5707ba2b3000422050c433811cb4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct380Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask380 i j k =
        if 81*i.val+9*j.val+k.val = 380 then 1 else 0 := by
  decide +kernel

def mask381 : ℕ := 0x800000400000000000100000080000001028020000000c45080a8080420700200002120000080000000000021a80810000000000000628a820000002e01600087000351080088e01000018189c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct381Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask381 i j k =
        if 81*i.val+9*j.val+k.val = 381 then 1 else 0 := by
  decide +kernel

def mask382 : ℕ := 0x2a000031000c00000000060000000000028000a8000000001002800c107008080020290200000000005110400008001544000000110408000000012003602086100040000088a0000000810042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct382Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask382 i j k =
        if 81*i.val+9*j.val+k.val = 382 then 1 else 0 := by
  decide +kernel

def mask383 : ℕ := 0x86c0000001c1c84404460023231c11b01d005d04000000082022004a851844c008002000600009001011408f00106464080a02240004800c00010200208040184113880086aac003430800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct383Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask383 i j k =
        if 81*i.val+9*j.val+k.val = 383 then 1 else 0 := by
  decide +kernel

def mask384 : ℕ := 0x16223000044c20a0004200e9090003989c701c000a82408000481020804b0144020202130004005219080051081080d944e4e00209001111998936001005240208410011980040062c0e218880000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct384Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask384 i j k =
        if 81*i.val+9*j.val+k.val = 384 then 1 else 0 := by
  decide +kernel

def mask385 : ℕ := 0x300400000000000008040280010140000000000000000000000000000000110000000000000000000000000000000000000000000250000000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct385Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask385 i j k =
        if 81*i.val+9*j.val+k.val = 385 then 1 else 0 := by
  decide +kernel

def mask386 : ℕ := 0x8000031000c000000400700000000930340010840000000110088099064080820000d120020000001551048a001042160000000100014000000012001200003001040000c8880007a000b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct386Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask386 i j k =
        if 81*i.val+9*j.val+k.val = 386 then 1 else 0 := by
  decide +kernel

def mask387 : ℕ := 0x300400000000000000040280020140000000000000000000000000000000110000000000000000000000000000000000000000000250040000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct387Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask387 i j k =
        if 81*i.val+9*j.val+k.val = 387 then 1 else 0 := by
  decide +kernel

def mask388 : ℕ := 0x2121c0031000c0000000006001000009003000080200000001240a008b054080820202d1200200000015510400008101560000000100141004000002000400086001800002d80c000e620890042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct388Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask388 i j k =
        if 81*i.val+9*j.val+k.val = 388 then 1 else 0 := by
  decide +kernel

def mask389 : ℕ := 0x128060d4450420003a029180910938278e3518220a83020a28224101580e8644c1014202418868831046000a1a0f809f8a44d7c60047b260c1c6538052810c3648382aa22040428aa28f000a93861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct389Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask389 i j k =
        if 81*i.val+9*j.val+k.val = 389 then 1 else 0 := by
  decide +kernel

def mask390 : ℕ := 0x800000400000000000100000080000001028020000000c45080a8180420700200002120000080000000000021a80810000000000000628a820000002e01600087000351080088e01000018189c4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct390Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask390 i j k =
        if 81*i.val+9*j.val+k.val = 390 then 1 else 0 := by
  decide +kernel

def mask391 : ℕ := 0x1d206ce0ed58d505b0014ac0415886283d00542458662032d644b40105a2498f6530cc8aea312d80262374ac0a110cba907841102a3051861ccbadcd33c280c8541611101c08c2e83c3001e2ad05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct391Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask391 i j k =
        if 81*i.val+9*j.val+k.val = 391 then 1 else 0 := by
  decide +kernel

def mask392 : ℕ := 0x40236c4075c01603a4e80932501883689c51d20578300800041202000ce830d06824051f00020c6000819c00c0580492240fa02038211008d0e2601120520824041700210808c2ae405002c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct392Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask392 i j k =
        if 81*i.val+9*j.val+k.val = 392 then 1 else 0 := by
  decide +kernel

def mask393 : ℕ := 0x400000403100001f2488000240068b60005342000000000000104088085035140008800d020400000000d00140000010000000a0836000101000000000000000048000000025a800800000c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct393Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask393 i j k =
        if 81*i.val+9*j.val+k.val = 393 then 1 else 0 := by
  decide +kernel

def mask394 : ℕ := 0x300400000000000000040280020140000000000000000000000000000000110000000000000000000000000000000000000000000250000000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct394Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask394 i j k =
        if 81*i.val+9*j.val+k.val = 394 then 1 else 0 := by
  decide +kernel

def mask395 : ℕ := 0x300400000000000000040280020140000000000000000000000000001000110000000000000000000000000000000000000000000250040000000800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct395Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask395 i j k =
        if 81*i.val+9*j.val+k.val = 395 then 1 else 0 := by
  decide +kernel

def mask396 : ℕ := 0x20460008000101c84400000000000000803100550000000008140880098118444008002000000000000000000480012000081a0224000400080001000000808428408008021ea4c00a000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct396Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask396 i j k =
        if 81*i.val+9*j.val+k.val = 396 then 1 else 0 := by
  decide +kernel

def mask397 : ℕ := 0x1821c0080000000000000810230000000000001882000000002000001a02400000000000000000000000000000000043c00020000000000004000000000000c400008000004094000a000020000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct397Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask397 i j k =
        if 81*i.val+9*j.val+k.val = 397 then 1 else 0 := by
  decide +kernel

def mask398 : ℕ := 0x69296ce8b9804e1b904b484a123416e939508465d042194152e705e5883e54c74b040d87408008d1a683a1340b19092e4642b5710400548e0fc6b49916858b4c5614b15a387d4a04783432c9990d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct398Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask398 i j k =
        if 81*i.val+9*j.val+k.val = 398 then 1 else 0 := by
  decide +kernel

def mask399 : ℕ := 0x4000000000000000500040080000000000000100000000000040000000000010000000000000448000000000000000000000000000200000000000008980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct399Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask399 i j k =
        if 81*i.val+9*j.val+k.val = 399 then 1 else 0 := by
  decide +kernel

def mask400 : ℕ := 0x10000000000080000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct400Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask400 i j k =
        if 81*i.val+9*j.val+k.val = 400 then 1 else 0 := by
  decide +kernel

def mask401 : ℕ := 0x10000000000080008000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct401Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask401 i j k =
        if 81*i.val+9*j.val+k.val = 401 then 1 else 0 := by
  decide +kernel

def mask402 : ℕ := 0x4200004000000c1f24880185c227ab609050420108000000000000280140451c0828a420124421200001cd11800008040d60007282700404108000002000400082830000a80c218080e6204b0000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct402Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask402 i j k =
        if 81*i.val+9*j.val+k.val = 402 then 1 else 0 := by
  decide +kernel

def mask403 : ℕ := 0x2a000031000a00000000060000000044000000a800000050100000080000082000010d0200000000805110400000101544000000115480000000000000002000100000000000000000000089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct403Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask403 i j k =
        if 81*i.val+9*j.val+k.val = 403 then 1 else 0 := by
  decide +kernel

def mask404 : ℕ := 0x20460008000101c84400000000000000803100550000000008140880098118444008002000000000000000002480012000081a0224000400080001000000808428408008021ea4c00a000810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct404Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask404 i j k =
        if 81*i.val+9*j.val+k.val = 404 then 1 else 0 := by
  decide +kernel

def mask405 : ℕ := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct405Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask405 i j k =
        if 81*i.val+9*j.val+k.val = 405 then 1 else 0 := by
  decide +kernel

def mask406 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct406Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask406 i j k =
        if 81*i.val+9*j.val+k.val = 406 then 1 else 0 := by
  decide +kernel

def mask407 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct407Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask407 i j k =
        if 81*i.val+9*j.val+k.val = 407 then 1 else 0 := by
  decide +kernel

def mask408 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct408Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask408 i j k =
        if 81*i.val+9*j.val+k.val = 408 then 1 else 0 := by
  decide +kernel

def mask409 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct409Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask409 i j k =
        if 81*i.val+9*j.val+k.val = 409 then 1 else 0 := by
  decide +kernel

def mask410 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct410Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask410 i j k =
        if 81*i.val+9*j.val+k.val = 410 then 1 else 0 := by
  decide +kernel

def mask411 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct411Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask411 i j k =
        if 81*i.val+9*j.val+k.val = 411 then 1 else 0 := by
  decide +kernel

def mask412 : ℕ := 0x4001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct412Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask412 i j k =
        if 81*i.val+9*j.val+k.val = 412 then 1 else 0 := by
  decide +kernel

def mask413 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct413Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask413 i j k =
        if 81*i.val+9*j.val+k.val = 413 then 1 else 0 := by
  decide +kernel

def mask414 : ℕ := 0x3d0300a09c18d9183481469f53438400a50a1621207610440a76a58c8d67149f3b466c34c6a326802626212acb4980acad67217220310101132b97c83bb2c268d60711b33041888a6860098b7483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct414Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask414 i j k =
        if 81*i.val+9*j.val+k.val = 414 then 1 else 0 := by
  decide +kernel

def mask415 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct415Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask415 i j k =
        if 81*i.val+9*j.val+k.val = 415 then 1 else 0 := by
  decide +kernel

def mask416 : ℕ := 0x682901a89ed14c0618cb4c2f70262508a14986700062194142704504805255c7294aa8b672860aa066233932cae1002c7402b571260a113a0f86be9d3fc0cbccd715b2a3306088e4789c22e90a4d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct416Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask416 i j k =
        if 81*i.val+9*j.val+k.val = 416 then 1 else 0 := by
  decide +kernel

def mask417 : ℕ := 0x2a0040000008358000000440000220030b0200a8000000008040800044210c2248a0200600000000808112000008101544000022110141000000002000402086100000002088a0000000890000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct417Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask417 i j k =
        if 81*i.val+9*j.val+k.val = 417 then 1 else 0 := by
  decide +kernel

def mask418 : ℕ := 0x2a004000000835800000044000022003030200a8000000008040800044210c2208a0200600000000808110400008101544000022110141000000002000402086100000002088a0000000890000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct418Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask418 i j k =
        if 81*i.val+9*j.val+k.val = 418 then 1 else 0 := by
  decide +kernel

def mask419 : ℕ := 0x4008003c51800426d40a4655408416a8615b02c10a60088502c7ac1e19c6014b2b08bcb46280ad938663ea14a8a00828faeb3c85260003109432a4080ab063c08500b22828d001027c38114a10c9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct419Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask419 i j k =
        if 81*i.val+9*j.val+k.val = 419 then 1 else 0 := by
  decide +kernel

def mask420 : ℕ := 0x22a004031000437c02801816221222093400201a000000000900020095451042a689c0c3600208000819c02c00000041824001222010000008000090000202000130000a008000000e620020042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct420Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask420 i j k =
        if 81*i.val+9*j.val+k.val = 420 then 1 else 0 := by
  decide +kernel

def mask421 : ℕ := 0x2a004000000835800000044000022003030200a8000000008040800044210c2248a0200600000000808112000008101544000022110141000000002000402086100000002088a0000000890000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct421Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask421 i j k =
        if 81*i.val+9*j.val+k.val = 421 then 1 else 0 := by
  decide +kernel

def mask422 : ℕ := 0x3d0300a09c18d9183481469f53438400a50a1621207610440a76a58c8d67149f3b466c34c6a326802626212acb4900acad67217220310101132b97c83bb2c268d60711b33041888a6860098b7483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct422Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask422 i j k =
        if 81*i.val+9*j.val+k.val = 422 then 1 else 0 := by
  decide +kernel

def mask423 : ℕ := 0x12ee000310024000440400340000000d3021004f0500000009140a809a840806824000f120020000481d40048000116342480a00041804000000010200008220a24180000286824006300830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct423Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask423 i j k =
        if 81*i.val+9*j.val+k.val = 423 then 1 else 0 := by
  decide +kernel

def mask424 : ℕ := 0x661000000280004400494422000000801d005f00400000001020005b86488600420220000200004808110000009021d6c80a0005104480080001120036820848408400005628404a420800000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct424Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask424 i j k =
        if 81*i.val+9*j.val+k.val = 424 then 1 else 0 := by
  decide +kernel

def mask425 : ℕ := 0x362f60e4f9d8d919348059bd33e386283d0294057852089000e38417848a009669a04c9e80a386802242a5186b4909bef80f3d72202b127ad0a9f8cc13c2032c5616bb323808422050c423a13c44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct425Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask425 i j k =
        if 81*i.val+9*j.val+k.val = 425 then 1 else 0 := by
  decide +kernel

def mask426 : ℕ := 0x10000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct426Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask426 i j k =
        if 81*i.val+9*j.val+k.val = 426 then 1 else 0 := by
  decide +kernel

def mask427 : ℕ := 0x310000000000000000000000000000000000000000100000080018000080000c400000000000000000000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct427Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask427 i j k =
        if 81*i.val+9*j.val+k.val = 427 then 1 else 0 := by
  decide +kernel

def mask428 : ℕ := 0x42236c4044c01a03a4e800f1f23883680c52d20470240800040242a005f840d06004213210422c600080811000580c86296fa0203831114991626115005248248216002108204a0e40ac284b0000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct428Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask428 i j k =
        if 81*i.val+9*j.val+k.val = 428 then 1 else 0 := by
  decide +kernel

def mask429 : ℕ := 0x2a006031000a1bb488000600068e4047530200a800000050d000a0081030082000010d02040000008051114000011015440026907154901000000000000020049000000000a8008000004089c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct429Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask429 i j k =
        if 81*i.val+9*j.val+k.val = 429 then 1 else 0 := by
  decide +kernel

def mask430 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct430Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask430 i j k =
        if 81*i.val+9*j.val+k.val = 430 then 1 else 0 := by
  decide +kernel

def mask431 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8099064480820000d1200200000015510480801142160000000100000000000002000000002001001802c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct431Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask431 i j k =
        if 81*i.val+9*j.val+k.val = 431 then 1 else 0 := by
  decide +kernel

def mask432 : ℕ := 0x1144c003100240004404073423231c08b02d005c3500000009142800d280080a824202f120600009481d40448b80912720c80a00041010900c00010600248208584013800206a24006c308a0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct432Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask432 i j k =
        if 81*i.val+9*j.val+k.val = 432 then 1 else 0 := by
  decide +kernel

def mask433 : ℕ := 0x31000c0000004007000000008003000108c00000001040a0091070080820202d1200200000015510480008142160000000100141000000006000400086001000002888a0007a008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct433Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask433 i j k =
        if 81*i.val+9*j.val+k.val = 433 then 1 else 0 := by
  decide +kernel

def mask434 : ℕ := 0x680301e89890431b904b4c2b3026272882500460a862194152f04724841624cb0b02098e40c60aa066a3b820cae108502046b571041141a20f86be9c1ec78bec5105b2e330600044789c2268a9cf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct434Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask434 i j k =
        if 81*i.val+9*j.val+k.val = 434 then 1 else 0 := by
  decide +kernel

def mask435 : ℕ := 0x10002000000000000006000000100000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct435Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask435 i j k =
        if 81*i.val+9*j.val+k.val = 435 then 1 else 0 := by
  decide +kernel

def mask436 : ℕ := 0x400c0ca4ddc04a1a9c695c160290050802d3460188420864045394d20d5a24d0351209079002a1a13246b904ebb90d0048218913210002428de26a9c3fc20808530518819440808c107200235006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct436Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask436 i j k =
        if 81*i.val+9*j.val+k.val = 436 then 1 else 0 := by
  decide +kernel

def mask437 : ℕ := 0x352100bc8958d91a948b00bc03c0050105d094c0822210c15cf1473390e40c9c3e224893822584a076c0cfa96341091019c33d4220504388163b52cd36d581885695a2c390b020aa500002898fe2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct437Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask437 i j k =
        if 81*i.val+9*j.val+k.val = 437 then 1 else 0 := by
  decide +kernel

def mask438 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct438Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask438 i j k =
        if 81*i.val+9*j.val+k.val = 438 then 1 else 0 := by
  decide +kernel

def mask439 : ℕ := 0x30002000000000000006000000100000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct439Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask439 i j k =
        if 81*i.val+9*j.val+k.val = 439 then 1 else 0 := by
  decide +kernel

def mask440 : ℕ := 0x129060c003100083480000e17123000400190402120240000001206c909a031082000800f020025400480511041500140686c00542211104150c0000102c000a40000082108210848040c20820042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct440Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask440 i j k =
        if 81*i.val+9*j.val+k.val = 440 then 1 else 0 := by
  decide +kernel

def mask441 : ℕ := 0x8000031000c0000004007000000009003000108400000001040a0091070080820202d1200200000015510480008142160000000100141000000000000400086001000002888a0007a008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct441Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask441 i j k =
        if 81*i.val+9*j.val+k.val = 441 then 1 else 0 := by
  decide +kernel

def mask442 : ℕ := 0x31000c0000004007000000009003000108400000001040a0091070080820202d1200200000015510480008142160000000100141000000006000400086001000002888a0007a008b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct442Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask442 i j k =
        if 81*i.val+9*j.val+k.val = 442 then 1 else 0 := by
  decide +kernel

def mask443 : ℕ := 0x28250d0412d1011c84811039f2b6200023004031882010a25e273836850821111c10a03c3884a970046180a421580d043c233c6207004281856254000003e3c48410aa622400086868ed28c29be3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct443Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask443 i j k =
        if 81*i.val+9*j.val+k.val = 443 then 1 else 0 := by
  decide +kernel

def mask444 : ℕ := 0x4010000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct444Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask444 i j k =
        if 81*i.val+9*j.val+k.val = 444 then 1 else 0 := by
  decide +kernel

def mask445 : ℕ := 0x2a004000000835800000044000022003030200a8000000008040800044210c2208a0200200000000808110400008101544000022110141000000002000402086100000002088a0000000890000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct445Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask445 i j k =
        if 81*i.val+9*j.val+k.val = 445 then 1 else 0 := by
  decide +kernel

def mask446 : ℕ := 0x200000031000c0000000085222000009003000108000000001040a0091070080820242c3000200000011d10c00008140d60000000100141008000042000400086010000002888a000e6208b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct446Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask446 i j k =
        if 81*i.val+9*j.val+k.val = 446 then 1 else 0 := by
  decide +kernel

def mask447 : ℕ := 0x200000031000c0000280185222120009011800108000000001002000d1020080820242c3000208000011d10c00008040d60001200100418008000082003400086030040a00888a000e620830042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct447Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask447 i j k =
        if 81*i.val+9*j.val+k.val = 447 then 1 else 0 := by
  decide +kernel

def mask448 : ℕ := 0x4050000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct448Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask448 i j k =
        if 81*i.val+9*j.val+k.val = 448 then 1 else 0 := by
  decide +kernel

def mask449 : ℕ := 0x4010000000000000000000000000100000000000000000000000000000000000000000000000001000000000000400000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct449Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask449 i j k =
        if 81*i.val+9*j.val+k.val = 449 then 1 else 0 := by
  decide +kernel

def mask450 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8099064084820000d1200200000015510484801142160000000100000000000002000000002001000802c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct450Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask450 i j k =
        if 81*i.val+9*j.val+k.val = 450 then 1 else 0 := by
  decide +kernel

def mask451 : ℕ := 0x1140000310004348000041340000000d3030001a0040000009000a009105104a828800d120000000481d40040000004340c00002201000000000000000000240000100000080108004100020042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct451Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask451 i j k =
        if 81*i.val+9*j.val+k.val = 451 then 1 else 0 := by
  decide +kernel

def mask452 : ℕ := 0x8070d041480001c84815d1d42b4109123034020a84010a25e24529d84b851111430a4341a828c309460cca0a8f80d2892473c32070b62c49c625d042842c3648701bbab6420818868943269b1e1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct452Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask452 i j k =
        if 81*i.val+9*j.val+k.val = 452 then 1 else 0 := by
  decide +kernel

def mask453 : ℕ := 0x310000000000000240000000008000000000000000100000080000040008000f020000000000d00040000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct453Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask453 i j k =
        if 81*i.val+9*j.val+k.val = 453 then 1 else 0 := by
  decide +kernel

def mask454 : ℕ := 0x310000000000000240000000000000000000000000100000080000040000000f020000000000d00040000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct454Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask454 i j k =
        if 81*i.val+9*j.val+k.val = 454 then 1 else 0 := by
  decide +kernel

def mask455 : ℕ := 0x1602a6c0000021a1c80400c21023231818c00100470000000500340080108758c6420810210062a10c0800511815000027265a0a0274154c019e5001000000824029401382024e26c044d30838980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct455Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask455 i j k =
        if 81*i.val+9*j.val+k.val = 455 then 1 else 0 := by
  decide +kernel

def mask456 : ℕ := 0x403100001f2488000240068a60005342000000000000104088085035040008800d020400000000d0014000001000000026926000101000000000000000048000000025a800800000c00042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct456Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask456 i j k =
        if 81*i.val+9*j.val+k.val = 456 then 1 else 0 := by
  decide +kernel

def mask457 : ℕ := 0x310000000000000240000000000000000000000000100000080000040008000f020000000000d00040000000000000000000000000000000000000000000000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct457Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask457 i j k =
        if 81*i.val+9*j.val+k.val = 457 then 1 else 0 := by
  decide +kernel

def mask458 : ℕ := 0x8000031000c000000400700000000d303400108400000001140a8099064480820000d1200200000015510480801142160000000100000000000002000000002001000802c8880007a00030042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct458Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask458 i j k =
        if 81*i.val+9*j.val+k.val = 458 then 1 else 0 := by
  decide +kernel

def mask459 : ℕ := 0x126e00000002800044000044000000043011005f80400000081000800b8308860042022000000000480811000000902154480a00051810100000010200048202a1408000000e084000000080000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct459Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask459 i j k =
        if 81*i.val+9*j.val+k.val = 459 then 1 else 0 := by
  decide +kernel

def mask460 : ℕ := 0x86c000000101c84404460023231c00b035005d0400000008200a000b821844400a022000600009000000408f00906460080a02240044000c0001100016804878411788008e20c003430010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct460Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask460 i j k =
        if 81*i.val+9*j.val+k.val = 460 then 1 else 0 := by
  decide +kernel

def mask461 : ℕ := 0x2a000031000c000000000600000000a0000000a80000000010000008000008000000090200000000005110400000281544000000110000000000000000002000100000000000000000000020c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct461Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask461 i j k =
        if 81*i.val+9*j.val+k.val = 461 then 1 else 0 := by
  decide +kernel

def mask462 : ℕ := 0x4200400000000000008000080000240000002020000000000000000000000900000000000000041400000000200040008600000000048980000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct462Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask462 i j k =
        if 81*i.val+9*j.val+k.val = 462 then 1 else 0 := by
  decide +kernel

def mask463 : ℕ := 0x2a000031000c00000000060000000000000000a8000000001000000800000800000009020000000000511040000000154400000011000000000000000000200010000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct463Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask463 i j k =
        if 81*i.val+9*j.val+k.val = 463 then 1 else 0 := by
  decide +kernel

def mask464 : ℕ := 0x86c000000101c84404460023231c11b035005d0400000008200a000b821844400a022000600009000000408f00906464080a02240044000c0001100016804878411788008e20c003430010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct464Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask464 i j k =
        if 81*i.val+9*j.val+k.val = 464 then 1 else 0 := by
  decide +kernel

def mask465 : ℕ := 0x422a004031000617240802c14227ab6097500201a000000050900020094061142828850c3004212006819c01c00001141824007282615490108000000000002004930000a808a80080e6204289c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct465Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask465 i j k =
        if 81*i.val+9*j.val+k.val = 465 then 1 else 0 := by
  decide +kernel

def mask466 : ℕ := 0x4300400000000000008000080000240000002020000000000000000000000900000000000000041400000000200040008600000000048980000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct466Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask466 i j k =
        if 81*i.val+9*j.val+k.val = 466 then 1 else 0 := by
  decide +kernel

def mask467 : ℕ := 0x402c0d4044c20e03a82805e0001792a917534200800408000402200800d00010080005101206014184014910005000846a420075206000259147600104112084049309e86009a00a40a810c80000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct467Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask467 i j k =
        if 81*i.val+9*j.val+k.val = 467 then 1 else 0 := by
  decide +kernel

def mask468 : ℕ := 0x4000400000000000008000280000240000002020000000000000000000000900000000000000041400000000200040008600000000048900000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct468Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask468 i j k =
        if 81*i.val+9*j.val+k.val = 468 then 1 else 0 := by
  decide +kernel

def mask469 : ℕ := 0x86c000000101c84404460023231c00b03500450400000008000a000b821844400a022000600009000000408f00906460080a02240044000c0001100016804878411788008e20c003430010000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct469Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask469 i j k =
        if 81*i.val+9*j.val+k.val = 469 then 1 else 0 := by
  decide +kernel

def mask470 : ℕ := 0x280f0d0425800c1c8485103d72b62000a3004021202010a25e3738368d0821191c10a0382a84a9700465d12461580d2c29673c62071b4281856254000003e3e48400aa622400086868ed28c2b1a3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct470Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask470 i j k =
        if 81*i.val+9*j.val+k.val = 470 then 1 else 0 := by
  decide +kernel

def mask471 : ℕ := 0x4200400000000000008000280000240000002020000000000000000000000900000000000000041400000000200040008600000000048980000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct471Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask471 i j k =
        if 81*i.val+9*j.val+k.val = 471 then 1 else 0 := by
  decide +kernel

def mask472 : ℕ := 0x1d206ce0ed58d505b0014ac0415886283e02d42458662032d6c4b6a10183118f7530ecaaea312d80262374ac0a1104ba907841102a3050db1ccbadcc12c5c0c8d21611501c084a483c300163ad05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct472Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask472 i j k =
        if 81*i.val+9*j.val+k.val = 472 then 1 else 0 := by
  decide +kernel

def mask473 : ℕ := 0x16124600031022e0000404c54600000440f021004d850000050924082091800884804252e200028610401991549a00802e029a0a0054060c0192500150001680087951840a021ea44042100a389c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct473Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask473 i j k =
        if 81*i.val+9*j.val+k.val = 473 then 1 else 0 := by
  decide +kernel

def mask474 : ℕ := 0x4200006031000e13bc0802c50227af40d75002010800000050d04000090040180820252c3004212006011d11c00009040d600072a0705084108000002000400082830000a82820a080e620cb89c2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct474Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask474 i j k =
        if 81*i.val+9*j.val+k.val = 474 then 1 else 0 := by
  decide +kernel

def mask475 : ℕ := 0x4000400000000000008000280000240000002020000000000000000000000900000000000000041400000000200040008600000000048980000000090000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct475Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask475 i j k =
        if 81*i.val+9*j.val+k.val = 475 then 1 else 0 := by
  decide +kernel

def mask476 : ℕ := 0x210e0c003100043480004e1252300040900340002870000000932009083061442828a02d120005400481d40049580910080c00542201113050c00001084040a48400182188080868006c20880042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct476Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask476 i j k =
        if 81*i.val+9*j.val+k.val = 476 then 1 else 0 := by
  decide +kernel

def mask477 : ℕ := 0x4e000b1001c5c84404007000000009002100458500000001000a80988618c4c20a02f120020000009551048480906216081a0225081010000001020004808ce2418008008e0cc0063000a0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct477Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask477 i j k =
        if 81*i.val+9*j.val+k.val = 477 then 1 else 0 := by
  decide +kernel

def mask478 : ℕ := 0x2ae00008000083480000004400000000302800288000400008002a00400610c2008a02000000000048081100000080015440000221104080080000160036028c61000400001888801b088810000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct478Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask478 i j k =
        if 81*i.val+9*j.val+k.val = 478 then 1 else 0 := by
  decide +kernel

def mask479 : ℕ := 0x400c0cecbd004f0714ca5c14c290072821504441884208f084c715d2091e05d21712a9b74a02a1a132c66904abb9053848218913030a03038ae4ea9c1fc04808d50518811460082c107200aa186c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct479Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask479 i j k =
        if 81*i.val+9*j.val+k.val = 479 then 1 else 0 := by
  decide +kernel

def mask480 : ℕ := 0x20000000000000000004000000000000000500000000000000000000100000000000000000000000010000000000000548000000000000000000000000000000000000000008980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct480Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask480 i j k =
        if 81*i.val+9*j.val+k.val = 480 then 1 else 0 := by
  decide +kernel

def mask481 : ℕ := 0x2a000031000800000000060000000000000000a800000000100000080000080000001d020000000000511040000000154400000011000000000000000000200010000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct481Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask481 i j k =
        if 81*i.val+9*j.val+k.val = 481 then 1 else 0 := by
  decide +kernel

def mask482 : ℕ := 0x2a000031000800000000060000000000000000a800000000100000080000080000001d020000000000501040000000154400000011000000000000000000200010000000000000000000000042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct482Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask482 i j k =
        if 81*i.val+9*j.val+k.val = 482 then 1 else 0 := by
  decide +kernel

def mask483 : ℕ := 0x422a0040310004172c0802c14227ab6090504201a000000000100028094045142828a42c3004212006819c01c00008041824007282610404108000002000402082930000a80c218080e6204b0042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct483Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask483 i j k =
        if 81*i.val+9*j.val+k.val = 483 then 1 else 0 := by
  decide +kernel

def mask484 : ℕ := 0x20000000000000000004400000000000000500000000000000000000100000000000000000000000010000000000000548000000000000000000000000000000000000000008980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct484Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask484 i j k =
        if 81*i.val+9*j.val+k.val = 484 then 1 else 0 := by
  decide +kernel

def mask485 : ℕ := 0x280a6d04b100260004414e1252b0004098105025787000c4501282b10ca860c06824212f1200854004c1d4006bb80912080dc92600416287d24000101c0248acc78413318008e30410cc21098986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem direct485Z :
    ∀ i : Fin 7, ∀ j k : Fin 9,
      actionZ mask485 i j k =
        if 81*i.val+9*j.val+k.val = 485 then 1 else 0 := by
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
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H1_R1.H3 := by
  classical
  change ∀ row : Fin 567, (324 ≤ row.val ∧ row.val < 486) →
    ∃ v : Fin 625 → ℤ,
      (OMA.SevenNineBoolBridge.packedA.map
        (Int.castRingHom (ZMod 2))).mulVec
        (fun c => (v c : ZMod 2)) =
      fun r => if r = row then 1 else 0
  intro row hr
  have cases : row.val = 324 ∨
      row.val = 325 ∨
      row.val = 326 ∨
      row.val = 327 ∨
      row.val = 328 ∨
      row.val = 329 ∨
      row.val = 330 ∨
      row.val = 331 ∨
      row.val = 332 ∨
      row.val = 333 ∨
      row.val = 334 ∨
      row.val = 335 ∨
      row.val = 336 ∨
      row.val = 337 ∨
      row.val = 338 ∨
      row.val = 339 ∨
      row.val = 340 ∨
      row.val = 341 ∨
      row.val = 342 ∨
      row.val = 343 ∨
      row.val = 344 ∨
      row.val = 345 ∨
      row.val = 346 ∨
      row.val = 347 ∨
      row.val = 348 ∨
      row.val = 349 ∨
      row.val = 350 ∨
      row.val = 351 ∨
      row.val = 352 ∨
      row.val = 353 ∨
      row.val = 354 ∨
      row.val = 355 ∨
      row.val = 356 ∨
      row.val = 357 ∨
      row.val = 358 ∨
      row.val = 359 ∨
      row.val = 360 ∨
      row.val = 361 ∨
      row.val = 362 ∨
      row.val = 363 ∨
      row.val = 364 ∨
      row.val = 365 ∨
      row.val = 366 ∨
      row.val = 367 ∨
      row.val = 368 ∨
      row.val = 369 ∨
      row.val = 370 ∨
      row.val = 371 ∨
      row.val = 372 ∨
      row.val = 373 ∨
      row.val = 374 ∨
      row.val = 375 ∨
      row.val = 376 ∨
      row.val = 377 ∨
      row.val = 378 ∨
      row.val = 379 ∨
      row.val = 380 ∨
      row.val = 381 ∨
      row.val = 382 ∨
      row.val = 383 ∨
      row.val = 384 ∨
      row.val = 385 ∨
      row.val = 386 ∨
      row.val = 387 ∨
      row.val = 388 ∨
      row.val = 389 ∨
      row.val = 390 ∨
      row.val = 391 ∨
      row.val = 392 ∨
      row.val = 393 ∨
      row.val = 394 ∨
      row.val = 395 ∨
      row.val = 396 ∨
      row.val = 397 ∨
      row.val = 398 ∨
      row.val = 399 ∨
      row.val = 400 ∨
      row.val = 401 ∨
      row.val = 402 ∨
      row.val = 403 ∨
      row.val = 404 ∨
      row.val = 405 ∨
      row.val = 406 ∨
      row.val = 407 ∨
      row.val = 408 ∨
      row.val = 409 ∨
      row.val = 410 ∨
      row.val = 411 ∨
      row.val = 412 ∨
      row.val = 413 ∨
      row.val = 414 ∨
      row.val = 415 ∨
      row.val = 416 ∨
      row.val = 417 ∨
      row.val = 418 ∨
      row.val = 419 ∨
      row.val = 420 ∨
      row.val = 421 ∨
      row.val = 422 ∨
      row.val = 423 ∨
      row.val = 424 ∨
      row.val = 425 ∨
      row.val = 426 ∨
      row.val = 427 ∨
      row.val = 428 ∨
      row.val = 429 ∨
      row.val = 430 ∨
      row.val = 431 ∨
      row.val = 432 ∨
      row.val = 433 ∨
      row.val = 434 ∨
      row.val = 435 ∨
      row.val = 436 ∨
      row.val = 437 ∨
      row.val = 438 ∨
      row.val = 439 ∨
      row.val = 440 ∨
      row.val = 441 ∨
      row.val = 442 ∨
      row.val = 443 ∨
      row.val = 444 ∨
      row.val = 445 ∨
      row.val = 446 ∨
      row.val = 447 ∨
      row.val = 448 ∨
      row.val = 449 ∨
      row.val = 450 ∨
      row.val = 451 ∨
      row.val = 452 ∨
      row.val = 453 ∨
      row.val = 454 ∨
      row.val = 455 ∨
      row.val = 456 ∨
      row.val = 457 ∨
      row.val = 458 ∨
      row.val = 459 ∨
      row.val = 460 ∨
      row.val = 461 ∨
      row.val = 462 ∨
      row.val = 463 ∨
      row.val = 464 ∨
      row.val = 465 ∨
      row.val = 466 ∨
      row.val = 467 ∨
      row.val = 468 ∨
      row.val = 469 ∨
      row.val = 470 ∨
      row.val = 471 ∨
      row.val = 472 ∨
      row.val = 473 ∨
      row.val = 474 ∨
      row.val = 475 ∨
      row.val = 476 ∨
      row.val = 477 ∨
      row.val = 478 ∨
      row.val = 479 ∨
      row.val = 480 ∨
      row.val = 481 ∨
      row.val = 482 ∨
      row.val = 483 ∨
      row.val = 484 ∨
      row.val = 485 := by
    have hlt := row.isLt
    omega
  rcases cases with h324 | h325 | h326 | h327 | h328 | h329 | h330 | h331 | h332 | h333 | h334 | h335 | h336 | h337 | h338 | h339 | h340 | h341 | h342 | h343 | h344 | h345 | h346 | h347 | h348 | h349 | h350 | h351 | h352 | h353 | h354 | h355 | h356 | h357 | h358 | h359 | h360 | h361 | h362 | h363 | h364 | h365 | h366 | h367 | h368 | h369 | h370 | h371 | h372 | h373 | h374 | h375 | h376 | h377 | h378 | h379 | h380 | h381 | h382 | h383 | h384 | h385 | h386 | h387 | h388 | h389 | h390 | h391 | h392 | h393 | h394 | h395 | h396 | h397 | h398 | h399 | h400 | h401 | h402 | h403 | h404 | h405 | h406 | h407 | h408 | h409 | h410 | h411 | h412 | h413 | h414 | h415 | h416 | h417 | h418 | h419 | h420 | h421 | h422 | h423 | h424 | h425 | h426 | h427 | h428 | h429 | h430 | h431 | h432 | h433 | h434 | h435 | h436 | h437 | h438 | h439 | h440 | h441 | h442 | h443 | h444 | h445 | h446 | h447 | h448 | h449 | h450 | h451 | h452 | h453 | h454 | h455 | h456 | h457 | h458 | h459 | h460 | h461 | h462 | h463 | h464 | h465 | h466 | h467 | h468 | h469 | h470 | h471 | h472 | h473 | h474 | h475 | h476 | h477 | h478 | h479 | h480 | h481 | h482 | h483 | h484 | h485
  · have heq : row = (324 : Fin 567) := Fin.ext h324
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask324 324
      OMA.SevenNineBoolBridge.direct324Z
  · have heq : row = (325 : Fin 567) := Fin.ext h325
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask325 325
      OMA.SevenNineBoolBridge.direct325Z
  · have heq : row = (326 : Fin 567) := Fin.ext h326
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask326 326
      OMA.SevenNineBoolBridge.direct326Z
  · have heq : row = (327 : Fin 567) := Fin.ext h327
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask327 327
      OMA.SevenNineBoolBridge.direct327Z
  · have heq : row = (328 : Fin 567) := Fin.ext h328
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask328 328
      OMA.SevenNineBoolBridge.direct328Z
  · have heq : row = (329 : Fin 567) := Fin.ext h329
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask329 329
      OMA.SevenNineBoolBridge.direct329Z
  · have heq : row = (330 : Fin 567) := Fin.ext h330
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask330 330
      OMA.SevenNineBoolBridge.direct330Z
  · have heq : row = (331 : Fin 567) := Fin.ext h331
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask331 331
      OMA.SevenNineBoolBridge.direct331Z
  · have heq : row = (332 : Fin 567) := Fin.ext h332
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask332 332
      OMA.SevenNineBoolBridge.direct332Z
  · have heq : row = (333 : Fin 567) := Fin.ext h333
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask333 333
      OMA.SevenNineBoolBridge.direct333Z
  · have heq : row = (334 : Fin 567) := Fin.ext h334
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask334 334
      OMA.SevenNineBoolBridge.direct334Z
  · have heq : row = (335 : Fin 567) := Fin.ext h335
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask335 335
      OMA.SevenNineBoolBridge.direct335Z
  · have heq : row = (336 : Fin 567) := Fin.ext h336
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask336 336
      OMA.SevenNineBoolBridge.direct336Z
  · have heq : row = (337 : Fin 567) := Fin.ext h337
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask337 337
      OMA.SevenNineBoolBridge.direct337Z
  · have heq : row = (338 : Fin 567) := Fin.ext h338
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask338 338
      OMA.SevenNineBoolBridge.direct338Z
  · have heq : row = (339 : Fin 567) := Fin.ext h339
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask339 339
      OMA.SevenNineBoolBridge.direct339Z
  · have heq : row = (340 : Fin 567) := Fin.ext h340
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask340 340
      OMA.SevenNineBoolBridge.direct340Z
  · have heq : row = (341 : Fin 567) := Fin.ext h341
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask341 341
      OMA.SevenNineBoolBridge.direct341Z
  · have heq : row = (342 : Fin 567) := Fin.ext h342
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask342 342
      OMA.SevenNineBoolBridge.direct342Z
  · have heq : row = (343 : Fin 567) := Fin.ext h343
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask343 343
      OMA.SevenNineBoolBridge.direct343Z
  · have heq : row = (344 : Fin 567) := Fin.ext h344
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask344 344
      OMA.SevenNineBoolBridge.direct344Z
  · have heq : row = (345 : Fin 567) := Fin.ext h345
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask345 345
      OMA.SevenNineBoolBridge.direct345Z
  · have heq : row = (346 : Fin 567) := Fin.ext h346
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask346 346
      OMA.SevenNineBoolBridge.direct346Z
  · have heq : row = (347 : Fin 567) := Fin.ext h347
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask347 347
      OMA.SevenNineBoolBridge.direct347Z
  · have heq : row = (348 : Fin 567) := Fin.ext h348
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask348 348
      OMA.SevenNineBoolBridge.direct348Z
  · have heq : row = (349 : Fin 567) := Fin.ext h349
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask349 349
      OMA.SevenNineBoolBridge.direct349Z
  · have heq : row = (350 : Fin 567) := Fin.ext h350
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask350 350
      OMA.SevenNineBoolBridge.direct350Z
  · have heq : row = (351 : Fin 567) := Fin.ext h351
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask351 351
      OMA.SevenNineBoolBridge.direct351Z
  · have heq : row = (352 : Fin 567) := Fin.ext h352
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask352 352
      OMA.SevenNineBoolBridge.direct352Z
  · have heq : row = (353 : Fin 567) := Fin.ext h353
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask353 353
      OMA.SevenNineBoolBridge.direct353Z
  · have heq : row = (354 : Fin 567) := Fin.ext h354
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask354 354
      OMA.SevenNineBoolBridge.direct354Z
  · have heq : row = (355 : Fin 567) := Fin.ext h355
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask355 355
      OMA.SevenNineBoolBridge.direct355Z
  · have heq : row = (356 : Fin 567) := Fin.ext h356
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask356 356
      OMA.SevenNineBoolBridge.direct356Z
  · have heq : row = (357 : Fin 567) := Fin.ext h357
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask357 357
      OMA.SevenNineBoolBridge.direct357Z
  · have heq : row = (358 : Fin 567) := Fin.ext h358
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask358 358
      OMA.SevenNineBoolBridge.direct358Z
  · have heq : row = (359 : Fin 567) := Fin.ext h359
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask359 359
      OMA.SevenNineBoolBridge.direct359Z
  · have heq : row = (360 : Fin 567) := Fin.ext h360
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask360 360
      OMA.SevenNineBoolBridge.direct360Z
  · have heq : row = (361 : Fin 567) := Fin.ext h361
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask361 361
      OMA.SevenNineBoolBridge.direct361Z
  · have heq : row = (362 : Fin 567) := Fin.ext h362
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask362 362
      OMA.SevenNineBoolBridge.direct362Z
  · have heq : row = (363 : Fin 567) := Fin.ext h363
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask363 363
      OMA.SevenNineBoolBridge.direct363Z
  · have heq : row = (364 : Fin 567) := Fin.ext h364
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask364 364
      OMA.SevenNineBoolBridge.direct364Z
  · have heq : row = (365 : Fin 567) := Fin.ext h365
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask365 365
      OMA.SevenNineBoolBridge.direct365Z
  · have heq : row = (366 : Fin 567) := Fin.ext h366
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask366 366
      OMA.SevenNineBoolBridge.direct366Z
  · have heq : row = (367 : Fin 567) := Fin.ext h367
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask367 367
      OMA.SevenNineBoolBridge.direct367Z
  · have heq : row = (368 : Fin 567) := Fin.ext h368
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask368 368
      OMA.SevenNineBoolBridge.direct368Z
  · have heq : row = (369 : Fin 567) := Fin.ext h369
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask369 369
      OMA.SevenNineBoolBridge.direct369Z
  · have heq : row = (370 : Fin 567) := Fin.ext h370
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask370 370
      OMA.SevenNineBoolBridge.direct370Z
  · have heq : row = (371 : Fin 567) := Fin.ext h371
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask371 371
      OMA.SevenNineBoolBridge.direct371Z
  · have heq : row = (372 : Fin 567) := Fin.ext h372
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask372 372
      OMA.SevenNineBoolBridge.direct372Z
  · have heq : row = (373 : Fin 567) := Fin.ext h373
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask373 373
      OMA.SevenNineBoolBridge.direct373Z
  · have heq : row = (374 : Fin 567) := Fin.ext h374
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask374 374
      OMA.SevenNineBoolBridge.direct374Z
  · have heq : row = (375 : Fin 567) := Fin.ext h375
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask375 375
      OMA.SevenNineBoolBridge.direct375Z
  · have heq : row = (376 : Fin 567) := Fin.ext h376
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask376 376
      OMA.SevenNineBoolBridge.direct376Z
  · have heq : row = (377 : Fin 567) := Fin.ext h377
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask377 377
      OMA.SevenNineBoolBridge.direct377Z
  · have heq : row = (378 : Fin 567) := Fin.ext h378
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask378 378
      OMA.SevenNineBoolBridge.direct378Z
  · have heq : row = (379 : Fin 567) := Fin.ext h379
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask379 379
      OMA.SevenNineBoolBridge.direct379Z
  · have heq : row = (380 : Fin 567) := Fin.ext h380
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask380 380
      OMA.SevenNineBoolBridge.direct380Z
  · have heq : row = (381 : Fin 567) := Fin.ext h381
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask381 381
      OMA.SevenNineBoolBridge.direct381Z
  · have heq : row = (382 : Fin 567) := Fin.ext h382
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask382 382
      OMA.SevenNineBoolBridge.direct382Z
  · have heq : row = (383 : Fin 567) := Fin.ext h383
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask383 383
      OMA.SevenNineBoolBridge.direct383Z
  · have heq : row = (384 : Fin 567) := Fin.ext h384
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask384 384
      OMA.SevenNineBoolBridge.direct384Z
  · have heq : row = (385 : Fin 567) := Fin.ext h385
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask385 385
      OMA.SevenNineBoolBridge.direct385Z
  · have heq : row = (386 : Fin 567) := Fin.ext h386
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask386 386
      OMA.SevenNineBoolBridge.direct386Z
  · have heq : row = (387 : Fin 567) := Fin.ext h387
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask387 387
      OMA.SevenNineBoolBridge.direct387Z
  · have heq : row = (388 : Fin 567) := Fin.ext h388
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask388 388
      OMA.SevenNineBoolBridge.direct388Z
  · have heq : row = (389 : Fin 567) := Fin.ext h389
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask389 389
      OMA.SevenNineBoolBridge.direct389Z
  · have heq : row = (390 : Fin 567) := Fin.ext h390
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask390 390
      OMA.SevenNineBoolBridge.direct390Z
  · have heq : row = (391 : Fin 567) := Fin.ext h391
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask391 391
      OMA.SevenNineBoolBridge.direct391Z
  · have heq : row = (392 : Fin 567) := Fin.ext h392
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask392 392
      OMA.SevenNineBoolBridge.direct392Z
  · have heq : row = (393 : Fin 567) := Fin.ext h393
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask393 393
      OMA.SevenNineBoolBridge.direct393Z
  · have heq : row = (394 : Fin 567) := Fin.ext h394
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask394 394
      OMA.SevenNineBoolBridge.direct394Z
  · have heq : row = (395 : Fin 567) := Fin.ext h395
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask395 395
      OMA.SevenNineBoolBridge.direct395Z
  · have heq : row = (396 : Fin 567) := Fin.ext h396
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask396 396
      OMA.SevenNineBoolBridge.direct396Z
  · have heq : row = (397 : Fin 567) := Fin.ext h397
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask397 397
      OMA.SevenNineBoolBridge.direct397Z
  · have heq : row = (398 : Fin 567) := Fin.ext h398
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask398 398
      OMA.SevenNineBoolBridge.direct398Z
  · have heq : row = (399 : Fin 567) := Fin.ext h399
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask399 399
      OMA.SevenNineBoolBridge.direct399Z
  · have heq : row = (400 : Fin 567) := Fin.ext h400
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask400 400
      OMA.SevenNineBoolBridge.direct400Z
  · have heq : row = (401 : Fin 567) := Fin.ext h401
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask401 401
      OMA.SevenNineBoolBridge.direct401Z
  · have heq : row = (402 : Fin 567) := Fin.ext h402
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask402 402
      OMA.SevenNineBoolBridge.direct402Z
  · have heq : row = (403 : Fin 567) := Fin.ext h403
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask403 403
      OMA.SevenNineBoolBridge.direct403Z
  · have heq : row = (404 : Fin 567) := Fin.ext h404
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask404 404
      OMA.SevenNineBoolBridge.direct404Z
  · have heq : row = (405 : Fin 567) := Fin.ext h405
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask405 405
      OMA.SevenNineBoolBridge.direct405Z
  · have heq : row = (406 : Fin 567) := Fin.ext h406
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask406 406
      OMA.SevenNineBoolBridge.direct406Z
  · have heq : row = (407 : Fin 567) := Fin.ext h407
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask407 407
      OMA.SevenNineBoolBridge.direct407Z
  · have heq : row = (408 : Fin 567) := Fin.ext h408
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask408 408
      OMA.SevenNineBoolBridge.direct408Z
  · have heq : row = (409 : Fin 567) := Fin.ext h409
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask409 409
      OMA.SevenNineBoolBridge.direct409Z
  · have heq : row = (410 : Fin 567) := Fin.ext h410
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask410 410
      OMA.SevenNineBoolBridge.direct410Z
  · have heq : row = (411 : Fin 567) := Fin.ext h411
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask411 411
      OMA.SevenNineBoolBridge.direct411Z
  · have heq : row = (412 : Fin 567) := Fin.ext h412
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask412 412
      OMA.SevenNineBoolBridge.direct412Z
  · have heq : row = (413 : Fin 567) := Fin.ext h413
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask413 413
      OMA.SevenNineBoolBridge.direct413Z
  · have heq : row = (414 : Fin 567) := Fin.ext h414
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask414 414
      OMA.SevenNineBoolBridge.direct414Z
  · have heq : row = (415 : Fin 567) := Fin.ext h415
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask415 415
      OMA.SevenNineBoolBridge.direct415Z
  · have heq : row = (416 : Fin 567) := Fin.ext h416
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask416 416
      OMA.SevenNineBoolBridge.direct416Z
  · have heq : row = (417 : Fin 567) := Fin.ext h417
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask417 417
      OMA.SevenNineBoolBridge.direct417Z
  · have heq : row = (418 : Fin 567) := Fin.ext h418
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask418 418
      OMA.SevenNineBoolBridge.direct418Z
  · have heq : row = (419 : Fin 567) := Fin.ext h419
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask419 419
      OMA.SevenNineBoolBridge.direct419Z
  · have heq : row = (420 : Fin 567) := Fin.ext h420
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask420 420
      OMA.SevenNineBoolBridge.direct420Z
  · have heq : row = (421 : Fin 567) := Fin.ext h421
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask421 421
      OMA.SevenNineBoolBridge.direct421Z
  · have heq : row = (422 : Fin 567) := Fin.ext h422
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask422 422
      OMA.SevenNineBoolBridge.direct422Z
  · have heq : row = (423 : Fin 567) := Fin.ext h423
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask423 423
      OMA.SevenNineBoolBridge.direct423Z
  · have heq : row = (424 : Fin 567) := Fin.ext h424
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask424 424
      OMA.SevenNineBoolBridge.direct424Z
  · have heq : row = (425 : Fin 567) := Fin.ext h425
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask425 425
      OMA.SevenNineBoolBridge.direct425Z
  · have heq : row = (426 : Fin 567) := Fin.ext h426
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask426 426
      OMA.SevenNineBoolBridge.direct426Z
  · have heq : row = (427 : Fin 567) := Fin.ext h427
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask427 427
      OMA.SevenNineBoolBridge.direct427Z
  · have heq : row = (428 : Fin 567) := Fin.ext h428
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask428 428
      OMA.SevenNineBoolBridge.direct428Z
  · have heq : row = (429 : Fin 567) := Fin.ext h429
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask429 429
      OMA.SevenNineBoolBridge.direct429Z
  · have heq : row = (430 : Fin 567) := Fin.ext h430
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask430 430
      OMA.SevenNineBoolBridge.direct430Z
  · have heq : row = (431 : Fin 567) := Fin.ext h431
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask431 431
      OMA.SevenNineBoolBridge.direct431Z
  · have heq : row = (432 : Fin 567) := Fin.ext h432
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask432 432
      OMA.SevenNineBoolBridge.direct432Z
  · have heq : row = (433 : Fin 567) := Fin.ext h433
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask433 433
      OMA.SevenNineBoolBridge.direct433Z
  · have heq : row = (434 : Fin 567) := Fin.ext h434
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask434 434
      OMA.SevenNineBoolBridge.direct434Z
  · have heq : row = (435 : Fin 567) := Fin.ext h435
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask435 435
      OMA.SevenNineBoolBridge.direct435Z
  · have heq : row = (436 : Fin 567) := Fin.ext h436
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask436 436
      OMA.SevenNineBoolBridge.direct436Z
  · have heq : row = (437 : Fin 567) := Fin.ext h437
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask437 437
      OMA.SevenNineBoolBridge.direct437Z
  · have heq : row = (438 : Fin 567) := Fin.ext h438
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask438 438
      OMA.SevenNineBoolBridge.direct438Z
  · have heq : row = (439 : Fin 567) := Fin.ext h439
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask439 439
      OMA.SevenNineBoolBridge.direct439Z
  · have heq : row = (440 : Fin 567) := Fin.ext h440
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask440 440
      OMA.SevenNineBoolBridge.direct440Z
  · have heq : row = (441 : Fin 567) := Fin.ext h441
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask441 441
      OMA.SevenNineBoolBridge.direct441Z
  · have heq : row = (442 : Fin 567) := Fin.ext h442
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask442 442
      OMA.SevenNineBoolBridge.direct442Z
  · have heq : row = (443 : Fin 567) := Fin.ext h443
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask443 443
      OMA.SevenNineBoolBridge.direct443Z
  · have heq : row = (444 : Fin 567) := Fin.ext h444
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask444 444
      OMA.SevenNineBoolBridge.direct444Z
  · have heq : row = (445 : Fin 567) := Fin.ext h445
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask445 445
      OMA.SevenNineBoolBridge.direct445Z
  · have heq : row = (446 : Fin 567) := Fin.ext h446
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask446 446
      OMA.SevenNineBoolBridge.direct446Z
  · have heq : row = (447 : Fin 567) := Fin.ext h447
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask447 447
      OMA.SevenNineBoolBridge.direct447Z
  · have heq : row = (448 : Fin 567) := Fin.ext h448
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask448 448
      OMA.SevenNineBoolBridge.direct448Z
  · have heq : row = (449 : Fin 567) := Fin.ext h449
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask449 449
      OMA.SevenNineBoolBridge.direct449Z
  · have heq : row = (450 : Fin 567) := Fin.ext h450
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask450 450
      OMA.SevenNineBoolBridge.direct450Z
  · have heq : row = (451 : Fin 567) := Fin.ext h451
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask451 451
      OMA.SevenNineBoolBridge.direct451Z
  · have heq : row = (452 : Fin 567) := Fin.ext h452
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask452 452
      OMA.SevenNineBoolBridge.direct452Z
  · have heq : row = (453 : Fin 567) := Fin.ext h453
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask453 453
      OMA.SevenNineBoolBridge.direct453Z
  · have heq : row = (454 : Fin 567) := Fin.ext h454
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask454 454
      OMA.SevenNineBoolBridge.direct454Z
  · have heq : row = (455 : Fin 567) := Fin.ext h455
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask455 455
      OMA.SevenNineBoolBridge.direct455Z
  · have heq : row = (456 : Fin 567) := Fin.ext h456
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask456 456
      OMA.SevenNineBoolBridge.direct456Z
  · have heq : row = (457 : Fin 567) := Fin.ext h457
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask457 457
      OMA.SevenNineBoolBridge.direct457Z
  · have heq : row = (458 : Fin 567) := Fin.ext h458
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask458 458
      OMA.SevenNineBoolBridge.direct458Z
  · have heq : row = (459 : Fin 567) := Fin.ext h459
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask459 459
      OMA.SevenNineBoolBridge.direct459Z
  · have heq : row = (460 : Fin 567) := Fin.ext h460
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask460 460
      OMA.SevenNineBoolBridge.direct460Z
  · have heq : row = (461 : Fin 567) := Fin.ext h461
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask461 461
      OMA.SevenNineBoolBridge.direct461Z
  · have heq : row = (462 : Fin 567) := Fin.ext h462
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask462 462
      OMA.SevenNineBoolBridge.direct462Z
  · have heq : row = (463 : Fin 567) := Fin.ext h463
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask463 463
      OMA.SevenNineBoolBridge.direct463Z
  · have heq : row = (464 : Fin 567) := Fin.ext h464
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask464 464
      OMA.SevenNineBoolBridge.direct464Z
  · have heq : row = (465 : Fin 567) := Fin.ext h465
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask465 465
      OMA.SevenNineBoolBridge.direct465Z
  · have heq : row = (466 : Fin 567) := Fin.ext h466
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask466 466
      OMA.SevenNineBoolBridge.direct466Z
  · have heq : row = (467 : Fin 567) := Fin.ext h467
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask467 467
      OMA.SevenNineBoolBridge.direct467Z
  · have heq : row = (468 : Fin 567) := Fin.ext h468
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask468 468
      OMA.SevenNineBoolBridge.direct468Z
  · have heq : row = (469 : Fin 567) := Fin.ext h469
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask469 469
      OMA.SevenNineBoolBridge.direct469Z
  · have heq : row = (470 : Fin 567) := Fin.ext h470
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask470 470
      OMA.SevenNineBoolBridge.direct470Z
  · have heq : row = (471 : Fin 567) := Fin.ext h471
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask471 471
      OMA.SevenNineBoolBridge.direct471Z
  · have heq : row = (472 : Fin 567) := Fin.ext h472
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask472 472
      OMA.SevenNineBoolBridge.direct472Z
  · have heq : row = (473 : Fin 567) := Fin.ext h473
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask473 473
      OMA.SevenNineBoolBridge.direct473Z
  · have heq : row = (474 : Fin 567) := Fin.ext h474
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask474 474
      OMA.SevenNineBoolBridge.direct474Z
  · have heq : row = (475 : Fin 567) := Fin.ext h475
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask475 475
      OMA.SevenNineBoolBridge.direct475Z
  · have heq : row = (476 : Fin 567) := Fin.ext h476
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask476 476
      OMA.SevenNineBoolBridge.direct476Z
  · have heq : row = (477 : Fin 567) := Fin.ext h477
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask477 477
      OMA.SevenNineBoolBridge.direct477Z
  · have heq : row = (478 : Fin 567) := Fin.ext h478
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask478 478
      OMA.SevenNineBoolBridge.direct478Z
  · have heq : row = (479 : Fin 567) := Fin.ext h479
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask479 479
      OMA.SevenNineBoolBridge.direct479Z
  · have heq : row = (480 : Fin 567) := Fin.ext h480
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask480 480
      OMA.SevenNineBoolBridge.direct480Z
  · have heq : row = (481 : Fin 567) := Fin.ext h481
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask481 481
      OMA.SevenNineBoolBridge.direct481Z
  · have heq : row = (482 : Fin 567) := Fin.ext h482
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask482 482
      OMA.SevenNineBoolBridge.direct482Z
  · have heq : row = (483 : Fin 567) := Fin.ext h483
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask483 483
      OMA.SevenNineBoolBridge.direct483Z
  · have heq : row = (484 : Fin 567) := Fin.ext h484
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask484 484
      OMA.SevenNineBoolBridge.direct484Z
  · have heq : row = (485 : Fin 567) := Fin.ext h485
    subst row
    exact OMA.SevenNineBoolBridge.basis_of_action
      OMA.SevenNineBoolBridge.mask485 485
      OMA.SevenNineBoolBridge.direct485Z
