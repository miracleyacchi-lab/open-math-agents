import Mathlib

/-! Coordinate equivalences and the exact grouped linear system for the
7 x 85 -> 7 x 87 boundary. No numerical rank assumptions are made here. -/
namespace OMA.Border85Grouped

abbrev F := ZMod 11
abbrev Group := Fin 34
abbrev LocalRow := Fin 35
abbrev LocalOld := Fin 34
abbrev New := Fin 77
abbrev Center := Fin 28
abbrev Axis := Fin 2 ⊕ Fin 85
abbrev OriginalRows := Fin 7 × ((Fin 2 × Axis) ⊕ (Fin 85 × Fin 2))
abbrev OriginalCols := (Fin 7 × (Fin 7 ⊕ (Axis ⊕ Axis))) ⊕ (Fin 289 × (Fin 2 ⊕ Fin 2))
abbrev Rows := (Group × LocalRow × Fin 2) ⊕ Center
abbrev Cols := (Group × LocalOld) ⊕ (New ⊕ (Group × LocalRow))

def encodeRow : OriginalRows → Rows
  | (i,.inl (j,.inl k)) => .inr ⟨4*i.val+2*j.val+k.val,by omega⟩
  | (i,.inl (j,.inr k)) =>
      .inl (⟨k.val/5,by omega⟩,⟨5*i.val+k.val%5,by omega⟩,j)
  | (i,.inr (j,k)) =>
      .inl (⟨17+j.val/5,by omega⟩,⟨5*i.val+j.val%5,by omega⟩,k)

def decodeRow : Rows → OriginalRows
  | .inr r => (⟨r.val/4,by omega⟩,.inl (⟨(r.val/2)%2,by omega⟩,.inl ⟨r.val%2,by omega⟩))
  | .inl (g,r,s) =>
      if h : g.val<17 then
        (⟨r.val/5,by omega⟩,.inl (s,.inr ⟨5*g.val+r.val%5,by omega⟩))
      else
        (⟨r.val/5,by omega⟩,.inr (⟨5*(g.val-17)+r.val%5,by omega⟩,s))

def encodeCol : OriginalCols → Cols
  | .inr (t,.inl j) => .inl (⟨t.val%17,by omega⟩,⟨17*j.val+t.val/17,by omega⟩)
  | .inr (t,.inr k) => .inl (⟨17+t.val/17,by omega⟩,⟨17*k.val+t.val%17,by omega⟩)
  | .inl (t,.inl i) => .inr (.inl ⟨11*t.val+i.val,by omega⟩)
  | .inl (t,.inr (.inl (.inl j))) => .inr (.inl ⟨11*t.val+7+j.val,by omega⟩)
  | .inl (t,.inr (.inr (.inl k))) => .inr (.inl ⟨11*t.val+9+k.val,by omega⟩)
  | .inl (t,.inr (.inl (.inr j))) =>
      .inr (.inr (⟨17+j.val/5,by omega⟩,⟨5*t.val+j.val%5,by omega⟩))
  | .inl (t,.inr (.inr (.inr k))) =>
      .inr (.inr (⟨k.val/5,by omega⟩,⟨5*t.val+k.val%5,by omega⟩))

def decodeCol : Cols → OriginalCols
  | .inl (g,j) =>
      if h : g.val<17 then
        .inr (⟨17*(j.val%17)+g.val,by omega⟩,.inl ⟨j.val/17,by omega⟩)
      else
        .inr (⟨17*(g.val-17)+j.val%17,by omega⟩,.inr ⟨j.val/17,by omega⟩)
  | .inr (.inl j) =>
      let t : Fin 7 := ⟨j.val/11,by omega⟩
      let q := j.val%11
      if h : q<7 then .inl (t,.inl ⟨q,h⟩)
      else if h' : q<9 then .inl (t,.inr (.inl (.inl ⟨q-7,by omega⟩)))
      else .inl (t,.inr (.inr (.inl ⟨q-9,by omega⟩)))
  | .inr (.inr (g,r)) =>
      if h : g.val<17 then
        .inl (⟨r.val/5,by omega⟩,.inr (.inr (.inr ⟨5*g.val+r.val%5,by omega⟩)))
      else
        .inl (⟨r.val/5,by omega⟩,.inr (.inl (.inr ⟨5*(g.val-17)+r.val%5,by omega⟩)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_left : ∀ r, decodeRow (encodeRow r) = r := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_right : ∀ r, encodeRow (decodeRow r) = r := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem col_left : ∀ c, decodeCol (encodeCol c) = c := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem col_right : ∀ c, encodeCol (decodeCol c) = c := by decide +kernel

def rowEquiv : OriginalRows ≃ Rows := ⟨encodeRow,decodeRow,row_left,row_right⟩
def colEquiv : OriginalCols ≃ Cols := ⟨encodeCol,decodeCol,col_left,col_right⟩

abbrev OldCoeff := Group → LocalOld → LocalRow → F
abbrev NewCoeff := Group → New → LocalRow → F
abbrev Slope := Group → LocalRow → F

def groupedMatrix (P0 P1 : OldCoeff) (Q0 Q1 : NewCoeff) (s : Slope)
    (H : Matrix Center New F) : Matrix Rows Cols F
  | .inl (g,r,l),.inl (h,j) =>
      if h=g then (if l=0 then P0 g j r else P1 g j r) else 0
  | .inl (g,r,l),.inr (.inl j) => if l=0 then Q0 g j r else Q1 g j r
  | .inl (g,r,l),.inr (.inr (h,j)) =>
      if h=g ∧ j=r then (if l=0 then 1 else s g r) else 0
  | .inr _,.inl _ => 0
  | .inr i,.inr (.inl j) => H i j
  | .inr _,.inr (.inr _) => 0

def vars (u : Group → LocalOld → F) (z : New → F) (w : Group → LocalRow → F) : Cols → F
  | .inl (g,j) => u g j
  | .inr (.inl j) => z j
  | .inr (.inr (g,j)) => w g j

private theorem arm_eval (P0 P1 : OldCoeff) (Q0 Q1 : NewCoeff) (s : Slope)
    (H : Matrix Center New F) (u : Group → LocalOld → F) (z : New → F)
    (w : Group → LocalRow → F) (g : Group) (r : LocalRow) (l : Fin 2) :
    (groupedMatrix P0 P1 Q0 Q1 s H).mulVec (vars u z w) (.inl (g,r,l)) =
      (∑ j, (if l=0 then P0 g j r else P1 g j r)*u g j) +
      (∑ j, (if l=0 then Q0 g j r else Q1 g j r)*z j) +
      (if l=0 then 1 else s g r)*w g r := by
  classical
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    groupedMatrix,vars]
  have old : (∑ h : Group, ∑ j : LocalOld,
      (if h=g then (if l=0 then P0 g j r else P1 g j r) else 0)*u h j) =
      ∑ j : LocalOld, (if l=0 then P0 g j r else P1 g j r)*u g j := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hne
      simp [hne]
    · simp
  have long : (∑ h : Group, ∑ j : LocalRow,
      (if h=g ∧ j=r then (if l=0 then 1 else s g r) else 0)*w h j) =
      (if l=0 then 1 else s g r)*w g r := by
    rw [Finset.sum_eq_single g]
    · simp [ite_mul,Finset.sum_ite_eq']
    · intro h _ hne
      simp [hne]
    · simp
  rw [old,long]
  ring

private theorem center_eval (P0 P1 : OldCoeff) (Q0 Q1 : NewCoeff) (s : Slope)
    (H : Matrix Center New F) (u : Group → LocalOld → F) (z : New → F)
    (w : Group → LocalRow → F) (i : Center) :
    (groupedMatrix P0 P1 Q0 Q1 s H).mulVec (vars u z w) (.inr i) = H.mulVec z i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,groupedMatrix,vars]

theorem grouped_surjective (P0 P1 : OldCoeff) (Q0 Q1 : NewCoeff) (s : Slope)
    (H : Matrix Center New F)
    (h : ∀ b0 b1 : Group → LocalRow → F, ∀ c : Center → F,
      ∃ u : Group → LocalOld → F, ∃ z : New → F, ∃ w : Group → LocalRow → F,
        (∀ g r, (∑ j, P0 g j r * u g j) + (∑ j, Q0 g j r * z j) + w g r = b0 g r) ∧
        (∀ g r, (∑ j, P1 g j r * u g j) + (∑ j, Q1 g j r * z j) + s g r * w g r = b1 g r) ∧
        H.mulVec z = c) :
    Function.Surjective (groupedMatrix P0 P1 Q0 Q1 s H).mulVec := by
  intro T
  obtain ⟨u,z,w,h0,h1,hc⟩ := h (fun g r => T (.inl (g,r,0)))
    (fun g r => T (.inl (g,r,1))) (fun i => T (.inr i))
  refine ⟨vars u z w,?_⟩
  funext i
  rcases i with ⟨g,r,l⟩ | i
  · rw [arm_eval]
    fin_cases l
    · simpa using h0 g r
    · simpa using h1 g r
  · rw [center_eval,hc]

theorem original_surj_of_grouped (A : Matrix Rows Cols F)
    (h : Function.Surjective A.mulVec) :
    Function.Surjective (Matrix.mulVec (fun i j => A (rowEquiv i) (colEquiv j))) := by
  intro T
  obtain ⟨v,hv⟩ := h (fun i => T (rowEquiv.symm i))
  refine ⟨fun j => v (colEquiv j),?_⟩
  funext i
  change (∑ j : OriginalCols, A (rowEquiv i) (colEquiv j) * v (colEquiv j)) = T i
  calc
    _ = ∑ j : Cols, A (rowEquiv i) j * v j :=
      colEquiv.sum_comp (fun j : Cols => A (rowEquiv i) j * v j)
    _ = T i := by
      have e := congrFun hv (rowEquiv i)
      change (∑ j : Cols, A (rowEquiv i) j * v j) = T (rowEquiv.symm (rowEquiv i)) at e
      simpa only [Equiv.symm_apply_apply] using e

#print axioms rowEquiv
#print axioms colEquiv
#print axioms grouped_surjective
#print axioms original_surj_of_grouped
end OMA.Border85Grouped
