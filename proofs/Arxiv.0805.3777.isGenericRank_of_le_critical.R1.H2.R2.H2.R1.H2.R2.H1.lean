import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2
import Mathlib

section
namespace ResearchVerification.Friedland.BoundedGrid.Grid
open MvPolynomial
lemma nonvanishing {V:Type*} (P:MvPolynomial V ℂ) (D:ℕ)
    (hP:P ≠ 0) (hd:P.totalDegree ≤ D) :
    ∃ v:V→Fin (D+1), eval (fun i => ((v i).val:ℂ)) P ≠ 0:= by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩:= exists_fin_rename P
  apply hP
  suffices hQ:Q=0 by rw [hQ,map_zero]
  let castGrid:Fin (D+1) ↪ ℂ:= ⟨fun j => (j.val:ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S:Finset ℂ:= Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq:= (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i:Fin n):∃ j:Fin (D+1), castGrid j=x i:= by
      obtain ⟨j,_,hj⟩:= Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v:= Function.extend f u (fun _ => (0:Fin (D+1)))
    have he:(fun i => ((v i).val:ℂ)) ∘ f=x:= by
      funext i
      change ((Function.extend f u (fun _ => (0:Fin (D+1))) (f i)).val:ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v
lemma degree_det {I V:Type*} [Fintype I] [DecidableEq I] (M:Matrix I I (MvPolynomial V ℂ))
    (d:ℕ) (hd:∀ i j, (M i j).totalDegree ≤ d):M.det.totalDegree ≤ d*Fintype.card I:= by
  classical
  have ci (z:ℤ):((z:MvPolynomial V ℂ)).totalDegree=0:= by
    rw [← map_intCast (C:ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])
lemma quadratic_matrix {I J V:Type*} [Fintype I] [Fintype J]
    (M:Matrix I J (MvPolynomial V ℂ)) (hm:∀ i j, (M i j).totalDegree ≤ 2)
    (x₀:V→ℂ) (h₀:Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v:V→Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val:ℂ)))).mulVec:= by
  classical
  obtain ⟨B,hB⟩:= Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L:= M * B.map (C:ℂ →+* MvPolynomial V ℂ)
  have hs (x:V→ℂ):eval x L.det = (M.map (eval x)*B).det:= by
    have hb:(B.map (C:ℂ →+* MvPolynomial V ℂ)).map (eval x)=B:= by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁:eval x₀ L.det=1:= by rw [hs,hB,Matrix.det_one]
  have hn:L.det≠0:= by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd:L.det.totalDegree ≤ 2*Fintype.card I:= by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩:= nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x:V→ℂ:= fun i => ((v i).val:ℂ)
  have hdet:(M.map (eval x)*B).det≠0:= hs x ▸ hv
  have hsur:Function.Surjective (M.map (eval x)*B).mulVec:= Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩:= hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩
end ResearchVerification.Friedland.BoundedGrid.Grid
namespace ResearchVerification.Friedland.BoundedGrid
theorem bounded_of_witness {a b c r:ℕ} (h :
    ∃ x:Fin r→Fin a→ℂ, ∃ y:Fin r→Fin b→ℂ, ∃ z:Fin r→Fin c→ℂ,
      ∀ T:Fin a→Fin b→Fin c→ℂ, ∃ u:Fin r→Fin a→ℂ, ∃ v:Fin r→Fin b→ℂ,
        ∃ w:Fin r→Fin c→ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x:Fin r→Fin a→Fin (2*(a*b*c)+1), ∃ y:Fin r→Fin b→Fin (2*(a*b*c)+1),
      ∃ z:Fin r→Fin c→Fin (2*(a*b*c)+1), ∀ T:Fin a→Fin b→Fin c→ℂ,
        ∃ u:Fin r→Fin a→ℂ, ∃ v:Fin r→Fin b→ℂ, ∃ w:Fin r→Fin c→ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val:ℂ)*((z t k).val:ℂ)) +
            ((x t i).val:ℂ)*(v t j*((z t k).val:ℂ)) +
            ((x t i).val:ℂ)*(((y t j).val:ℂ)*w t k)):= by
  classical
  let I:= Fin a × Fin b × Fin c
  let J:= Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M:Matrix I J (MvPolynomial J ℂ):= fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t:J):((MvPolynomial.X s:MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm:∀ i j, (M i j).totalDegree ≤ 2:= by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q:J→ℂ) (i:Fin a) (j:Fin b) (k:Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t:Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))):= by
    change (∑ s:J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x:Fin r→Fin a→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ):J→ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩:= h
  have hs:Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec:= by
    intro T
    obtain ⟨u,v,w,hu⟩:= hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard:Fintype.card I = a*b*c:= by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩:= Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s:J):Fin (2*(a*b*c)+1):= Fin.cast (congrArg (fun n => 2*n+1) hcard) (g₀ s)
  have hg:Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val:ℂ)))).mulVec:= hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩:= hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)
end ResearchVerification.Friedland.BoundedGrid
end
section
namespace ResearchVerification.Friedland.RectH2
open scoped Nat BigOperators
def expected (b c:ℕ):ℕ :=
  3*b*c ⌈/⌉ (3+b+c-2)
theorem expected_eq (b c:ℕ) :
    expected b c = 3*b*c ⌈/⌉ (b+c+1):= by
  unfold expected
  rw [show 3+b+c-2=b+c+1 by omega]
def ActualSpan (I J K R:Type) [Fintype R]:Prop :=
  ∃ X:R→I→ℂ, ∃ Y:R→J→ℂ, ∃ Z:R→K→ℂ,
    ∀ T:I→J→K→ℂ,
      ∃ u:R→I→ℂ, ∃ v:R→J→ℂ, ∃ w:R→K→ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(Y t j*Z t k) +
          X t i*(v t j*Z t k) + X t i*(Y t j*w t k))
abbrev ComplexWitness (b c r:ℕ):Prop :=
  ActualSpan (Fin 3) (Fin b) (Fin c) (Fin r)
def BoundedWitness (b c r:ℕ):Prop :=
  let D:= 2*(3*b*c)+1
  ∃ x:Fin r→Fin 3→Fin D, ∃ y:Fin r→Fin b→Fin D,
    ∃ z:Fin r→Fin c→Fin D,
      ∀ T:Fin 3→Fin b→Fin c→ℂ,
        ∃ u:Fin r→Fin 3→ℂ, ∃ v:Fin r→Fin b→ℂ,
          ∃ w:Fin r→Fin c→ℂ,
            ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val:ℂ)*((z t k).val:ℂ)) +
              ((x t i).val:ℂ)*(v t j*((z t k).val:ℂ)) +
              ((x t i).val:ℂ)*(((y t j).val:ℂ)*w t k))
def H2Exact:Prop :=
  ∀ b c:ℕ, 5 ≤ b→b < c→c < 2*(b-1) →
    BoundedWitness b c (expected b c)
theorem bounded_of_complex {b c r:ℕ} (h:ComplexWitness b c r) :
    BoundedWitness b c r :=
  BoundedGrid.bounded_of_witness h
theorem exact_of_complex
    (h:∀ b c:ℕ, 5 ≤ b→b < c→c < 2*(b-1) →
      ComplexWitness b c (expected b c)):H2Exact:= by
  intro b c hb hbc hc
  exact bounded_of_complex (h b c hb hbc hc)
theorem complex_of_bounded {b c r:ℕ} (h:BoundedWitness b c r) :
    ComplexWitness b c r:= by
  obtain ⟨x,y,z,hspan⟩:= h
  exact ⟨fun t i => ((x t i).val:ℂ),
    fun t j => ((y t j).val:ℂ),
    fun t k => ((z t k).val:ℂ),hspan⟩
end ResearchVerification.Friedland.RectH2
end
section
namespace ResearchVerification.Friedland.RectH2.LocalParameters
def leftU (b q:ℕ):ℤ:= 2*(b:ℤ)-q
def leftL (b q:ℕ):ℤ:= (q:ℤ)-b
def leftK (b q:ℕ):ℤ:= leftL b q-leftU b q
def rightV (T p:ℕ):ℤ:= 2*(T:ℤ)-p
def rightR (T p:ℕ):ℤ:= (p:ℤ)-T
def rightJ (T p:ℕ):ℤ:= rightV T p-rightR T p
def slack (b T q p:ℕ):ℤ :=
  (q:ℤ)*T+(p:ℤ)*((b:ℤ)+1)-3*(b:ℤ)*T
def A (b q:ℕ):ℤ:= leftU b q
def G (b q:ℕ):ℤ:= leftK b q-A b q
def B (T p:ℕ):ℤ:= rightR T p
def D (T p:ℕ):ℤ:= rightJ T p-B T p
def a0 (b q:ℕ):ℤ:= A b q-G b q
theorem signed_identities (b T q p:ℕ) :
    (q:ℤ)=5*A b q+2*G b q ∧
    (b:ℤ)=3*A b q+G b q ∧
    (p:ℤ)=4*B T p+D T p ∧
    (T:ℤ)=3*B T p+D T p ∧
    A b q*D T p-G b q*B T p=(p:ℤ)-slack b T q p:= by
  simp only [A, G, B, D, leftK, leftL, leftU, rightJ, rightR, rightV, slack]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring
structure NarrowChart (b T q p:ℕ):Prop where
  width_pos:0 < T
  owners_gt:T < p
  owners_le:p ≤ q
  slack_nonneg:0 ≤ slack b T q p
  left_pos:0 < leftU b q
  left_small:leftU b q < leftL b q
  left_floor_zero:leftU b q < leftK b q
  positive_G:0 < G b q
  positive_a0:0 < a0 b q
  three_a0:3*a0 b q ≤ G b q
  free_labels:a0 b q ≤ (q:ℤ)-p
def DenseRight (T p:ℕ):Prop:= rightV T p ≤ rightR T p
def UnequalFloor (T p:ℕ):Prop :=
  0 < rightJ T p ∧ rightJ T p ≤ rightR T p
def Aligned (T p:ℕ):Prop :=
  0 < rightR T p ∧ rightR T p < rightJ T p ∧ B T p ≤ D T p
def Unbalanced (T p:ℕ):Prop :=
  0 < rightR T p ∧ rightR T p < rightJ T p ∧
    0 < D T p ∧ D T p < B T p
theorem classify {b T q p:ℕ} (h:NarrowChart b T q p) :
    DenseRight T p ∨ UnequalFloor T p ∨ Aligned T p ∨ Unbalanced T p:= by
  have hp:(T:ℤ) < (p:ℤ):= by exact_mod_cast h.owners_gt
  have hR:0 < rightR T p:= by
    unfold rightR
    linarith
  by_cases hd:DenseRight T p
  · exact Or.inl hd
  have hJ:0 < rightJ T p:= by
    unfold DenseRight at hd
    unfold rightJ
    exact sub_pos.mpr (lt_of_not_ge hd)
  by_cases he:rightJ T p ≤ rightR T p
  · exact Or.inr (Or.inl ⟨hJ,he⟩)
  have hf:rightR T p < rightJ T p:= lt_of_not_ge he
  by_cases ha:B T p ≤ D T p
  · exact Or.inr (Or.inr (Or.inl ⟨hR,hf,ha⟩))
  have hD:0 < D T p:= by
    unfold D B
    exact sub_pos.mpr hf
  exact Or.inr (Or.inr (Or.inr ⟨hR,hf,hD,lt_of_not_ge ha⟩))
end ResearchVerification.Friedland.RectH2.LocalParameters
end
section
namespace ResearchVerification.Friedland.RectH2.WeightedMoments
open Matrix
variable {G N:Type}
abbrev Index (s:G→ℕ) (extra:ℕ) :=
  Σ g:G, Fin (3*s g+1+extra)
abbrev Input (s:G→ℕ):= Σ g:G, Fin (s g)
abbrev Output (s:G→ℕ):= Σ g:G, Fin (s g+1)
def rowIndex (s:G→ℕ) (extra:ℕ) (o:Output s):Index s extra :=
  ⟨o.1,⟨3*o.2.val,by have H:= o.2.isLt; omega⟩⟩
def colIndex (s:G→ℕ) (extra:ℕ) (i:Input s):Index s extra :=
  ⟨i.1,⟨3*i.2.val+1,by have H:= i.2.isLt; omega⟩⟩
def oneIndex (s:G→ℕ) (extra:ℕ) (i:Input s):Index s extra :=
  ⟨i.1,⟨3*i.2.val+2,by have H:= i.2.isLt; omega⟩⟩
def low (s:G→ℕ) (i:Input s):Output s :=
  ⟨i.1,⟨i.2.val,by have H:= i.2.isLt; omega⟩⟩
def high (s:G→ℕ) (i:Input s):Output s :=
  ⟨i.1,⟨i.2.val+1,by have H:= i.2.isLt; omega⟩⟩
theorem row_injective (s:G→ℕ) (extra:ℕ) :
    Function.Injective (rowIndex s extra):= by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  have hg:g=h:= congrArg Sigma.fst he
  subst h
  have hn:3*a.val=3*b.val :=
    congrArg (fun q:Index s extra => q.2.val) he
  have hab:a=b:= Fin.ext (by omega)
  subst b
  rfl
theorem row_ne_col (s:G→ℕ) (extra:ℕ) (o:Output s) (i:Input s) :
    rowIndex s extra o ≠ colIndex s extra i:= by
  intro h
  have hn:3*o.2.val=3*i.2.val+1 :=
    congrArg (fun q:Index s extra => q.2.val) h
  omega
theorem row_ne_one (s:G→ℕ) (extra:ℕ) (o:Output s) (i:Input s) :
    rowIndex s extra o ≠ oneIndex s extra i:= by
  intro h
  have hn:3*o.2.val=3*i.2.val+2 :=
    congrArg (fun q:Index s extra => q.2.val) h
  omega
noncomputable def evaluation (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ):Matrix N (Index s extra) ℂ :=
  fun n j => alpha n j.1 * (x n)⁻¹ * (x n)^j.2.val
theorem eval_one (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ) (n:N) (i:Input s) :
    x n * evaluation s extra x alpha n (colIndex s extra i) =
      evaluation s extra x alpha n (oneIndex s extra i):= by
  change x n * (alpha n i.1 * (x n)⁻¹ * (x n)^(3*i.2.val+1)) =
    alpha n i.1 * (x n)⁻¹ * (x n)^((3*i.2.val+1)+1)
  rw [pow_succ (x n) (3*i.2.val+1)]
  ring
theorem eval_inverse (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ) (n:N) (i:Input s)
    (hx:x n ≠ 0) :
    (x n)⁻¹ * evaluation s extra x alpha n (colIndex s extra i) =
      evaluation s extra x alpha n (rowIndex s extra (low s i)):= by
  change (x n)⁻¹ * (alpha n i.1 * (x n)⁻¹ * (x n)^(3*i.2.val+1)) =
    alpha n i.1 * (x n)⁻¹ * (x n)^(3*i.2.val)
  rw [pow_succ (x n) (3*i.2.val)]
  field_simp [hx]
theorem eval_two (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ) (n:N) (i:Input s) :
    (x n)^2 * evaluation s extra x alpha n (colIndex s extra i) =
      evaluation s extra x alpha n (rowIndex s extra (high s i)):= by
  change (x n)^2 * (alpha n i.1 * (x n)⁻¹ * (x n)^(3*i.2.val+1)) =
    alpha n i.1 * (x n)⁻¹ * (x n)^(3*(i.2.val+1))
  rw [show 3*(i.2.val+1)=3*i.2.val+1+2 by omega,
    pow_add (x n) (3*i.2.val+1) 2]
  ring
def projection (s:G→ℕ) (extra:ℕ)
    (V:Matrix (Index s extra) N ℂ):Matrix (Output s) N ℂ :=
  V.submatrix (rowIndex s extra) id
noncomputable def columns (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ):Matrix N (Input s) ℂ :=
  (evaluation s extra x alpha).submatrix id (colIndex s extra)
section Moments
variable [Fintype N] [DecidableEq N] [DecidableEq G]
theorem selected_moment (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s extra) N ℂ)
    (hV:V * evaluation s extra x alpha = 1)
    (d:N→ℂ) (c:Input s→Index s extra)
    (hc:∀ n i, d n * evaluation s extra x alpha n (colIndex s extra i) =
      evaluation s extra x alpha n (c i)) :
    projection s extra V * diagonal d * columns s extra x alpha =
      fun o i => if rowIndex s extra o = c i then 1 else 0:= by
  ext o i
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,projection,columns,Matrix.submatrix_apply,id_eq]
  calc
    _ = ∑ n, V (rowIndex s extra o) n * evaluation s extra x alpha n (c i):= by
      apply Finset.sum_congr rfl
      intro n _
      rw [mul_assoc,hc]
    _ = _:= by
      change (V * evaluation s extra x alpha) (rowIndex s extra o) (c i) = _
      rw [hV,Matrix.one_apply]
omit [DecidableEq N] in
theorem moment_zero (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s extra) N ℂ)
    (hV:V * evaluation s extra x alpha = 1) :
    projection s extra V * columns s extra x alpha = 0:= by
  ext o i
  change (V * evaluation s extra x alpha)
    (rowIndex s extra o) (colIndex s extra i) = 0
  rw [hV,Matrix.one_apply,if_neg (row_ne_col s extra o i)]
theorem moment_one (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s extra) N ℂ)
    (hV:V * evaluation s extra x alpha = 1) :
    projection s extra V * diagonal x * columns s extra x alpha = 0:= by
  rw [selected_moment s extra x alpha V hV x (oneIndex s extra)
    (fun n i => eval_one s extra x alpha n i)]
  ext o i
  simp [row_ne_one s extra o i]
theorem moment_inverse (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s extra) N ℂ)
    (hV:V * evaluation s extra x alpha = 1)
    (hx:∀ n, x n ≠ 0) :
    projection s extra V * diagonal (fun n => (x n)⁻¹) *
      columns s extra x alpha =
      fun o i => if o = low s i then 1 else 0:= by
  rw [selected_moment s extra x alpha V hV _ (rowIndex s extra ∘ low s)
    (fun n i => eval_inverse s extra x alpha n i (hx n))]
  ext o i
  simp only [Function.comp_apply,(row_injective s extra).eq_iff]
theorem moment_two (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s extra) N ℂ)
    (hV:V * evaluation s extra x alpha = 1) :
    projection s extra V * diagonal (fun n => (x n)^2) *
      columns s extra x alpha =
      fun o i => if o = high s i then 1 else 0:= by
  rw [selected_moment s extra x alpha V hV _ (rowIndex s extra ∘ high s)
    (fun n i => eval_two s extra x alpha n i)]
  ext o i
  simp only [Function.comp_apply,(row_injective s extra).eq_iff]
end Moments
end ResearchVerification.Friedland.RectH2.WeightedMoments
end
section
namespace ResearchVerification.Friedland.RectH2.PartialTangent
open scoped BigOperators
open MvPolynomial
variable {I J K R:Type}
def leftOwner {S:Type}:R ⊕ S→Bool
  | .inl _ => true
  | .inr _ => false
def rightOwner {S:Type}:R ⊕ S→Bool
  | .inl _ => false
  | .inr _ => true
abbrev Col (I J K R:Type):= R × (I ⊕ (J ⊕ K))
def pack {S:Type} (x:R→I→S) (y:R→J→S)
    (z:R→K→S):Col I J K R→S :=
  fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
def matrix {S:Type} [CommRing S] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] (own:R→Bool)
    (x:R→I→S) (y:R→J→S) (z:R→K→S) :
    Matrix (I × J × K) (Col I J K R) S :=
  fun (i,j,k) (t,d) => match d with
    | .inl i' => if own t = true ∧ i'=i then y t j*z t k else 0
    | .inr (.inl j') => if own t = true ∧ j'=j then x t i*z t k else 0
    | .inr (.inr k') => if k'=k then x t i*y t j else 0
def At [Fintype R] (own:R→Bool)
    (x:R→I→ℂ) (y:R→J→ℂ) (z:R→K→ℂ):Prop :=
  ∀ T:I→J→K→ℂ,
    ∃ u:R→I→ℂ, ∃ v:R→J→ℂ, ∃ w:R→K→ℂ,
      ∀ i j k, T i j k = ∑ t,
        ((if own t = true then u t i*(y t j*z t k)+
          x t i*(v t j*z t k) else 0)+x t i*(y t j*w t k))
def Spans [Fintype R] (own:R→Bool):Prop :=
  ∃ x:R→I→ℂ, ∃ y:R→J→ℂ, ∃ z:R→K→ℂ, At own x y z
theorem reindex_labels {R':Type} [Fintype R] [Fintype R']
    (e:R' ≃ R) (own:R→Bool) (h:Spans (I:=I) (J:=J) (K:=K) own) :
    Spans (I:=I) (J:=J) (K:=K) (own ∘ e):= by
  obtain ⟨x,y,z,hs⟩:= h
  refine ⟨x ∘ e,y ∘ e,z ∘ e,?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩:= hs T
  refine ⟨u ∘ e,v ∘ e,w ∘ e,?_⟩
  intro i j k
  exact (ht i j k).trans (e.sum_comp (fun t =>
    ((if own t = true then u t i*(y t j*z t k)+
      x t i*(v t j*z t k) else 0)+x t i*(y t j*w t k)))).symm
section Matrix
variable [Fintype I] [Fintype J] [Fintype K] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
theorem action (own:R→Bool)
    (x:R→I→ℂ) (y:R→J→ℂ) (z:R→K→ℂ)
    (g:Col I J K R→ℂ) (i:I) (j:J) (k:K) :
    (matrix own x y z).mulVec g (i,j,k) = ∑ t,
      ((if own t = true then g (t,.inl i)*(y t j*z t k)+
        x t i*(g (t,.inr (.inl j))*z t k) else 0)+
        x t i*(y t j*g (t,.inr (.inr k)))):= by
  change (∑ s:Col I J K R, matrix own x y z (i,j,k) s*g s)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  by_cases h:own t = true
  · simp [matrix,h,ite_mul,Finset.sum_ite_eq']
    ring
  · simp [matrix,h,ite_mul,Finset.sum_ite_eq']
    ring
theorem at_iff_surjective (own:R→Bool)
    (x:R→I→ℂ) (y:R→J→ℂ) (z:R→K→ℂ) :
    At own x y z ↔ Function.Surjective (matrix own x y z).mulVec:= by
  constructor
  · intro h T
    obtain ⟨u,v,w,ht⟩:= h (fun i j k => T (i,j,k))
    refine ⟨pack u v w,?_⟩
    funext q
    obtain ⟨i,j,k⟩:= q
    rw [action]
    exact (ht i j k).symm
  · intro h T
    obtain ⟨g,hg⟩:= h (fun q => T q.1 q.2.1 q.2.2)
    refine ⟨fun t i => g (t,.inl i),fun t j => g (t,.inr (.inl j)),
      fun t k => g (t,.inr (.inr k)),?_⟩
    intro i j k
    exact (congrFun hg (i,j,k)).symm.trans (action own x y z g i j k)
end Matrix
section Evaluation
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
theorem eval_matrix {V:Type} (own:R→Bool)
    (x:R→I→MvPolynomial V ℂ) (y:R→J→MvPolynomial V ℂ)
    (z:R→K→MvPolynomial V ℂ) (p:V→ℂ) :
    (matrix own x y z).map (eval p) =
      matrix own (fun t i => eval p (x t i)) (fun t j => eval p (y t j))
        (fun t k => eval p (z t k)):= by
  ext q d
  rcases q with ⟨i,j,k⟩
  rcases d with ⟨t,i'|j'|k'⟩ <;>
    simp only [Matrix.map_apply,matrix] <;> split <;> simp
end Evaluation
def Witness (b T q p:ℕ):Prop :=
  Spans (I:=Fin 3) (J:=Fin b) (K:=Fin T)
    (leftOwner (R:=Fin p) (S:=Fin (q-p)))
end ResearchVerification.Friedland.RectH2.PartialTangent
end
section
namespace ResearchVerification.Friedland.RectH2.LoewnerNormal
open scoped BigOperators
open PartialTangent
variable {I J K R:Type}
variable [Fintype I] [Fintype J] [Fintype K]
def first (y:R→J→ℂ) (z:R→K→ℂ)
    (F:I × J × K→ℂ) (a:R) (i:I):ℂ :=
  ∑ j, ∑ k, (y a j*z a k)*F (i,j,k)
def second (x:R→I→ℂ) (z:R→K→ℂ)
    (F:I × J × K→ℂ) (a:R) (j:J):ℂ :=
  ∑ i, ∑ k, (x a i*z a k)*F (i,j,k)
def third (x:R→I→ℂ) (y:R→J→ℂ)
    (F:I × J × K→ℂ) (a:R) (k:K):ℂ :=
  ∑ i, ∑ j, (x a i*y a j)*F (i,j,k)
section Matrix
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
theorem first_action (own:R→Bool) (x:R→I→ℂ)
    (y:R→J→ℂ) (z:R→K→ℂ) (F:I × J × K→ℂ)
    (a:R) (i:I) :
    (matrix own x y z).transpose.mulVec F (a,.inl i) =
      if own a = true then first y z F a i else 0:= by
  classical
  by_cases h:own a = true
  · rw [if_pos h]
    change (∑ p:I × J × K, matrix own x y z p (a,.inl i)*F p)=_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp [matrix,h,first]
    · intro i' _ hn
      simp [matrix,Ne.symm hn]
    · simp
  · rw [if_neg h]
    simp [Matrix.mulVec,dotProduct,matrix,h]
theorem second_action (own:R→Bool) (x:R→I→ℂ)
    (y:R→J→ℂ) (z:R→K→ℂ) (F:I × J × K→ℂ)
    (a:R) (j:J) :
    (matrix own x y z).transpose.mulVec F (a,.inr (.inl j)) =
      if own a = true then second x z F a j else 0:= by
  classical
  by_cases h:own a = true
  · rw [if_pos h]
    change (∑ p:I × J × K, matrix own x y z p (a,.inr (.inl j))*F p)=_
    simp only [Fintype.sum_prod_type,second]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single j]
    · simp [matrix,h]
    · intro j' _ hn
      simp [matrix,Ne.symm hn]
    · simp
  · rw [if_neg h]
    simp [Matrix.mulVec,dotProduct,matrix,h]
theorem third_action (own:R→Bool) (x:R→I→ℂ)
    (y:R→J→ℂ) (z:R→K→ℂ) (F:I × J × K→ℂ)
    (a:R) (k:K) :
    (matrix own x y z).transpose.mulVec F (a,.inr (.inr k)) =
      third x y F a k:= by
  classical
  change (∑ p:I × J × K, matrix own x y z p (a,.inr (.inr k))*F p)=_
  simp only [Fintype.sum_prod_type,third]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single k]
  · simp [matrix]
  · intro k' _ hn
    simp [matrix,Ne.symm hn]
  · simp
theorem conormal_iff (own:R→Bool) (x:R→I→ℂ)
    (y:R→J→ℂ) (z:R→K→ℂ) (F:I × J × K→ℂ) :
    (matrix own x y z).transpose.mulVec F = 0 ↔
      (∀ a, own a = true→∀ i, first y z F a i = 0) ∧
      (∀ a, own a = true→∀ j, second x z F a j = 0) ∧
      (∀ a k, third x y F a k = 0):= by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a ha i
      have H:= congrFun h (a,.inl i)
      rw [first_action,if_pos ha] at H
      exact H
    · intro a ha j
      have H:= congrFun h (a,.inr (.inl j))
      rw [second_action,if_pos ha] at H
      exact H
    · intro a k
      have H:= congrFun h (a,.inr (.inr k))
      rw [third_action] at H
      exact H
  · rintro ⟨hf,hs,ht⟩
    funext q
    rcases q with ⟨a,i|j|k⟩
    · rw [first_action]
      by_cases ha:own a = true
      · rw [if_pos ha,hf a ha i]
        rfl
      · rw [if_neg ha]
        rfl
    · rw [second_action]
      by_cases ha:own a = true
      · rw [if_pos ha,hs a ha j]
        rfl
      · rw [if_neg ha]
        rfl
    · rw [third_action,ht a k]
      rfl
end Matrix
def slice (y:R→J→ℂ) (z:R→K→ℂ)
    (F:I × J × K→ℂ) (a b:R) (i:I):ℂ :=
  ∑ j, ∑ k, (y a j*z b k)*F (i,j,k)
omit [Fintype I] in
theorem slice_diagonal (y:R→J→ℂ) (z:R→K→ℂ)
    (F:I × J × K→ℂ) (a:R) (i:I) :
    slice y z F a a i = first y z F a i:= rfl
theorem left_label (x:R→I→ℂ) (y:R→J→ℂ)
    (z:R→K→ℂ) (F:I × J × K→ℂ) (a b:R)
    (h:∀ k, third x y F a k=0) :
    ∑ i, x a i*slice y z F a b i = 0:= by
  calc
    _ = ∑ i, ∑ j, ∑ k, z b k*((x a i*y a j)*F (i,j,k)):= by
      simp only [slice,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ i, ∑ k, ∑ j, z b k*((x a i*y a j)*F (i,j,k)):= by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, z b k*((x a i*y a j)*F (i,j,k)):= by
      rw [Finset.sum_comm]
    _ = ∑ k, z b k*third x y F a k:= by
      simp only [third,Finset.mul_sum]
    _ = 0:= by simp [h]
theorem right_label (x:R→I→ℂ) (y:R→J→ℂ)
    (z:R→K→ℂ) (F:I × J × K→ℂ) (a b:R)
    (h:∀ j, second x z F b j=0) :
    ∑ i, x b i*slice y z F a b i = 0:= by
  calc
    _ = ∑ i, ∑ j, ∑ k, y a j*((x b i*z b k)*F (i,j,k)):= by
      simp only [slice,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j, ∑ i, ∑ k, y a j*((x b i*z b k)*F (i,j,k)):= by
      rw [Finset.sum_comm]
    _ = ∑ j, y a j*second x z F b j:= by
      simp only [second,Finset.mul_sum]
    _ = 0:= by simp [h]
def conic (t f:R→ℂ) (a:R):Fin 3→ℂ:= ![1,t a,f a]
theorem conic_left (t f:R→ℂ) (y:R→J→ℂ)
    (z:R→K→ℂ) (F:Fin 3 × J × K→ℂ) (a b:R)
    (h:∀ k, third (conic t f) y F a k=0) :
    slice y z F a b 0 + t a*slice y z F a b 1 +
      f a*slice y z F a b 2=0:= by
  simpa [conic,Fin.sum_univ_three,add_assoc] using left_label (conic t f) y z F a b h
theorem conic_right (t f:R→ℂ) (y:R→J→ℂ)
    (z:R→K→ℂ) (F:Fin 3 × J × K→ℂ) (a b:R)
    (h:∀ j, second (conic t f) z F b j=0) :
    slice y z F a b 0 + t b*slice y z F a b 1 +
      f b*slice y z F a b 2=0:= by
  simpa [conic,Fin.sum_univ_three,add_assoc] using right_label (conic t f) y z F a b h
theorem loewner_offdiag (x y fx fy m₀ m₁ m₂:ℂ)
    (hne:x ≠ y)
    (h₁:m₀+x*m₁+fx*m₂=0)
    (h₂:m₀+y*m₁+fy*m₂=0) :
    m₁ = -((fx-fy)/(x-y))*m₂:= by
  field_simp [sub_ne_zero.mpr hne]
  linear_combination h₁-h₂
theorem conic_divided_diff (x y eps wx wy:ℂ) (hne:x ≠ y) :
    ((x^2+eps*wx)-(y^2+eps*wy))/(x-y) =
      x+y+eps*((wx-wy)/(x-y)):= by
  field_simp [sub_ne_zero.mpr hne]
  ring
theorem laurent_divided_diff (x y:ℂ) (hx:x ≠ 0) (hy:y ≠ 0)
    (hne:x ≠ y) :
    ((x^5-1/x)-(y^5-1/y))/(x-y) =
      x^4+x^3*y+x^2*y^2+x*y^3+y^4+1/(x*y):= by
  field_simp [hx,hy,sub_ne_zero.mpr hne]
  ring
end ResearchVerification.Friedland.RectH2.LoewnerNormal
end
section
namespace ResearchVerification.Friedland.RectH2.LaurentProjection
open Matrix
variable {I J K H U V:Type}
noncomputable def weight (a:J→ℂ) (b:K→ℂ) (M:Matrix J K ℂ) :
    Matrix J K ℂ:= fun j k => a j*M j k*b k
noncomputable def laurentWeight (x:J→ℂ) (y:K→ℂ)
    (M:Matrix J K ℂ):Matrix J K ℂ :=
  weight (fun j => x j^4) (fun _ => 1) M +
  weight (fun j => x j^3) y M +
  weight (fun j => x j^2) (fun k => y k^2) M +
  weight x (fun k => y k^3) M +
  weight (fun _ => 1) (fun k => y k^4) M +
  weight (fun j => (x j)⁻¹) (fun k => (y k)⁻¹) M
theorem actual_weight (x:J→ℂ) (y:K→ℂ) (M:Matrix J K ℂ)
    (hx:∀ j, x j ≠ 0) (hy:∀ k, y k ≠ 0)
    (hdiag:∀ j k, x j = y k→M j k = 0) :
    (fun j k => (((x j)^5-1/x j)-((y k)^5-1/y k))/(x j-y k)*M j k :
      Matrix J K ℂ) = laurentWeight x y M:= by
  ext j k
  by_cases h:x j = y k
  · simp [laurentWeight,weight,hdiag j k h]
  · rw [LoewnerNormal.laurent_divided_diff (x j) (y k) (hx j) (hy k) h]
    simp only [laurentWeight,Matrix.add_apply,weight,one_mul,mul_one]
    field_simp [hx j,hy k]
theorem weight_eq [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (a:J→ℂ) (b:K→ℂ) (M:Matrix J K ℂ) :
    weight a b M = diagonal a * M * diagonal b:= by
  ext j k
  simp only [weight,Matrix.mul_diagonal,Matrix.diagonal_mul]
theorem project_weight [Fintype J] [Fintype K] [Fintype U] [Fintype V]
    [DecidableEq J] [DecidableEq K]
    (P:Matrix I J ℂ) (A:Matrix J U ℂ) (X:Matrix U V ℂ)
    (B:Matrix V K ℂ) (Q:Matrix K H ℂ) (a:J→ℂ) (b:K→ℂ) :
    P * weight a b (A*X*B) * Q =
      (P*diagonal a*A)*X*(B*diagonal b*Q):= by
  rw [weight_eq]
  simp only [Matrix.mul_assoc]
theorem two_surviving_terms
    [Fintype J] [Fintype K] [Fintype U] [Fintype V]
    [DecidableEq J] [DecidableEq K]
    (P:Matrix I J ℂ) (A:Matrix J U ℂ) (X:Matrix U V ℂ)
    (B:Matrix V K ℂ) (Q:Matrix K H ℂ) (x:J→ℂ) (y:K→ℂ)
    (hL0:P*A=0) (hL1:P*diagonal x*A=0)
    (hR0:B*Q=0) (hR1:B*diagonal y*Q=0) :
    P*laurentWeight x y (A*X*B)*Q =
      (P*diagonal (fun j => x j^2)*A)*X*
        (B*diagonal (fun k => y k^2)*Q) +
      (P*diagonal (fun j => (x j)⁻¹)*A)*X*
        (B*diagonal (fun k => (y k)⁻¹)*Q):= by
  have h40:P*weight (fun j => x j^4) (fun _ => 1) (A*X*B)*Q=0:= by
    rw [project_weight,Matrix.diagonal_one,Matrix.mul_one,hR0,Matrix.mul_zero]
  have h31:P*weight (fun j => x j^3) y (A*X*B)*Q=0:= by
    rw [project_weight,hR1,Matrix.mul_zero]
  have h13:P*weight x (fun k => y k^3) (A*X*B)*Q=0:= by
    rw [project_weight,hL1,Matrix.zero_mul,Matrix.zero_mul]
  have h04:P*weight (fun _ => 1) (fun k => y k^4) (A*X*B)*Q=0:= by
    rw [project_weight,Matrix.diagonal_one,Matrix.mul_one,hL0,Matrix.zero_mul,Matrix.zero_mul]
  unfold laurentWeight
  simp only [Matrix.mul_add,Matrix.add_mul]
  rw [h40,h31,h13,h04]
  simp only [zero_add,add_zero,project_weight]
end ResearchVerification.Friedland.RectH2.LaurentProjection
end
section
namespace ResearchVerification.Friedland.RectH2.SecondaryArithmetic
end ResearchVerification.Friedland.RectH2.SecondaryArithmetic
end
section
namespace ResearchVerification.Friedland.RectH2.PathPencil
def Supported (l s:ℕ) (X:ℕ→ℕ→ℂ):Prop :=
  ∀ i j, l < i ∨ s ≤ j→X i j = 0
def PairKernel (l s:ℕ) (X:ℕ→ℕ→ℂ):Prop :=
  ∀ i, i < l→∀ j, j ≤ s →
    X i j + (if j=0 then 0 else X (i+1) (j-1)) = 0
theorem next_row {l s:ℕ} {X:ℕ→ℕ→ℂ}
    (hs:Supported l s X) (hk:PairKernel l s X)
    {i:ℕ} (hi:i < l) (j:ℕ) :
    X (i+1) j = -X i (j+1):= by
  by_cases hj:j < s
  · have H:= hk i hi (j+1) (by omega)
    have hpos:j+1 ≠ 0:= by omega
    simp only [hpos,if_false,Nat.add_sub_cancel] at H
    linear_combination H
  · have ha:= hs (i+1) j (Or.inr (by omega))
    have hb:= hs i (j+1) (Or.inr (by omega))
    rw [ha,hb,neg_zero]
theorem alternating {l s:ℕ} {X:ℕ→ℕ→ℂ}
    (hs:Supported l s X) (hk:PairKernel l s X) :
    ∀ i, i ≤ l→∀ j, X i j = (-1:ℂ)^i*X 0 (i+j):= by
  intro i
  induction i with
  | zero =>
    intro _ j
    simp
  | succ i ih =>
    intro hi j
    rw [next_row hs hk (show i < l by omega) j,
      ih (by omega) (j+1),pow_succ]
    rw [show i+(j+1)=i+1+j by omega]
    ring
theorem kernel_iff {l s:ℕ} {X:ℕ→ℕ→ℂ}
    (hs:Supported l s X) :
    PairKernel l s X ↔
      ∃ Z:ℕ→ℂ, (∀ d, d < l ∨ s ≤ d→Z d=0) ∧
        ∀ i, i ≤ l→∀ j, X i j=(-1:ℂ)^i*Z (i+j):= by
  constructor
  · intro hk
    refine ⟨X 0,?_,alternating hs hk⟩
    intro d hd
    rcases hd with hd | hd
    · have H:= hk d hd 0 (Nat.zero_le _)
      simp at H
      have h:= alternating hs hk d (by omega) 0
      rw [H,Nat.add_zero] at h
      have hh:(-1:ℂ)^d*X 0 d=0:= h.symm
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))
    · exact hs 0 d (Or.inr hd)
  · rintro ⟨Z,hZ,hX⟩ i hi j _
    by_cases hj:j=0
    · subst j
      rw [hX i (by omega) 0,Nat.add_zero,hZ i (Or.inl hi)]
      simp
    · rw [if_neg hj,hX i (by omega) j,hX (i+1) (by omega) (j-1),
        show i+1+(j-1)=i+j by omega,pow_succ]
      ring
def paddedParameter (l s:ℕ) (z:Fin (s-l)→ℂ) (d:ℕ):ℂ :=
  if h:l ≤ d ∧ d < s then z ⟨d-l,by omega⟩ else 0
def lift (l s:ℕ) (z:Fin (s-l)→ℂ) (i j:ℕ):ℂ :=
  if i ≤ l then (-1:ℂ)^i*paddedParameter l s z (i+j) else 0
theorem lift_supported (l s:ℕ) (z:Fin (s-l)→ℂ) :
    Supported l s (lift l s z):= by
  intro i j h
  rcases h with hi | hj
  · simp [lift,not_le.mpr hi]
  · have hn:¬(l ≤ i+j ∧ i+j < s):= by omega
    simp [lift,paddedParameter,hn]
theorem lift_kernel (l s:ℕ) (z:Fin (s-l)→ℂ) :
    PairKernel l s (lift l s z):= by
  apply (kernel_iff (lift_supported l s z)).mpr
  refine ⟨paddedParameter l s z,?_,?_⟩
  · intro d hd
    have hn:¬(l ≤ d ∧ d < s):= by omega
    simp [paddedParameter,hn]
  · intro i hi j
    simp [lift,hi]
theorem lift_injective (l s:ℕ):Function.Injective (lift l s):= by
  intro z w h
  funext d
  have hd:l+(d:ℕ) < s:= by have H:= d.isLt; omega
  have he:l ≤ l+(d:ℕ) ∧ l+(d:ℕ) < s:= ⟨Nat.le_add_right _ _,hd⟩
  have H:= congrFun (congrFun h 0) (l+d.val)
  have hi:(⟨l+d.val-l,by omega⟩:Fin (s-l))=d:= by
    apply Fin.ext
    simp
  simpa [lift,paddedParameter,he,hi] using H
theorem exists_lift {l s:ℕ} {X:ℕ→ℕ→ℂ}
    (hs:Supported l s X) (hk:PairKernel l s X) :
    ∃ z:Fin (s-l)→ℂ, lift l s z=X:= by
  obtain ⟨Z,hZ,hX⟩:= (kernel_iff hs).mp hk
  let z:Fin (s-l)→ℂ:= fun d => Z (l+d.val)
  refine ⟨z,?_⟩
  funext i j
  by_cases hi:i ≤ l
  · rw [hX i hi j]
    unfold lift
    rw [if_pos hi]
    by_cases h:l ≤ i+j ∧ i+j < s
    · have he:l+(i+j-l)=i+j:= by omega
      simp [paddedParameter,h,z,he]
    · have hh:i+j < l ∨ s ≤ i+j:= by omega
      rw [hZ _ hh]
      simp [paddedParameter,h]
  · have H:= hs i j (Or.inl (lt_of_not_ge hi))
    simp [lift,hi,H]
end ResearchVerification.Friedland.RectH2.PathPencil
end
section
namespace ResearchVerification.Friedland.RectH2.CanonicalMatrix
open scoped BigOperators
open PathPencil
abbrev In (l s:ℕ):= Fin (l+1) × Fin s
abbrev Out (l s:ℕ):= Fin l × Fin (s+1)
def pad (l s:ℕ) (x:In l s→ℂ) (i j:ℕ):ℂ :=
  if hi:i < l+1 then
    if hj:j < s then x (⟨i,hi⟩,⟨j,hj⟩) else 0
  else 0
theorem pad_supported (l s:ℕ) (x:In l s→ℂ) :
    Supported l s (pad l s x):= by
  intro i j h
  rcases h with h | h
  · have hi:¬ i < l+1:= by omega
    simp [pad,hi]
  · simp [pad,not_lt.mpr h]
theorem pad_at (l s:ℕ) (x:In l s→ℂ) (q:In l s) :
    pad l s x q.1.val q.2.val=x q:= by
  rcases q with ⟨i,j⟩
  simp [pad,i.isLt,j.isLt]
def pair (l s:ℕ):Matrix (Out l s) (In l s) ℂ :=
  fun u v =>
    (if v.1.val=u.1.val ∧ v.2.val=u.2.val then 1 else 0) +
    (if v.1.val=u.1.val+1 ∧ u.2.val=v.2.val+1 then 1 else 0)
theorem select_sum (l s i j:ℕ) (x:In l s→ℂ) :
    (∑ q:In l s, if q.1.val=i ∧ q.2.val=j then x q else 0)=pad l s x i j:= by
  classical
  by_cases hi:i < l+1
  · by_cases hj:j < s
    · let q₀:In l s:= (⟨i,hi⟩,⟨j,hj⟩)
      rw [Finset.sum_eq_single q₀]
      · simp [q₀,pad,hi,hj]
      · intro q _ hq
        have hne:¬(q.1.val=i ∧ q.2.val=j):= by
          intro h
          apply hq
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        simp [hne]
      · simp
    · rw [show pad l s x i j=0 by simp [pad,hi,hj]]
      apply Finset.sum_eq_zero
      intro q _
      have hne:q.2.val ≠ j:= by
        intro h
        apply hj
        rw [← h]
        exact q.2.isLt
      simp [hne]
  · rw [show pad l s x i j=0 by simp [pad,hi]]
    apply Finset.sum_eq_zero
    intro q _
    have hne:q.1.val ≠ i:= by
      intro h
      apply hi
      rw [← h]
      exact q.1.isLt
    simp [hne]
theorem action (l s:ℕ) (x:In l s→ℂ) (u:Out l s) :
    (pair l s).mulVec x u=pad l s x u.1.val u.2.val+
      (if u.2.val=0 then 0 else pad l s x (u.1.val+1) (u.2.val-1)):= by
  classical
  change (∑ q:In l s, ((if q.1.val=u.1.val ∧ q.2.val=u.2.val then 1 else 0)+
    (if q.1.val=u.1.val+1 ∧ u.2.val=q.2.val+1 then 1 else 0))*x q)=_
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  rw [select_sum]
  by_cases hj:u.2.val=0
  · rw [if_pos hj]
    congr 1
    apply Finset.sum_eq_zero
    intro q _
    have hn:u.2.val ≠ q.2.val+1:= by omega
    simp [hn]
  · rw [if_neg hj]
    congr 1
    calc
      _ = ∑ q:In l s, if q.1.val=u.1.val+1 ∧ q.2.val=u.2.val-1 then x q else 0:= by
        apply Finset.sum_congr rfl
        intro q _
        have he:(u.2.val=q.2.val+1) ↔ (q.2.val=u.2.val-1):= by omega
        simp only [he]
      _ = _:= select_sum l s _ _ x
theorem kernel_iff (l s:ℕ) (x:In l s→ℂ) :
    (pair l s).mulVec x=0 ↔ PairKernel l s (pad l s x):= by
  constructor
  · intro h i hi j hj
    have H:= congrFun h (⟨i,hi⟩,⟨j,by omega⟩)
    rw [action] at H
    exact H
  · intro h
    funext u
    rw [action]
    exact h u.1.val u.1.isLt u.2.val (by have H:= u.2.isLt; omega)
theorem actual_kernel_parameters (l s:ℕ) (x:In l s→ℂ)
    (h:(pair l s).mulVec x=0) :
    ∃ z:Fin (s-l)→ℂ, ∀ i j, pad l s x i j=lift l s z i j:= by
  obtain ⟨z,hz⟩:= exists_lift (pad_supported l s x) ((kernel_iff l s x).mp h)
  refine ⟨z,?_⟩
  intro i j
  exact (congrFun (congrFun hz i) j).symm
end ResearchVerification.Friedland.RectH2.CanonicalMatrix
end
section
namespace ResearchVerification.Friedland.RectH2.PathDimensions
open Module CanonicalMatrix PathPencil
def finiteLift (l s:ℕ) (z:Fin (s-l)→ℂ):In l s→ℂ :=
  fun q => lift l s z q.1.val q.2.val
theorem pad_finiteLift (l s:ℕ) (z:Fin (s-l)→ℂ) :
    pad l s (finiteLift l s z)=lift l s z:= by
  funext i j
  by_cases hi:i < l+1
  · by_cases hj:j < s
    · simp [pad,finiteLift,hi,hj]
    · have H:= lift_supported l s z i j (Or.inr (le_of_not_gt hj))
      simp [pad,hi,hj,H]
  · have H:= lift_supported l s z i j (Or.inl (by omega))
    simp [pad,hi,H]
theorem finiteLift_kernel (l s:ℕ) (z:Fin (s-l)→ℂ) :
    (pair l s).mulVec (finiteLift l s z)=0:= by
  apply (CanonicalMatrix.kernel_iff l s _).mpr
  rw [pad_finiteLift]
  exact lift_kernel l s z
noncomputable def toKernel (l s:ℕ) :
    (Fin (s-l)→ℂ) →ₗ[ℂ] LinearMap.ker (pair l s).mulVecLin where
  toFun z:= ⟨finiteLift l s z,LinearMap.mem_ker.mpr (finiteLift_kernel l s z)⟩
  map_add' z w:= by
    apply Subtype.ext
    funext q
    change lift l s (z+w) q.1.val q.2.val =
      lift l s z q.1.val q.2.val+lift l s w q.1.val q.2.val
    unfold lift paddedParameter
    by_cases hi:q.1.val ≤ l
    · by_cases hj:l ≤ q.1.val+q.2.val ∧ q.1.val+q.2.val < s
      · simp [hi,hj,mul_add]
      · simp [hi,hj]
    · simp [hi]
  map_smul' c z:= by
    apply Subtype.ext
    funext q
    change lift l s (c • z) q.1.val q.2.val =
      c*lift l s z q.1.val q.2.val
    unfold lift paddedParameter
    by_cases hi:q.1.val ≤ l
    · by_cases hj:l ≤ q.1.val+q.2.val ∧ q.1.val+q.2.val < s
      · simp [hi,hj]; ring
      · simp [hi,hj]
    · simp [hi]
theorem toKernel_bijective (l s:ℕ) :
    Function.Bijective (toKernel l s):= by
  constructor
  · intro z w h
    have hf:finiteLift l s z=finiteLift l s w:= congrArg Subtype.val h
    have hp:= congrArg (pad l s) hf
    simp only [pad_finiteLift] at hp
    exact lift_injective l s hp
  · intro x
    have hk:(pair l s).mulVec x.val=0:= LinearMap.mem_ker.mp x.property
    obtain ⟨z,hz⟩:= exists_lift (pad_supported l s x.val)
      ((CanonicalMatrix.kernel_iff l s x.val).mp hk)
    refine ⟨z,Subtype.ext ?_⟩
    funext q
    change lift l s z q.1.val q.2.val=x.val q
    rw [hz,pad_at]
noncomputable def finiteKernelEquiv (l s:ℕ) :
    (Fin (s-l)→ℂ) ≃ₗ[ℂ] LinearMap.ker (pair l s).mulVecLin :=
  LinearEquiv.ofBijective (toKernel l s) (toKernel_bijective l s)
theorem kernel_dimension (l s:ℕ) :
    finrank ℂ (LinearMap.ker (pair l s).mulVecLin)=s-l:= by
  rw [← (finiteKernelEquiv l s).finrank_eq]
  simp [Module.finrank_fintype_fun_eq_card]
section SecondaryCoordinates
open scoped BigOperators
end SecondaryCoordinates
end ResearchVerification.Friedland.RectH2.PathDimensions
end
section
namespace ResearchVerification.Friedland.RectH2.ActualPathBlocks
open Matrix WeightedMoments
open scoped BigOperators
variable {I J K G H N O:Type}
def selector [DecidableEq I] (f:J→I):Matrix I J ℂ :=
  fun i j => if i=f j then 1 else 0
theorem right_select [Fintype J] [DecidableEq J]
    (M:Matrix I J ℂ) (f:K→J) (i:I) (k:K) :
    (M*selector f) i k=M i (f k):= by
  rw [Matrix.mul_apply,Finset.sum_eq_single (f k)]
  · simp [selector]
  · intro j _ hj
    simp [selector,hj]
  · simp
theorem left_select [Fintype J] [DecidableEq I]
    (M:Matrix J K ℂ) (f:J→I) (hf:Function.Injective f)
    (j:J) (k:K) :
    (selector f*M) (f j) k=M j k:= by
  classical
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [selector]
  · intro j' _ hj
    have hn:f j ≠ f j':= fun he => hj (hf he).symm
    simp [selector,hn]
  · simp
theorem left_outside [Fintype J] [DecidableEq I]
    (M:Matrix J K ℂ) (f:J→I) (i:I)
    (hi:∀ j, i≠f j) (k:K) :
    (selector f*M) i k=0:= by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp [selector,hi j]
theorem low_injective (s:G→ℕ):Function.Injective (low s):= by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  have hg:g=h:= congrArg Sigma.fst he
  subst h
  have hn:a.val=b.val:= congrArg (fun q:Output s => q.2.val) he
  have hab:a=b:= Fin.ext hn
  subst b
  rfl
theorem high_injective (s:G→ℕ):Function.Injective (high s):= by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  have hg:g=h:= congrArg Sigma.fst he
  subst h
  have hn:a.val+1=b.val+1:= congrArg (fun q:Output s => q.2.val) he
  have hab:a=b:= Fin.ext (by omega)
  subst b
  rfl
def block (s:G→ℕ) (t:H→ℕ)
    (X:Matrix (Input s) (Output t) ℂ) (g:G) (h:H) :
    CanonicalMatrix.In (t h) (s g)→ℂ :=
  fun q => X ⟨g,q.2⟩ ⟨h,q.1⟩
section Blocks
variable [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
noncomputable def paired (s:G→ℕ) (t:H→ℕ)
    (X:Matrix (Input s) (Output t) ℂ) :
    Matrix (Output s) (Input t) ℂ :=
  selector (low s)*X*selector (low t)+
    selector (high s)*X*selector (high t)
theorem low_product (s:G→ℕ) (t:H→ℕ)
    (X:Matrix (Input s) (Output t) ℂ) (g:G) (h:H)
    (a:Fin (s g+1)) (b:Fin (t h)) :
    (selector (low s)*X*selector (low t)) ⟨g,a⟩ ⟨h,b⟩ =
      CanonicalMatrix.pad (t h) (s g) (block s t X g h) b.val a.val:= by
  rw [right_select]
  have hb:b.val<t h+1:= by have H:= b.isLt; omega
  by_cases ha:a.val<s g
  · let i:Input s:= ⟨g,⟨a.val,ha⟩⟩
    have hi:low s i=⟨g,a⟩:= rfl
    rw [← hi,left_select X (low s) (low_injective s)]
    simp [CanonicalMatrix.pad,hb,ha,block,i,low]
  · have hn:∀ i:Input s, (⟨g,a⟩:Output s)≠low s i:= by
      rintro ⟨g',a'⟩ he
      have hg:g=g':= congrArg Sigma.fst he
      subst g'
      have hv:a.val=a'.val:= congrArg (fun q:Output s => q.2.val) he
      have H:= a'.isLt
      omega
    rw [left_outside X (low s) ⟨g,a⟩ hn]
    simp [CanonicalMatrix.pad,hb,ha]
theorem high_product (s:G→ℕ) (t:H→ℕ)
    (X:Matrix (Input s) (Output t) ℂ) (g:G) (h:H)
    (a:Fin (s g+1)) (b:Fin (t h)) :
    (selector (high s)*X*selector (high t)) ⟨g,a⟩ ⟨h,b⟩ =
      if a.val=0 then 0 else
        CanonicalMatrix.pad (t h) (s g) (block s t X g h) (b.val+1) (a.val-1):= by
  rw [right_select]
  by_cases ha:a.val=0
  · have hn:∀ i:Input s, (⟨g,a⟩:Output s)≠high s i:= by
      intro i he
      have hv:a.val=i.2.val+1:= congrArg (fun q:Output s => q.2.val) he
      omega
    rw [left_outside X (high s) ⟨g,a⟩ hn,if_pos ha]
  · have haj:a.val-1<s g:= by have H:= a.isLt; omega
    have hb:b.val+1<t h+1:= by have H:= b.isLt; omega
    let i:Input s:= ⟨g,⟨a.val-1,haj⟩⟩
    have hi:high s i=⟨g,a⟩:= by
      have he:(⟨a.val-1+1,by have H:= a.isLt; omega⟩:Fin (s g+1))=a :=
        Fin.ext (by change a.val-1+1=a.val; omega)
      change (⟨g,⟨a.val-1+1,by have H:= a.isLt; omega⟩⟩:Output s)=⟨g,a⟩
      rw [he]
    rw [← hi,left_select X (high s) (high_injective s),if_neg ha]
    simp [CanonicalMatrix.pad,hb,haj,block,i,high]
theorem block_action (s:G→ℕ) (t:H→ℕ)
    (X:Matrix (Input s) (Output t) ℂ) (g:G) (h:H)
    (a:Fin (s g+1)) (b:Fin (t h)) :
    paired s t X ⟨g,a⟩ ⟨h,b⟩ =
      (CanonicalMatrix.pair (t h) (s g)).mulVec (block s t X g h) (b,a):= by
  rw [paired,Matrix.add_apply,low_product,high_product,CanonicalMatrix.action]
theorem paired_zero_iff (s:G→ℕ) (t:H→ℕ)
    (X:Matrix (Input s) (Output t) ℂ) :
    paired s t X=0 ↔
      ∀ g h, (CanonicalMatrix.pair (t h) (s g)).mulVec (block s t X g h)=0:= by
  constructor
  · intro he g h
    funext q
    rcases q with ⟨b,a⟩
    rw [← block_action s t X g h a b,he]
    rfl
  · intro he
    ext o i
    rcases o with ⟨g,a⟩
    rcases i with ⟨h,b⟩
    rw [block_action,he g h]
    rfl
theorem actual_kernel_parameters (s:G→ℕ) (t:H→ℕ)
    (X:Matrix (Input s) (Output t) ℂ) (hX:paired s t X=0) :
    ∀ g h, ∃ z:Fin (s g-t h)→ℂ, ∀ i j,
      CanonicalMatrix.pad (t h) (s g) (block s t X g h) i j =
        PathPencil.lift (t h) (s g) z i j:= by
  intro g h
  exact CanonicalMatrix.actual_kernel_parameters (t h) (s g) _
    ((paired_zero_iff s t X).mp hX g h)
end Blocks
section Actual
variable [Fintype G] [Fintype H] [Fintype N] [Fintype O]
variable [DecidableEq G] [DecidableEq H] [DecidableEq N] [DecidableEq O]
theorem actual_projected_paired
    (s:G→ℕ) (t:H→ℕ)
    (x:N→ℂ) (y:O→ℂ) (alpha:N→G→ℂ) (beta:O→H→ℂ)
    (V:Matrix (Index s 1) N ℂ) (W:Matrix (Index t 0) O ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (hW:W*evaluation t 0 y beta=1)
    (hx:∀ n, x n≠0) (hy:∀ n, y n≠0)
    (X:Matrix (Input s) (Output t) ℂ) :
    projection s 1 V *
      LaurentProjection.laurentWeight x y
        (columns s 1 x alpha*X*projection t 0 W) *
      columns t 0 y beta = paired s t X:= by
  rw [LaurentProjection.two_surviving_terms
    (projection s 1 V) (columns s 1 x alpha) X
    (projection t 0 W) (columns t 0 y beta) x y
    (moment_zero s 1 x alpha V hV) (moment_one s 1 x alpha V hV)
    (moment_zero t 0 y beta W hW) (moment_one t 0 y beta W hW)]
  rw [moment_two s 1 x alpha V hV,moment_two t 0 y beta W hW,
    moment_inverse s 1 x alpha V hV hx,moment_inverse t 0 y beta W hW hy]
  change selector (high s)*X*selector (high t)+
    selector (low s)*X*selector (low t)=_
  exact add_comm _ _
end Actual
end ResearchVerification.Friedland.RectH2.ActualPathBlocks
end
section
namespace ResearchVerification.Friedland.RectH2.ActualNormalProjection
open LoewnerNormal Matrix
open scoped BigOperators
variable {R O J K U V:Type}
variable [Fintype J] [Fintype K]
noncomputable def slices (owner:O→R)
    (y:R→J→ℂ) (z:R→K→ℂ)
    (F:Fin 3 × J × K→ℂ) (i:Fin 3):Matrix R O ℂ :=
  fun a b => slice y z F a (owner b) i
theorem slice_factorization (owner:O→R)
    (y:R→J→ℂ) (z:R→K→ℂ)
    (F:Fin 3 × J × K→ℂ) (i:Fin 3) :
    slices owner y z F i =
      Matrix.of (fun a:R => fun j:J => y a j) *
        Matrix.of (fun j:J => fun k:K => F (i,j,k)) *
        Matrix.of (fun k:K => fun b:O => z (owner b) k):= by
  ext a b
  change (∑ j:J, ∑ k:K, (y a j*z (owner b) k)*F (i,j,k))=_
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.of_apply]
  ring
noncomputable def dividedWeight (owner:O→R)
    (t w:R→ℂ) (M:Matrix R O ℂ):Matrix R O ℂ :=
  fun a b => ((w a-w (owner b))/(t a-t (owner b)))*M a b
section Actual
variable [Fintype R] [Fintype O] [DecidableEq R] [DecidableEq O]
variable [DecidableEq J] [DecidableEq K]
theorem actual_identity (own:R→Bool) (owner:O→R)
    (hown:∀ b, own (owner b)=true)
    (t w:R→ℂ) (ht:Function.Injective t) (eps:ℂ)
    (y:R→J→ℂ) (z:R→K→ℂ)
    (F:Fin 3 × J × K→ℂ)
    (hF:(PartialTangent.matrix own
      (conic t (fun a => t a^2+eps*w a)) y z).transpose.mulVec F=0) :
    slices owner y z F 1 +
      diagonal t * slices owner y z F 2 +
      slices owner y z F 2 * diagonal (t ∘ owner) +
      eps • dividedWeight owner t w (slices owner y z F 2)=0:= by
  have h:= (conormal_iff own (conic t (fun a => t a^2+eps*w a)) y z F).mp hF
  ext a b
  simp only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul,Function.comp_apply,dividedWeight,slices,Matrix.zero_apply]
  by_cases hab:t a=t (owner b)
  · have he:a=owner b:= ht hab
    subst a
    have h1:= h.1 (owner b) (hown b) 1
    have h2:= h.1 (owner b) (hown b) 2
    rw [slice_diagonal,slice_diagonal,h1,h2]
    simp
  · have hL:= conic_left t (fun a => t a^2+eps*w a)
      y z F a (owner b) (h.2.2 a)
    have hR:= conic_right t (fun a => t a^2+eps*w a)
      y z F a (owner b) (h.2.1 (owner b) (hown b))
    have hm:= loewner_offdiag (t a) (t (owner b))
      (t a^2+eps*w a) (t (owner b)^2+eps*w (owner b))
      (slice y z F a (owner b) 0)
      (slice y z F a (owner b) 1)
      (slice y z F a (owner b) 2) hab hL hR
    rw [conic_divided_diff (t a) (t (owner b)) eps (w a) (w (owner b)) hab] at hm
    rw [hm]
    ring
end Actual
section Projection
variable [Fintype R] [Fintype O] [DecidableEq R] [DecidableEq O]
theorem projected_equation (P:Matrix U R ℂ) (Q:Matrix O V ℂ)
    (M M1 W:Matrix R O ℂ) (x:R→ℂ) (y:O→ℂ)
    (eps:ℂ) (heps:eps ≠ 0)
    (hP:P*M=0) (hQ:M*Q=0) (hP1:P*M1=0)
    (h:M1+diagonal x*M+M*diagonal y+eps • W=0) :
    P*W*Q=0:= by
  have hL:P*(diagonal x*M)*Q=0:= by
    rw [← Matrix.mul_assoc P (diagonal x) M,
      Matrix.mul_assoc (P*diagonal x) M Q,hQ,Matrix.mul_zero]
  have hR:P*(M*diagonal y)*Q=0:= by
    rw [← Matrix.mul_assoc P M (diagonal y),hP,Matrix.zero_mul,Matrix.zero_mul]
  have h0:P*M1*Q=0:= by rw [hP1,Matrix.zero_mul]
  have H:= congrArg (fun A:Matrix R O ℂ => P*A*Q) h
  change P*(M1+diagonal x*M+M*diagonal y+eps • W)*Q=P*0*Q at H
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_zero,Matrix.zero_mul,hL,hR,h0,zero_add] at H
  ext i j
  have hj:eps*(P*W*Q) i j=0:= congrFun (congrFun H i) j
  exact (mul_eq_zero.mp hj).resolve_left heps
theorem base_moments (P:Matrix U R ℂ) (Q:Matrix O V ℂ)
    (M M1:Matrix R O ℂ) (x:R→ℂ) (y:O→ℂ)
    (hP:P*M=0) (hQ:M*Q=0) (hP1:P*M1=0) (hQ1:M1*Q=0)
    (h:M1+diagonal x*M+M*diagonal y=0) :
    P*diagonal x*M=0 ∧ M*diagonal y*Q=0:= by
  constructor
  · have H:= congrArg (fun A:Matrix R O ℂ => P*A) h
    change P*(M1+diagonal x*M+M*diagonal y)=P*0 at H
    rw [Matrix.mul_add,Matrix.mul_add,hP1,← Matrix.mul_assoc P (diagonal x) M,
      ← Matrix.mul_assoc P M (diagonal y),hP,Matrix.zero_mul,Matrix.mul_zero,
      zero_add,add_zero] at H
    exact H
  · have H:= congrArg (fun A:Matrix R O ℂ => A*Q) h
    change (M1+diagonal x*M+M*diagonal y)*Q=0*Q at H
    rw [Matrix.add_mul,Matrix.add_mul,hQ1,Matrix.mul_assoc (diagonal x) M Q,
      hQ,Matrix.mul_zero,Matrix.zero_mul,zero_add,zero_add] at H
    exact H
end Projection
end ResearchVerification.Friedland.RectH2.ActualNormalProjection
end
section
namespace ResearchVerification.Friedland.GroupedCollisionGlue
open scoped BigOperators
variable {K I J C R:Type*} [Field K]
variable [Fintype I] [Fintype J] [Fintype C]
variable [Fintype R] [DecidableEq I] [DecidableEq J] [DecidableEq C]
end ResearchVerification.Friedland.GroupedCollisionGlue
end
section
namespace ResearchVerification.Friedland.CommonBorderGlue
open MvPolynomial
open scoped BigOperators
variable {I J U V P:Type} [Fintype I] [Fintype J]
  [Fintype U] [Fintype V]
theorem surjectivity_polynomial [DecidableEq I]
    (M:Matrix I U (MvPolynomial P ℂ)) (x₀:P→ℂ)
    (h₀:Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q:MvPolynomial P ℂ, Q ≠ 0 ∧ ∀ x:P→ℂ,
      eval x Q ≠ 0→Function.Surjective (M.map (eval x)).mulVec:= by
  obtain ⟨B, hB⟩:= Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D:= M * B.map (C:ℂ →+* MvPolynomial P ℂ)
  have specialize (x:P→ℂ):eval x D.det = (M.map (eval x) * B).det:= by
    have hconst:(B.map (C:ℂ →+* MvPolynomial P ℂ)).map (eval x) = B:= by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue:eval x₀ D.det = 1:= by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod:Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩:= hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz
theorem common_specialization [DecidableEq I] [DecidableEq J]
    (A:Matrix I U (MvPolynomial P ℂ)) (B:Matrix J V (MvPolynomial P ℂ))
    (ha:∃ x:P→ℂ, Function.Surjective (A.map (eval x)).mulVec)
    (hb:∃ x:P→ℂ, Function.Surjective (B.map (eval x)).mulVec) :
    ∃ x:P→ℂ, Function.Surjective (A.map (eval x)).mulVec ∧
      Function.Surjective (B.map (eval x)).mulVec:= by
  obtain ⟨x, hx⟩:= ha
  obtain ⟨y, hy⟩:= hb
  obtain ⟨Q, hQ, hqa⟩:= surjectivity_polynomial A x hx
  obtain ⟨S, hS, hsb⟩:= surjectivity_polynomial B y hy
  have h:∃ z:P→ℂ, eval z Q ≠ 0 ∧ eval z S ≠ 0:= by
    by_contra! hn
    apply (mul_ne_zero hQ hS)
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    by_cases hz:eval z Q = 0
    · exact mul_eq_zero.mpr (Or.inl hz)
    · exact mul_eq_zero.mpr (Or.inr (hn z hz))
  obtain ⟨z, hz, hz'⟩:= h
  exact ⟨z, hqa z hz, hsb z hz'⟩
section Linear
variable {K:Type*} [Field K]
end Linear
end ResearchVerification.Friedland.CommonBorderGlue
end
section
namespace ResearchVerification.Friedland.RectH2.FiniteDeformation
open MvPolynomial Module
open scoped BigOperators
variable {I J K L:Type}
theorem transpose_surjective [Fintype I] [Fintype J]
    (M:Matrix I J ℂ) (h:Function.Injective M.mulVec) :
    Function.Surjective M.transpose.mulVec:= by
  classical
  have hk:LinearMap.ker M.mulVecLin = ⊥:= LinearMap.ker_eq_bot.mpr h
  have hr:= M.mulVecLin.finrank_range_add_finrank_ker
  rw [hk,finrank_bot,add_zero] at hr
  change Function.Surjective M.transpose.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change M.transpose.rank = finrank ℂ (J→ℂ)
  rw [Matrix.rank_transpose]
  exact hr
theorem injective_of_transpose_surjective [Fintype I] [Fintype J]
    (M:Matrix I J ℂ) (h:Function.Surjective M.transpose.mulVec) :
    Function.Injective M.mulVec:= by
  classical
  obtain ⟨B,hB⟩:= Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  have hBM:B.transpose * M = 1:= by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
      using congrArg (fun N:Matrix J J ℂ => N.transpose) hB
  intro v w hv
  have H:= congrArg (fun y:I→ℂ => B.transpose.mulVec y) hv
  simpa only [Matrix.mulVec_mulVec,hBM,Matrix.one_mulVec] using H
theorem nonzero_specialization [Fintype I] [Fintype J]
    (M:Matrix I J (MvPolynomial Unit ℂ))
    (h₀:Function.Injective (M.map (eval (fun _:Unit => 0))).mulVec) :
    ∃ t:ℂ, t ≠ 0 ∧
      Function.Injective (M.map (eval (fun _:Unit => t))).mulVec:= by
  classical
  have he (x:Unit→ℂ) :
      M.transpose.map (eval x) = (M.map (eval x)).transpose:= by
    ext i j
    rfl
  have hs:Function.Surjective
      (M.transpose.map (eval (fun _:Unit => 0))).mulVec:= by
    rw [he]
    exact transpose_surjective _ h₀
  obtain ⟨Q,hQ,hq⟩:= CommonBorderGlue.surjectivity_polynomial
    M.transpose (fun _:Unit => 0) hs
  have hX:(X ():MvPolynomial Unit ℂ) ≠ 0:= by
    intro hz
    have H:= congrArg (eval (fun _:Unit => (1:ℂ))) hz
    simp at H
  have hn:∃ x:Unit→ℂ, eval x (Q * X ()) ≠ 0:= by
    by_contra! h
    apply mul_ne_zero hQ hX
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩:= hn
  rw [map_mul,eval_X] at hx
  have hqx:eval x Q ≠ 0:= by
    intro hz
    exact hx (by rw [hz,zero_mul])
  have ht:x () ≠ 0:= by
    intro hz
    exact hx (by rw [hz,mul_zero])
  have hfun:(fun _:Unit => x ()) = x:= by
    funext u
    cases u
    rfl
  refine ⟨x (),ht,?_⟩
  rw [hfun]
  apply injective_of_transpose_surjective
  rw [← he]
  exact hq x hqx
def stack {S:Type} (A:Matrix I J S) (B:Matrix K J S) :
    Matrix (I ⊕ K) J S :=
  fun i j => i.elim (fun a => A a j) (fun b => B b j)
theorem stack_zero [Fintype J] (A:Matrix I J ℂ) (B:Matrix K J ℂ)
    (v:J→ℂ) :
    (stack A B).mulVec v = 0 ↔ A.mulVec v = 0 ∧ B.mulVec v = 0:= by
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (.inl i)),
      funext (fun k => congrFun h (.inr k))⟩
  · rintro ⟨ha,hb⟩
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr k => exact congrFun hb k
theorem eval_stack (A:Matrix I J (MvPolynomial Unit ℂ))
    (B:Matrix K J (MvPolynomial Unit ℂ)) (x:Unit→ℂ) :
    (stack A B).map (eval x) = stack (A.map (eval x)) (B.map (eval x)):= by
  ext i j
  cases i <;> rfl
theorem injective_of_zero [Fintype J] (A:Matrix I J ℂ)
    (h:∀ v:J→ℂ, A.mulVec v = 0→v = 0) :
    Function.Injective A.mulVec:= by
  change Function.Injective A.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  rw [h v (LinearMap.mem_ker.mp hv)]
  exact Submodule.zero_mem _
theorem finite_lift [Fintype I] [Fintype J] [Fintype K]
    (A:Matrix I J (MvPolynomial Unit ℂ))
    (B:Matrix K J (MvPolynomial Unit ℂ))
    (h₀:∀ v:J→ℂ,
      (A.map (eval (fun _:Unit => 0))).mulVec v = 0 →
      (B.map (eval (fun _:Unit => 0))).mulVec v = 0→v = 0)
    (himp:∀ t:ℂ, t ≠ 0→∀ v:J→ℂ,
      (A.map (eval (fun _:Unit => t))).mulVec v = 0 →
      (B.map (eval (fun _:Unit => t))).mulVec v = 0) :
    ∃ t:ℂ, t ≠ 0 ∧
      Function.Injective (A.map (eval (fun _:Unit => t))).mulVec:= by
  have hstack:Function.Injective
      ((stack A B).map (eval (fun _:Unit => 0))).mulVec:= by
    apply injective_of_zero
    intro v hv
    rw [eval_stack] at hv
    obtain ⟨ha,hb⟩:= (stack_zero _ _ v).mp hv
    exact h₀ v ha hb
  obtain ⟨t,ht,hs⟩:= nonzero_specialization (stack A B) hstack
  refine ⟨t,ht,injective_of_zero _ ?_⟩
  intro v hv
  have hb:= himp t ht v hv
  have hz:((stack A B).map (eval (fun _:Unit => t))).mulVec v = 0:= by
    rw [eval_stack]
    exact (stack_zero _ _ v).mpr ⟨hv,hb⟩
  exact hs (hz.trans (Matrix.mulVec_zero _).symm)
theorem projected_kernel [Fintype I] [Fintype J]
    (A B:Matrix I J ℂ) (C₀:Matrix K I ℂ)
    (hCA:C₀ * A = 0) {t:ℂ} (ht:t ≠ 0)
    (v:J→ℂ) (hv:(A+t • B).mulVec v = 0) :
    (C₀*B).mulVec v = 0:= by
  have H:= congrArg (fun w:I→ℂ => C₀.mulVec w) hv
  rw [Matrix.mulVec_mulVec,Matrix.mul_add,Matrix.mul_smul,hCA,zero_add,
      Matrix.smul_mulVec,Matrix.mulVec_zero] at H
  funext k
  have Hk:t * (C₀*B).mulVec v k = 0:= congrFun H k
  exact (mul_eq_zero.mp Hk).resolve_left ht
noncomputable def pencil (A B:Matrix I J ℂ):Matrix I J (MvPolynomial Unit ℂ) :=
  fun i j => C (A i j) + X () * C (B i j)
theorem eval_pencil (A B:Matrix I J ℂ) (t:ℂ) :
    (pencil A B).map (eval (fun _:Unit => t)) = A+t • B:= by
  ext i j
  simp [pencil,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
theorem projected_pencil_lift [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A B:Matrix I J ℂ) (C₀:Matrix K I ℂ) (D:Matrix L J ℂ)
    (hCA:C₀*A=0)
    (hbase:∀ v:J→ℂ, A.mulVec v=0 →
      (C₀*B).mulVec v=0→D.mulVec v=0→v=0) :
    ∃ t:ℂ, t ≠ 0 ∧ Function.Injective (stack (A+t • B) D).mulVec:= by
  let P:= stack (pencil A B) (D.map (C:ℂ →+* MvPolynomial Unit ℂ))
  let Q:= (C₀*B).map (C:ℂ →+* MvPolynomial Unit ℂ)
  have hP (t:ℂ) :
      P.map (eval (fun _:Unit => t)) = stack (A+t • B) D:= by
    dsimp only [P]
    rw [eval_stack,eval_pencil]
    congr 1
    ext i j
    simp [Matrix.map_apply]
  have hQ (t:ℂ):Q.map (eval (fun _:Unit => t)) = C₀*B:= by
    ext i j
    change eval (fun _:Unit => t) (C ((C₀*B) i j)) = _
    exact eval_C _
  have h₀:∀ v:J→ℂ,
      (P.map (eval (fun _:Unit => 0))).mulVec v = 0 →
      (Q.map (eval (fun _:Unit => 0))).mulVec v = 0→v = 0:= by
    intro v hp hq
    rw [hP,zero_smul,add_zero] at hp
    rw [hQ] at hq
    obtain ⟨ha,hd⟩:= (stack_zero _ _ v).mp hp
    exact hbase v ha hq hd
  have himp:∀ t:ℂ, t ≠ 0→∀ v:J→ℂ,
      (P.map (eval (fun _:Unit => t))).mulVec v = 0 →
      (Q.map (eval (fun _:Unit => t))).mulVec v = 0:= by
    intro t ht v hv
    rw [hP] at hv
    rw [hQ]
    exact projected_kernel A B C₀ hCA ht v ((stack_zero _ _ v).mp hv).1
  obtain ⟨t,ht,hs⟩:= finite_lift P Q h₀ himp
  rw [hP] at hs
  exact ⟨t,ht,hs⟩
end ResearchVerification.Friedland.RectH2.FiniteDeformation
end
section
namespace ResearchVerification.Friedland.RectH2.EvaluationChart
open Matrix WeightedMoments
open scoped BigOperators
variable {G N:Type} [Fintype G] [Fintype N] [DecidableEq G]
noncomputable def supportWeights (s:G→ℕ) (extra:ℕ)
    (e:N ≃ Index s extra):N→G→ℂ :=
  fun n g => if (e n).1=g then 1 else 0
omit [Fintype N] in
theorem support_injective (s:G→ℕ) (extra:ℕ)
    (e:N ≃ Index s extra) (x:N→ℂ)
    (hx:Function.Injective x) (hnz:∀ n, x n ≠ 0) :
    Function.Injective
      (evaluation s extra x (supportWeights s extra e)).mulVec:= by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  funext q
  rcases q with ⟨g,j⟩
  let node:Fin (3*s g+1+extra)→ℂ:= fun a => x (e.symm ⟨g,a⟩)
  let coeff:Fin (3*s g+1+extra)→ℂ:= fun b => v ⟨g,b⟩
  have hi:Function.Injective node:= by
    intro a b hab
    have hh:(⟨g,a⟩:Index s extra)=⟨g,b⟩ :=
      e.symm.injective (hx hab)
    exact Fin.ext (congrArg (fun u:Index s extra => u.2.val) hh)
  have he (a:Fin (3*s g+1+extra)) :
      (∑ b:Fin (3*s g+1+extra), node a ^ b.val * coeff b)=0:= by
    let n:= e.symm (⟨g,a⟩:Index s extra)
    have hn:(e n).1=g:= by simp [n]
    have H:= congrFun hv n
    change (∑ u:Index s extra,
      evaluation s extra x (supportWeights s extra e) n u * v u)=0 at H
    rw [Fintype.sum_sigma] at H
    have hsum :
        (∑ h:G, ∑ b:Fin (3*s h+1+extra),
          evaluation s extra x (supportWeights s extra e) n ⟨h,b⟩ * v ⟨h,b⟩) =
        ∑ b:Fin (3*s g+1+extra),
          evaluation s extra x (supportWeights s extra e) n ⟨g,b⟩ * v ⟨g,b⟩:= by
      apply Finset.sum_eq_single g
      · intro h _ hh
        simp [evaluation,supportWeights,hn,Ne.symm hh]
      · simp
    rw [hsum] at H
    have heval (b:Fin (3*s g+1+extra)) :
        evaluation s extra x (supportWeights s extra e) n ⟨g,b⟩ =
          (x n)⁻¹ * (x n)^b.val:= by
      change (if (e n).1=g then (1:ℂ) else 0) * (x n)⁻¹ * (x n)^b.val = _
      rw [if_pos hn,one_mul]
    simp_rw [heval,mul_assoc] at H
    rw [← Finset.mul_sum] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hnz n))
  have hz:coeff=0:= Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hi he
  exact congrFun hz j
theorem support_left_inverse (s:G→ℕ) (extra:ℕ)
    (e:N ≃ Index s extra) (x:N→ℂ)
    (hx:Function.Injective x) (hnz:∀ n, x n ≠ 0) :
    ∃ V:Matrix (Index s extra) N ℂ,
      V * evaluation s extra x (supportWeights s extra e) = 1:= by
  classical
  let E:= evaluation s extra x (supportWeights s extra e)
  have hs:Function.Surjective E.transpose.mulVec :=
    FiniteDeformation.transpose_surjective E (support_injective s extra e x hx hnz)
  obtain ⟨B,hB⟩:= Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  refine ⟨B.transpose,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
    using congrArg (fun A:Matrix (Index s extra) (Index s extra) ℂ => A.transpose) hB
end ResearchVerification.Friedland.RectH2.EvaluationChart
end
section
namespace ResearchVerification.Friedland.RectH2.RightStackedRank
open Matrix Module WeightedMoments
open scoped BigOperators
variable {G N:Type}
def pairIndex (s:G→ℕ):Input s ⊕ Input s→Index s 0 :=
  Sum.elim (colIndex s 0) (oneIndex s 0)
theorem pair_injective (s:G→ℕ):Function.Injective (pairIndex s):= by
  rintro (a|a) (b|b) h
  · congr 1
    rcases a with ⟨g,i⟩
    rcases b with ⟨h',j⟩
    have hg:g=h':= congrArg Sigma.fst h
    subst h'
    have hi:3*i.val+1=3*j.val+1 :=
      congrArg (fun q:Index s 0 => q.2.val) h
    have hj:i=j:= Fin.ext (by omega)
    subst j
    rfl
  · have hi:3*a.2.val+1=3*b.2.val+2 :=
      congrArg (fun q:Index s 0 => q.2.val) h
    omega
  · have hi:3*a.2.val+2=3*b.2.val+1 :=
      congrArg (fun q:Index s 0 => q.2.val) h
    omega
  · congr 1
    rcases a with ⟨g,i⟩
    rcases b with ⟨h',j⟩
    have hg:g=h':= congrArg Sigma.fst h
    subst h'
    have hi:3*i.val+2=3*j.val+2 :=
      congrArg (fun q:Index s 0 => q.2.val) h
    have hj:i=j:= Fin.ext (by omega)
    subst j
    rfl
theorem row_ne_pair (s:G→ℕ) (o:Output s) (i:Input s ⊕ Input s) :
    rowIndex s 0 o ≠ pairIndex s i:= by
  cases i with
  | inl i => exact row_ne_col s 0 o i
  | inr i => exact row_ne_one s 0 o i
noncomputable def pairedColumns (s:G→ℕ) (x:N→ℂ)
    (alpha:N→G→ℂ):Matrix N (Input s ⊕ Input s) ℂ :=
  (evaluation s 0 x alpha).submatrix id (pairIndex s)
noncomputable def rightStack (s:G→ℕ) (x:N→ℂ)
    (alpha:N→G→ℂ):Matrix (Input s ⊕ Input s) N ℂ :=
  (pairedColumns s x alpha).transpose
theorem stack_first (s:G→ℕ) (x:N→ℂ)
    (alpha:N→G→ℂ) (i:Input s) (n:N) :
    rightStack s x alpha (.inl i) n=columns s 0 x alpha n i:= rfl
theorem stack_second (s:G→ℕ) (x:N→ℂ)
    (alpha:N→G→ℂ) (i:Input s) (n:N) :
    rightStack s x alpha (.inr i) n=columns s 0 x alpha n i*x n:= by
  change evaluation s 0 x alpha n (oneIndex s 0 i)=
    evaluation s 0 x alpha n (colIndex s 0 i)*x n
  rw [mul_comm]
  exact (eval_one s 0 x alpha n i).symm
section Rank
variable [Fintype N] [Fintype G] [DecidableEq G]
omit [Fintype G] in
theorem selected_inverse {A:Type} [DecidableEq A]
    (s:G→ℕ) (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s 0) N ℂ) (hV:V*evaluation s 0 x alpha=1)
    (e:A→Index s 0) (he:Function.Injective e) :
    V.submatrix e id * (evaluation s 0 x alpha).submatrix id e=1:= by
  ext i j
  change (V*evaluation s 0 x alpha) (e i) (e j)=_
  rw [hV,Matrix.one_apply,Matrix.one_apply]
  simp only [he.eq_iff]
theorem stacked_full_rank (s:G→ℕ) (x:N→ℂ)
    (alpha:N→G→ℂ) (V:Matrix (Index s 0) N ℂ)
    (hV:V*evaluation s 0 x alpha=1) :
    (rightStack s x alpha).rank=2*Fintype.card (Input s):= by
  classical
  have hleft:= selected_inverse s x alpha V hV (pairIndex s) (pair_injective s)
  have hleft':V.submatrix (pairIndex s) id * pairedColumns s x alpha=1:= hleft
  have hinj:Function.Injective (pairedColumns s x alpha).mulVec:= by
    intro v w hv
    have H:= congrArg (fun y:N→ℂ => (V.submatrix (pairIndex s) id).mulVec y) hv
    simpa only [Matrix.mulVec_mulVec,hleft',Matrix.one_mulVec] using H
  unfold rightStack
  rw [Matrix.rank_transpose]
  change finrank ℂ (LinearMap.range (pairedColumns s x alpha).mulVecLin)=_
  rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
  omega
omit [Fintype G] in
theorem annihilates_basis (s:G→ℕ) (x:N→ℂ)
    (alpha:N→G→ℂ) (V:Matrix (Index s 0) N ℂ)
    (hV:V*evaluation s 0 x alpha=1) :
    rightStack s x alpha * (projection s 0 V).transpose=0:= by
  have H:projection s 0 V * pairedColumns s x alpha=0:= by
    ext o i
    change (V*evaluation s 0 x alpha) (rowIndex s 0 o) (pairIndex s i)=0
    rw [hV,Matrix.one_apply,if_neg (row_ne_pair s o i)]
  have H':= congrArg (fun M:Matrix (Output s) (Input s ⊕ Input s) ℂ => M.transpose) H
  simpa only [Matrix.transpose_mul,Matrix.transpose_zero,rightStack] using H'
theorem basis_injective (s:G→ℕ) (x:N→ℂ)
    (alpha:N→G→ℂ) (V:Matrix (Index s 0) N ℂ)
    (hV:V*evaluation s 0 x alpha=1) :
    Function.Injective (projection s 0 V).transpose.mulVec:= by
  classical
  let E:= (evaluation s 0 x alpha).submatrix id (rowIndex s 0)
  have H:projection s 0 V * E=1 :=
    selected_inverse s x alpha V hV (rowIndex s 0) (row_injective s 0)
  have H':E.transpose*(projection s 0 V).transpose=1:= by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using
      congrArg (fun M:Matrix (Output s) (Output s) ℂ => M.transpose) H
  intro v w hv
  have he:= congrArg (fun y:N→ℂ => E.transpose.mulVec y) hv
  simpa only [Matrix.mulVec_mulVec,H',Matrix.one_mulVec] using he
omit [DecidableEq G] in
theorem chart_cardinality (s:G→ℕ) :
    Fintype.card (Index s 0)=2*Fintype.card (Input s)+Fintype.card (Output s):= by
  simp only [Index,Input,Output,Fintype.card_sigma,Fintype.card_fin,add_zero]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  omega
theorem exact_right_kernel (s:G→ℕ) (x:N→ℂ)
    (alpha:N→G→ℂ) (V:Matrix (Index s 0) N ℂ)
    (e:N ≃ Index s 0) (hV:V*evaluation s 0 x alpha=1) :
    LinearMap.ker (rightStack s x alpha).mulVecLin =
      LinearMap.range (projection s 0 V).transpose.mulVecLin:= by
  classical
  let A:= (rightStack s x alpha).mulVecLin
  let B:= (projection s 0 V).transpose.mulVecLin
  have hz:LinearMap.range B ≤ LinearMap.ker A:= by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (rightStack s x alpha).mulVec ((projection s 0 V).transpose.mulVec v)=0
    rw [Matrix.mulVec_mulVec,annihilates_basis s x alpha V hV,Matrix.zero_mulVec]
  have hB:finrank ℂ (LinearMap.range B)=Fintype.card (Output s):= by
    have hi:Function.Injective B:= basis_injective s x alpha V hV
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card]
  have hA:finrank ℂ (LinearMap.range A)=2*Fintype.card (Input s) :=
    stacked_full_rank s x alpha V hV
  have H:= A.finrank_range_add_finrank_ker
  rw [hA,Module.finrank_fintype_fun_eq_card,Fintype.card_congr e,chart_cardinality s] at H
  have he:finrank ℂ (LinearMap.ker A)=finrank ℂ (LinearMap.range B):= by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hz he.symm).symm
end Rank
end ResearchVerification.Friedland.RectH2.RightStackedRank
end
section
namespace ResearchVerification.Friedland.RectH2.LeftStackedRank
open Matrix Module WeightedMoments
open scoped BigOperators
variable {G N:Type}
def lastIndex (s:G→ℕ) (g:G):Index s 1 :=
  ⟨g,⟨3*s g+1,by omega⟩⟩
def firstRow (s:G→ℕ) (g:G):Output s :=
  ⟨g,⟨0,by omega⟩⟩
theorem nodal_constant {m:ℕ} (x:Fin m→ℂ) (hx:∀ i,x i≠0) :
    (Lagrange.nodal Finset.univ x).coeff 0≠0:= by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  apply Lagrange.eval_nodal_not_at_node
  intro i _
  exact Ne.symm (hx i)
theorem nodal_reduce {m:ℕ} (x:Fin m→ℂ) (i:Fin m) :
    (∑ k:Fin m, (x i)^k.val * (-(Lagrange.nodal Finset.univ x).coeff k.val)) =
      (x i)^m:= by
  let p:= Lagrange.nodal Finset.univ x
  have hd:p.natDegree=m:= by simp [p]
  have hm:p.Monic:= Lagrange.nodal_monic
  have htop:p.coeff m=1:= by
    rw [← hd]
    exact hm
  have H:p.eval (x i)=0:= Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  rw [Polynomial.eval_eq_sum_range,hd,Finset.sum_range_succ,htop,one_mul] at H
  change (∑ k:Fin m, (x i)^k.val * (-p.coeff k.val))=(x i)^m
  simp_rw [mul_neg,mul_comm ((x i)^_)]
  rw [Finset.sum_neg_distrib,Finset.sum_fin_eq_sum_range]
  have hs:(∑ k ∈ Finset.range m, if hk:k < m then p.coeff k * x i ^ k else 0) =
      ∑ k ∈ Finset.range m, p.coeff k * x i ^ k:= by
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  rw [hs]
  linear_combination -H
section Chart
variable [Fintype G] [Fintype N] [DecidableEq G] [DecidableEq N]
omit [Fintype G] [DecidableEq N] in
theorem first_entry (s:G→ℕ) (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s 1) N ℂ) (hV:V*evaluation s 1 x alpha=1)
    (o:Output s) (j:Index s 1) :
    (projection s 1 V * evaluation s 1 x alpha) o j =
      if rowIndex s 1 o=j then 1 else 0:= by
  change (V*evaluation s 1 x alpha) (rowIndex s 1 o) j=_
  rw [hV,Matrix.one_apply]
omit [Fintype G] in
theorem second_entry (s:G→ℕ) (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s 1) N ℂ) (hV:V*evaluation s 1 x alpha=1)
    (o:Output s) (g:G) (j:Fin (3*s g+1+1))
    (hj:j.val+1<3*s g+1+1) :
    (projection s 1 V*diagonal x*evaluation s 1 x alpha) o ⟨g,j⟩ =
      if rowIndex s 1 o=⟨g,⟨j.val+1,hj⟩⟩ then 1 else 0:= by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,projection,Matrix.submatrix_apply,id_eq]
  calc
    _ = ∑ n, V (rowIndex s 1 o) n *
        evaluation s 1 x alpha n ⟨g,⟨j.val+1,hj⟩⟩:= by
      apply Finset.sum_congr rfl
      intro n _
      change V (rowIndex s 1 o) n*x n*
          (alpha n g*(x n)⁻¹*(x n)^j.val) =
        V (rowIndex s 1 o) n*
          (alpha n g*(x n)⁻¹*(x n)^(j.val+1))
      rw [pow_succ]
      ring
    _ = _:= by
      change (V*evaluation s 1 x alpha) (rowIndex s 1 o) ⟨g,⟨j.val+1,hj⟩⟩=_
      rw [hV,Matrix.one_apply]
noncomputable def nodePoly (s:G→ℕ) (e:N ≃ Index s 1)
    (x:N→ℂ) (g:G):Polynomial ℂ :=
  Lagrange.nodal Finset.univ (fun j:Fin (3*s g+1+1) => x (e.symm ⟨g,j⟩))
noncomputable def finalCoeff (s:G→ℕ) (e:N ≃ Index s 1)
    (x:N→ℂ) (g:G):Index s 1→ℂ :=
  fun j => if j.1=g then -(nodePoly s e x g).coeff j.2.val else 0
omit [Fintype N] [DecidableEq N] in
theorem actual_final_column (s:G→ℕ) (e:N ≃ Index s 1)
    (x:N→ℂ) (g:G) (_hnz:∀ n,x n≠0) :
    (evaluation s 1 x (EvaluationChart.supportWeights s 1 e)).mulVec
      (finalCoeff s e x g) =
      fun n => x n*evaluation s 1 x (EvaluationChart.supportWeights s 1 e) n (lastIndex s g):= by
  classical
  funext n
  change (∑ j:Index s 1,
    evaluation s 1 x (EvaluationChart.supportWeights s 1 e) n j*finalCoeff s e x g j)=_
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single g]
  · rcases he:e n with ⟨h,a⟩
    by_cases hh:h=g
    · subst h
      have hn:e.symm ⟨g,a⟩=n:= by
        rw [← he,Equiv.symm_apply_apply]
      have H:= nodal_reduce (fun j:Fin (3*s g+1+1) => x (e.symm ⟨g,j⟩)) a
      change (∑ k:Fin (3*s g+1+1),
        (x (e.symm ⟨g,a⟩))^k.val * (-(nodePoly s e x g).coeff k.val)) =
          (x (e.symm ⟨g,a⟩))^(3*s g+1+1) at H
      rw [hn] at H
      have Hcol (j:Fin (3*s g+1+1)) :
          evaluation s 1 x (EvaluationChart.supportWeights s 1 e) n ⟨g,j⟩ =
            (x n)⁻¹*(x n)^j.val:= by
        change (if (e n).1=g then (1:ℂ) else 0)*(x n)⁻¹*(x n)^j.val=_
        rw [he]
        simp
      have Hcoeff (j:Fin (3*s g+1+1)) :
          finalCoeff s e x g ⟨g,j⟩ = -(nodePoly s e x g).coeff j.val:= by
        change (if g=g then -(nodePoly s e x g).coeff j.val else 0)=_
        rw [if_pos rfl]
      simp_rw [Hcol,Hcoeff,mul_assoc]
      rw [← Finset.mul_sum,H]
      rw [show lastIndex s g = ⟨g,⟨3*s g+1,by omega⟩⟩ from rfl,Hcol]
      change (x n)⁻¹*(x n)^(3*s g+1+1) =
        x n*((x n)⁻¹*(x n)^(3*s g+1))
      rw [pow_succ (x n) (3*s g+1)]
      ring
    · have Hcol (j:Fin (3*s g+1+1)) :
          evaluation s 1 x (EvaluationChart.supportWeights s 1 e) n ⟨g,j⟩=0:= by
        change (if (e n).1=g then (1:ℂ) else 0)*(x n)⁻¹*(x n)^j.val=0
        rw [he]
        simp [hh]
      simp [Hcol,lastIndex]
  · intro h _ hh
    simp [finalCoeff,hh]
  · simp
theorem final_column_entry (s:G→ℕ) (e:N ≃ Index s 1)
    (x:N→ℂ) (g:G) (hnz:∀ n,x n≠0)
    (V:Matrix (Index s 1) N ℂ)
    (hV:V*evaluation s 1 x (EvaluationChart.supportWeights s 1 e)=1)
    (o:Output s) :
    (projection s 1 V*diagonal x*
      evaluation s 1 x (EvaluationChart.supportWeights s 1 e)) o (lastIndex s g) =
        finalCoeff s e x g (rowIndex s 1 o):= by
  let E:= evaluation s 1 x (EvaluationChart.supportWeights s 1 e)
  let c:= finalCoeff s e x g
  have H:= congrArg (fun v:N→ℂ => V.mulVec v) (actual_final_column s e x g hnz)
  change V.mulVec (E.mulVec c)=V.mulVec (fun n => x n*E n (lastIndex s g)) at H
  rw [Matrix.mulVec_mulVec,hV,Matrix.one_mulVec] at H
  have h:= congrFun H (rowIndex s 1 o)
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,projection,Matrix.submatrix_apply,id_eq]
  change (∑ n, V (rowIndex s 1 o) n*x n*E n (lastIndex s g))=c (rowIndex s 1 o)
  simp_rw [mul_assoc]
  exact h.symm
omit [Fintype G] [Fintype N] [DecidableEq N] in
theorem first_final_nonzero (s:G→ℕ) (e:N ≃ Index s 1)
    (x:N→ℂ) (g:G) (hnz:∀ n,x n≠0) :
    finalCoeff s e x g (rowIndex s 1 (firstRow s g))≠0:= by
  change (if g=g then -(nodePoly s e x g).coeff 0 else 0)≠0
  rw [if_pos rfl,neg_ne_zero]
  exact nodal_constant _ (fun j => hnz (e.symm ⟨g,j⟩))
noncomputable def leftStack (s:G→ℕ) (x:N→ℂ)
    (V:Matrix (Index s 1) N ℂ):Matrix (Output s ⊕ Output s) N ℂ :=
  FiniteDeformation.stack (projection s 1 V) (projection s 1 V*diagonal x)
theorem left_stack_independent (s:G→ℕ) (e:N ≃ Index s 1)
    (x:N→ℂ) (hnz:∀ n,x n≠0) (V:Matrix (Index s 1) N ℂ)
    (hV:V*evaluation s 1 x (EvaluationChart.supportWeights s 1 e)=1) :
    Function.Injective (leftStack s x V).transpose.mulVec:= by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  let alpha:= EvaluationChart.supportWeights s 1 e
  let E:= evaluation s 1 x alpha
  let P:= projection s 1 V
  have H:((leftStack s x V)*E).transpose.mulVec v=0:= by
    rw [Matrix.transpose_mul,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
  have hrow (j:Index s 1) :
      (∑ o:Output s, (P*E) o j*v (.inl o))+
      (∑ o:Output s, (P*diagonal x*E) o j*v (.inr o))=0:= by
    have Hj:= congrFun H j
    change (∑ i:Output s ⊕ Output s,
      (leftStack s x V*E) i j*v i)=0 at Hj
    rw [Fintype.sum_sum_type] at Hj
    exact Hj
  have hfirst (o:Output s):v (.inl o)=0:= by
    obtain ⟨g,a⟩:= o
    let o₀:Output s:= ⟨g,a⟩
    have hb:3*a.val+1<3*s g+1+1:= by have H:= a.isLt; omega
    have H0:= hrow (rowIndex s 1 o₀)
    change (∑ o:Output s, (P*E) o (rowIndex s 1 o₀)*v (.inl o))+
      (∑ o:Output s, (P*diagonal x*E) o ⟨g,⟨3*a.val,by omega⟩⟩*v (.inr o))=0 at H0
    have Hzero:(∑ o:Output s,
        (P*diagonal x*E) o ⟨g,⟨3*a.val,by omega⟩⟩*v (.inr o))=0:= by
      apply Finset.sum_eq_zero
      intro o _
      rw [second_entry s x alpha V hV o g ⟨3*a.val,by omega⟩ hb]
      have hne:rowIndex s 1 o ≠ ⟨g,⟨3*a.val+1,hb⟩⟩:= by
        intro h
        have hh:= congrArg (fun q:Index s 1 => q.2.val) h
        change 3*o.2.val=3*a.val+1 at hh
        omega
      rw [if_neg hne,zero_mul]
    rw [Hzero,add_zero] at H0
    have hsum:(∑ o:Output s, (P*E) o (rowIndex s 1 o₀)*v (.inl o)) =
        v (.inl o₀):= by
      rw [Finset.sum_eq_single o₀]
      · change (projection s 1 V * evaluation s 1 x alpha) o₀ (rowIndex s 1 o₀) *
          v (.inl o₀) = _
        rw [first_entry s x alpha V hV]
        simp
      · intro o _ hne
        change (projection s 1 V * evaluation s 1 x alpha) o (rowIndex s 1 o₀) *
          v (.inl o) = 0
        rw [first_entry s x alpha V hV]
        simp [(row_injective s 1).eq_iff,hne]
      · simp
    rw [hsum] at H0
    exact H0
  have hsecond (o:Output s) (ho:0<o.2.val):v (.inr o)=0:= by
    obtain ⟨g,a⟩:= o
    change 0<a.val at ho
    let o₀:Output s:= ⟨g,a⟩
    let j:Fin (3*s g+1+1):= ⟨3*a.val-1,by have H:= a.isLt; omega⟩
    have hj:j.val+1<3*s g+1+1:= by dsimp [j]; have H:= a.isLt; omega
    have hEq:(⟨g,⟨j.val+1,hj⟩⟩:Index s 1)=rowIndex s 1 o₀:= by
      congr 1
      apply Fin.ext
      change 3*a.val-1+1=3*a.val
      omega
    have H0:= hrow ⟨g,j⟩
    simp only [hfirst,mul_zero,Finset.sum_const_zero,zero_add] at H0
    have hsum:(∑ o:Output s, (P*diagonal x*E) o ⟨g,j⟩*v (.inr o)) =
        v (.inr o₀):= by
      rw [Finset.sum_eq_single o₀]
      · change (projection s 1 V * diagonal x * evaluation s 1 x alpha) o₀ ⟨g,j⟩ *
          v (.inr o₀) = _
        rw [second_entry s x alpha V hV o₀ g j hj,hEq]
        simp
      · intro o _ hne
        change (projection s 1 V * diagonal x * evaluation s 1 x alpha) o ⟨g,j⟩ *
          v (.inr o) = 0
        rw [second_entry s x alpha V hV o g j hj,hEq]
        simp [(row_injective s 1).eq_iff,hne]
      · simp
    rw [hsum] at H0
    exact H0
  have hlast (g:G):v (.inr (firstRow s g))=0:= by
    have H0:= hrow (lastIndex s g)
    simp only [hfirst,mul_zero,Finset.sum_const_zero,zero_add] at H0
    have hterm (o:Output s) :
        (P*diagonal x*E) o (lastIndex s g)*v (.inr o) =
          if o=firstRow s g then
            finalCoeff s e x g (rowIndex s 1 o)*v (.inr o) else 0:= by
      rw [final_column_entry s e x g hnz V hV]
      by_cases he:o=firstRow s g
      · rw [if_pos he]
      · rw [if_neg he]
        by_cases ho:0<o.2.val
        · rw [hsecond o ho,mul_zero]
        · have hne:o.1≠g:= by
            intro hg
            apply he
            rcases o with ⟨h,a⟩
            change h=g at hg
            subst h
            change ¬ 0<a.val at ho
            have ha:a=0:= Fin.ext (by change a.val=0; omega)
            subst a
            rfl
          change (if o.1=g then -(nodePoly s e x g).coeff (3*o.2.val) else 0)*v (.inr o)=0
          rw [if_neg hne,zero_mul]
    simp_rw [hterm] at H0
    have hzero:finalCoeff s e x g (rowIndex s 1 (firstRow s g))*
        v (.inr (firstRow s g))=0:= by simpa using H0
    exact (mul_eq_zero.mp hzero).resolve_left (first_final_nonzero s e x g hnz)
  funext i
  cases i with
  | inl o => exact hfirst o
  | inr o =>
    by_cases ho:0<o.2.val
    · exact hsecond o ho
    · rcases o with ⟨g,a⟩
      change ¬ 0<a.val at ho
      have ha:a=0:= Fin.ext (by change a.val=0; omega)
      subst a
      exact hlast g
theorem left_stack_full_rank (s:G→ℕ) (e:N ≃ Index s 1)
    (x:N→ℂ) (hnz:∀ n,x n≠0) (V:Matrix (Index s 1) N ℂ)
    (hV:V*evaluation s 1 x (EvaluationChart.supportWeights s 1 e)=1) :
    (leftStack s x V).rank=2*Fintype.card (Output s):= by
  rw [← Matrix.rank_transpose]
  change finrank ℂ (LinearMap.range (leftStack s x V).transpose.mulVecLin)=_
  rw [LinearMap.finrank_range_of_inj (left_stack_independent s e x hnz V hV),
    Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
  omega
end Chart
section BlockPreservation
variable {I J:Type} [Fintype I]
theorem lower_block_preserves_injective_transpose
    (A B:Matrix I J ℂ) (r:I→Bool) (c:J→Bool)
    (hA:Function.Injective A.transpose.mulVec)
    (hzero:∀ i j,r i ≠ c j→A i j=0)
    (hagree:∀ i j,r i=false ∨ c j=true→B i j=A i j) :
    Function.Injective B.transpose.mulVec:= by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  let w:I→ℂ:= fun i => if r i then v i else 0
  have hw:A.transpose.mulVec w=0:= by
    funext j
    change (∑ i:I,A i j*w i)=0
    have H:= congrFun hv j
    change (∑ i:I,B i j*v i)=0 at H
    cases hj:c j
    · apply Finset.sum_eq_zero
      intro i _
      cases hi:r i
      · simp [w,hi]
      · rw [hzero i j (by rw [hi,hj]; decide),zero_mul]
    · rw [← H]
      apply Finset.sum_congr rfl
      intro i _
      rw [hagree i j (Or.inr hj)]
      cases hi:r i
      · rw [hzero i j (by rw [hi,hj]; decide)]
        simp
      · simp [w,hi]
  have hw0:w=0:= hA (hw.trans (Matrix.mulVec_zero _).symm)
  have hlow (i:I) (hi:r i=true):v i=0:= by
    simpa only [w,hi,if_true,Pi.zero_apply] using congrFun hw0 i
  have ha:A.transpose.mulVec v=0:= by
    funext j
    change (∑ i:I,A i j*v i)=0
    have H:= congrFun hv j
    change (∑ i:I,B i j*v i)=0 at H
    rw [← H]
    apply Finset.sum_congr rfl
    intro i _
    cases hi:r i
    · rw [hagree i j (Or.inl hi)]
    · rw [hlow i hi,mul_zero,mul_zero]
  exact hA (ha.trans (Matrix.mulVec_zero _).symm)
theorem inverse_preserves_blocks [DecidableEq I]
    (E V:Matrix I I ℂ) (hV:V*E=1) (c:I→Bool)
    (hE:∀ i j,c i≠c j→E i j=0) :
    ∀ i j,c i≠c j→V i j=0:= by
  classical
  let D:Matrix I I ℂ:= diagonal (fun i => if c i then 1 else 0)
  have hD:D*E=E*D:= by
    ext i j
    simp only [D,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h:c i=c j
    · rw [h]
      exact mul_comm _ _
    · rw [hE i j h,mul_zero,zero_mul]
  have hEV:E*V=1:= mul_eq_one_comm.mp hV
  have hcomm:V*D=D*V:= by
    calc
      _ = (V*D)*(E*V):= by rw [hEV,Matrix.mul_one]
      _ = V*(D*E)*V:= by simp only [Matrix.mul_assoc]
      _ = V*(E*D)*V:= by rw [hD]
      _ = D*V:= by rw [← Matrix.mul_assoc V E D,hV,Matrix.one_mul]
  intro i j hij
  have H:= congrArg (fun M:Matrix I I ℂ => M i j) hcomm
  simp only [D,Matrix.diagonal_mul,Matrix.mul_diagonal] at H
  cases hi:c i <;> cases hj:c j <;> simp [hi,hj] at hij H
  all_goals first | exact H | exact H.symm
end BlockPreservation
section FreeProjection
variable [Fintype G] [DecidableEq G]
theorem free_left_stack_independent (s:G→ℕ)
    (x:Index s 1→ℂ) (hnz:∀ n,x n≠0)
    (V:Matrix (Index s 1) (Index s 1) ℂ)
    (hV:V*evaluation s 1 x
      (EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)))=1)
    (c:G→Bool) (F:Matrix (Output s) (Index s 1) ℂ)
    (hF:∀ o n,c o.1=false ∨ c n.1=true →
      F o n=if rowIndex s 1 o=n then 1 else 0) :
    Function.Injective
      (FiniteDeformation.stack (F*V) (F*V*diagonal x)).transpose.mulVec:= by
  classical
  let E:= evaluation s 1 x
    (EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)))
  have hE (i j:Index s 1) (h:c i.1≠c j.1):E i j=0:= by
    have hne:i.1≠j.1:= fun he => h (congrArg c he)
    simp [E,evaluation,EvaluationChart.supportWeights,hne]
  have hVzero (i j:Index s 1) (h:c i.1≠c j.1):V i j=0 :=
    inverse_preserves_blocks E V hV (fun n => c n.1) hE i j h
  let P:= projection s 1 V
  have hPzero (o:Output s) (n:Index s 1) (h:c o.1≠c n.1) :
      P o n=0:= hVzero (rowIndex s 1 o) n h
  have hPagree (o:Output s) (n:Index s 1)
      (h:c o.1=false ∨ c n.1=true):(F*V) o n=P o n:= by
    change (∑ k:Index s 1,F o k*V k n)=V (rowIndex s 1 o) n
    calc
      _ = ∑ k:Index s 1,(if rowIndex s 1 o=k then 1 else 0)*V k n:= by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk:c o.1=false ∨ c k.1=true
        · rw [hF o k hk]
        · have ho:c o.1≠false:= fun he => hk (Or.inl he)
          have hkt:c k.1≠true:= fun he => hk (Or.inr he)
          have hnt:c n.1=true:= h.resolve_left ho
          rw [hVzero k n (by rw [hnt]; exact hkt),mul_zero,mul_zero]
      _ = _:= by
        rw [Finset.sum_eq_single (rowIndex s 1 o)]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
  let r:Output s ⊕ Output s→Bool :=
    Sum.elim (fun o => c o.1) (fun o => c o.1)
  apply lower_block_preserves_injective_transpose
    (leftStack s x V) _ r (fun n => c n.1)
    (left_stack_independent s (Equiv.refl (Index s 1)) x hnz V hV)
  · intro i n hi
    cases i with
    | inl o =>
      exact hPzero o n hi
    | inr o =>
      change (P*diagonal x) o n=0
      rw [Matrix.mul_diagonal,hPzero o n hi,zero_mul]
  · intro i n hi
    cases i with
    | inl o =>
      exact hPagree o n hi
    | inr o =>
      change (F*V*diagonal x) o n=(P*diagonal x) o n
      rw [Matrix.mul_diagonal,Matrix.mul_diagonal,hPagree o n hi]
theorem free_left_stack_full_rank (s:G→ℕ)
    (x:Index s 1→ℂ) (hnz:∀ n,x n≠0)
    (V:Matrix (Index s 1) (Index s 1) ℂ)
    (hV:V*evaluation s 1 x
      (EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)))=1)
    (c:G→Bool) (F:Matrix (Output s) (Index s 1) ℂ)
    (hF:∀ o n,c o.1=false ∨ c n.1=true →
      F o n=if rowIndex s 1 o=n then 1 else 0) :
    (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s):= by
  rw [← Matrix.rank_transpose]
  change finrank ℂ (LinearMap.range
    (FiniteDeformation.stack (F*V) (F*V*diagonal x)).transpose.mulVecLin)=_
  rw [LinearMap.finrank_range_of_inj
    (free_left_stack_independent s x hnz V hV c F hF),
    Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
  omega
end FreeProjection
end ResearchVerification.Friedland.RectH2.LeftStackedRank
end
section
namespace ResearchVerification.Friedland.RectH2.LeftKernel
open Matrix Module WeightedMoments LeftStackedRank
open scoped BigOperators
variable {G N:Type}
theorem col_injective (s:G→ℕ) (extra:ℕ) :
    Function.Injective (colIndex s extra):= by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  have hg:g=h:= congrArg Sigma.fst he
  subst h
  have hn:3*a.val+1=3*b.val+1 :=
    congrArg (fun q:Index s extra => q.2.val) he
  have hab:a=b:= Fin.ext (by omega)
  subst b
  rfl
section
variable [Fintype N] [DecidableEq G]
theorem columns_left_inverse (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s extra) N ℂ)
    (hV:V*evaluation s extra x alpha=1) :
    V.submatrix (colIndex s extra) id * columns s extra x alpha=1:= by
  ext i j
  change (V*evaluation s extra x alpha) (colIndex s extra i) (colIndex s extra j)=_
  rw [hV,Matrix.one_apply,Matrix.one_apply]
  simp only [(col_injective s extra).eq_iff]
end
section
variable [Fintype N] [Fintype G] [DecidableEq G]
theorem columns_injective (s:G→ℕ) (extra:ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s extra) N ℂ)
    (hV:V*evaluation s extra x alpha=1) :
    Function.Injective (columns s extra x alpha).mulVec:= by
  intro v w hv
  have H:= congrArg (fun y:N→ℂ => (V.submatrix (colIndex s extra) id).mulVec y) hv
  simpa only [Matrix.mulVec_mulVec,columns_left_inverse s extra x alpha V hV,
    Matrix.one_mulVec] using H
end
section
variable [Fintype N] [DecidableEq N] [DecidableEq G]
theorem annihilates_columns (s:G→ℕ) (x:N→ℂ)
    (alpha:N→G→ℂ) (V:Matrix (Index s 1) N ℂ)
    (hV:V*evaluation s 1 x alpha=1) :
    leftStack s x V*columns s 1 x alpha=0:= by
  ext o j
  cases o with
  | inl o =>
    change (projection s 1 V*columns s 1 x alpha) o j=0
    rw [moment_zero s 1 x alpha V hV]
    rfl
  | inr o =>
    change (projection s 1 V*diagonal x*columns s 1 x alpha) o j=0
    rw [moment_one s 1 x alpha V hV]
    rfl
end
theorem left_cardinality [Fintype G] (s:G→ℕ) :
    Fintype.card (Index s 1)=2*Fintype.card (Output s)+Fintype.card (Input s):= by
  simp only [Index,Input,Output,Fintype.card_sigma,Fintype.card_fin]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  omega
section
variable [Fintype N] [Fintype G] [DecidableEq G] [DecidableEq N]
end
end ResearchVerification.Friedland.RectH2.LeftKernel
end
section
namespace ResearchVerification.Friedland.RectH2.DiagonalEvaluation
open scoped BigOperators
open Matrix
theorem parameter_sum (s t:ℕ) (z:Fin (s-t)→ℂ) (n:ℕ) :
    PathPencil.paddedParameter t s z n =
      ∑ d:Fin (s-t), if n=t+d.val then z d else 0:= by
  classical
  by_cases h:t≤n ∧ n<s
  · let d₀:Fin (s-t):= ⟨n-t,by omega⟩
    have he:n=t+d₀.val:= by dsimp [d₀]; omega
    rw [PathPencil.paddedParameter,dif_pos h]
    change z d₀ = _
    rw [Finset.sum_eq_single d₀]
    · rw [if_pos he]
    · intro d _ hd
      have hn:n≠t+d.val:= by
        intro H
        apply hd
        apply Fin.ext
        omega
      rw [if_neg hn]
    · simp
  · rw [PathPencil.paddedParameter,dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hn:n≠t+d.val:= by
      have H:= d.isLt
      omega
    rw [if_neg hn]
theorem single_antidiagonal (s t:ℕ) (x:ℂ)
    (z:Fin (s-t)→ℂ) (j:Fin (t+1)) (d:Fin (s-t)) :
    (∑ a:Fin s, x^(3*a.val) *
      ((-1:ℂ)^j.val * (if j.val+a.val=t+d.val then z d else 0))) =
        ((-1:ℂ)^j.val*x^(3*(t-j.val))) * ((x^3)^d.val*z d):= by
  classical
  have hj:j.val≤t:= by have H:= j.isLt; omega
  have hd:d.val<s-t:= d.isLt
  let a₀:Fin s:= ⟨t+d.val-j.val,by omega⟩
  have he:j.val+a₀.val=t+d.val:= by dsimp [a₀]; omega
  rw [Finset.sum_eq_single a₀]
  · rw [if_pos he]
    have hp:3*a₀.val=3*(t-j.val)+3*d.val:= by dsimp [a₀]; omega
    rw [hp,pow_add,pow_mul x 3 d.val]
    ring
  · intro a _ ha
    have hn:j.val+a.val≠t+d.val:= by
      intro H
      apply ha
      apply Fin.ext
      omega
    rw [if_neg hn,mul_zero,mul_zero]
  · simp
theorem sum_over_left (s t:ℕ) (x:ℂ) (z:Fin (s-t)→ℂ)
    (j:Fin (t+1)) :
    (∑ a:Fin s, x^(3*a.val)*PathPencil.lift t s z j.val a.val) =
      ((-1:ℂ)^j.val*x^(3*(t-j.val))) *
        (∑ d:Fin (s-t), (x^3)^d.val*z d):= by
  classical
  have hj:j.val≤t:= by have H:= j.isLt; omega
  calc
    _ = ∑ a:Fin s, ∑ d:Fin (s-t), x^(3*a.val) *
          ((-1:ℂ)^j.val * (if j.val+a.val=t+d.val then z d else 0)):= by
      apply Finset.sum_congr rfl
      intro a _
      rw [PathPencil.lift,if_pos hj,parameter_sum,
        Finset.mul_sum,Finset.mul_sum]
    _ = ∑ d:Fin (s-t), ∑ a:Fin s, x^(3*a.val) *
          ((-1:ℂ)^j.val * (if j.val+a.val=t+d.val then z d else 0)):= by
      rw [Finset.sum_comm]
    _ = _:= by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      exact single_antidiagonal s t x z j d
noncomputable def detector (t:ℕ) (x:ℂ) (B:Fin (t+1)→ℂ):ℂ :=
  ∑ j:Fin (t+1), (-1:ℂ)^j.val*x^(3*(t-j.val))*B j
theorem actual_factorization (s t:ℕ) (x:ℂ)
    (B:Fin (t+1)→ℂ) (z:Fin (s-t)→ℂ) :
    (∑ a:Fin s, x^(3*a.val) *
      (∑ j:Fin (t+1), PathPencil.lift t s z j.val a.val*B j)) =
        detector t x B * (∑ d:Fin (s-t), (x^3)^d.val*z d):= by
  calc
    _ = ∑ j:Fin (t+1), B j *
        (∑ a:Fin s, x^(3*a.val)*PathPencil.lift t s z j.val a.val):= by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _:= by
      simp_rw [sum_over_left]
      unfold detector
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
theorem detect_block (s t m:ℕ)
    (x:Fin m→ℂ) (B:Fin m→Fin (t+1)→ℂ)
    (z:Fin (s-t)→ℂ) (hm:s - t ≤ m)
    (hx:Function.Injective (fun i => (x i)^3))
    (hH:∀ i, detector t (x i) (B i)≠0)
    (hE:∀ i, (∑ a:Fin s, (x i)^(3*a.val) *
      (∑ j:Fin (t+1), PathPencil.lift t s z j.val a.val*B i j))=0) :
    z=0:= by
  let v:Fin (s-t)→ℂ:= fun i => (x (Fin.castLE hm i))^3
  have hv:Function.Injective v:= by
    intro i j hij
    have H:Fin.castLE hm i=Fin.castLE hm j:= hx hij
    apply Fin.ext
    exact congrArg (fun k:Fin m => k.val) H
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hv
  intro i
  have H:= hE (Fin.castLE hm i)
  rw [actual_factorization] at H
  exact (mul_eq_zero.mp H).resolve_left (hH _)
section Actual
open WeightedMoments ActualPathBlocks
variable {G H:Type} [Fintype H]
abbrev Nodes (t:H→ℕ):= Σ h:H, Fin (3*t h+1)
noncomputable def diagonalArray (s:G→ℕ) (t:H→ℕ)
    (x:Nodes t→ℂ) (B:Matrix (Output t) (Nodes t) ℂ)
    (X:Matrix (Input s) (Output t) ℂ):Matrix G (Nodes t) ℂ :=
  fun g n => ∑ a:Fin (s g), (x n)^(3*a.val)*(X*B) ⟨g,a⟩ n
theorem group_entry (s:G→ℕ) (t:H→ℕ)
    (x:Nodes t→ℂ) (B:Matrix (Output t) (Nodes t) ℂ)
    (X:Matrix (Input s) (Output t) ℂ)
    (hsupp:∀ (h h':H), h≠h'→∀ (j:Fin (t h'+1)) (i:Fin (3*t h+1)),
      B ⟨h',j⟩ ⟨h,i⟩=0)
    (g:G) (h:H) (i:Fin (3*t h+1)) :
    diagonalArray s t x B X g ⟨h,i⟩ =
      ∑ a:Fin (s g), (x ⟨h,i⟩)^(3*a.val) *
        (∑ j:Fin (t h+1), X ⟨g,a⟩ ⟨h,j⟩ * B ⟨h,j⟩ ⟨h,i⟩):= by
  classical
  unfold diagonalArray
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  apply Finset.sum_eq_single h
  · intro h' _ hh
    apply Finset.sum_eq_zero
    intro j _
    rw [hsupp h h' (Ne.symm hh) j i,mul_zero]
  · simp
theorem actual_diagonal_injective [Fintype G] [DecidableEq G] [DecidableEq H]
    (s:G→ℕ) (t:H→ℕ)
    (x:Nodes t→ℂ) (B:Matrix (Output t) (Nodes t) ℂ)
    (X:Matrix (Input s) (Output t) ℂ)
    (hsupp:∀ (h h':H), h≠h'→∀ (j:Fin (t h'+1)) (i:Fin (3*t h+1)),
      B ⟨h',j⟩ ⟨h,i⟩=0)
    (hcap:∀ (g:G) (h:H), s g - t h ≤ 3*t h+1)
    (hx:∀ h:H, Function.Injective (fun i:Fin (3*t h+1) => (x ⟨h,i⟩)^3))
    (hH:∀ (h:H) (i:Fin (3*t h+1)),
      detector (t h) (x ⟨h,i⟩) (fun j => B ⟨h,j⟩ ⟨h,i⟩)≠0)
    (hX:paired s t X=0)
    (hE:diagonalArray s t x B X=0) :
    X=0:= by
  ext a b
  rcases a with ⟨g,a⟩
  rcases b with ⟨h,b⟩
  obtain ⟨z,hz⟩:= ActualPathBlocks.actual_kernel_parameters s t X hX g h
  have hentry (a:Fin (s g)) (b:Fin (t h+1)) :
      X ⟨g,a⟩ ⟨h,b⟩=PathPencil.lift (t h) (s g) z b.val a.val:= by
    have H:= hz b.val a.val
    rw [CanonicalMatrix.pad_at (t h) (s g) (block s t X g h) (b,a)] at H
    exact H
  have hd:z=0:= by
    apply detect_block (s g) (t h) (3*t h+1)
      (fun i => x ⟨h,i⟩) (fun i j => B ⟨h,j⟩ ⟨h,i⟩) z
      (hcap g h) (hx h) (hH h)
    intro i
    have HE:= congrFun (congrFun hE g) ⟨h,i⟩
    change diagonalArray s t x B X g ⟨h,i⟩ = 0 at HE
    rw [group_entry s t x B X hsupp g h i] at HE
    simp_rw [hentry] at HE
    exact HE
  change X ⟨g,a⟩ ⟨h,b⟩ = 0
  rw [hentry,hd]
  simp [PathPencil.lift,PathPencil.paddedParameter]
end Actual
end ResearchVerification.Friedland.RectH2.DiagonalEvaluation
end
section
namespace ResearchVerification.Friedland.RectH2.DiagonalDetector
open scoped BigOperators
open MvPolynomial
abbrev Node (t:ℕ):= Fin (3*t+1)
noncomputable def symbolicNodal (t:ℕ) (i:Node t) :
    Polynomial (MvPolynomial (Node t) ℂ) :=
  Lagrange.nodal (Finset.univ.erase i) (fun j => X j)
noncomputable def numerator (t:ℕ) (i:Node t) :
    MvPolynomial (Node t) ℂ :=
  ∑ j:Fin (t+1), (-1)^j.val * X i^(3*(t-j.val)) *
    (symbolicNodal t i).coeff (3*j.val)
noncomputable def numericNumerator (t:ℕ) (x:Node t→ℂ)
    (i:Node t):ℂ :=
  ∑ j:Fin (t+1), (-1:ℂ)^j.val * (x i)^(3*(t-j.val)) *
    (Lagrange.nodal (Finset.univ.erase i) x).coeff (3*j.val)
theorem map_symbolicNodal (t:ℕ) (i:Node t) (x:Node t→ℂ) :
    (symbolicNodal t i).map (eval x) =
      Lagrange.nodal (Finset.univ.erase i) x:= by
  classical
  unfold symbolicNodal Lagrange.nodal
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp
theorem evaluate_numerator (t:ℕ) (i:Node t) (x:Node t→ℂ) :
    eval x (numerator t i) = numericNumerator t x i:= by
  unfold numerator numericNumerator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_mul,map_pow,map_neg,map_one,map_pow,eval_X,
    ← Polynomial.coeff_map,map_symbolicNodal]
def spike (t:ℕ) (i:Node t) (j:Node t):ℂ :=
  if j=i then 1 else 0
theorem spike_nodal (t:ℕ) (i:Node t) :
    Lagrange.nodal (Finset.univ.erase i) (spike t i) =
      (Polynomial.X:Polynomial ℂ)^(3*t):= by
  classical
  unfold Lagrange.nodal
  calc
    _ = ∏ j ∈ Finset.univ.erase i, (Polynomial.X:Polynomial ℂ):= by
      apply Finset.prod_congr rfl
      intro j hj
      have hne:= (Finset.mem_erase.mp hj).1
      simp [spike,hne]
    _ = _:= by simp
theorem spike_numerator (t:ℕ) (i:Node t) :
    numericNumerator t (spike t i) i=(-1:ℂ)^t:= by
  classical
  unfold numericNumerator
  rw [spike_nodal]
  simp only [spike,Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single (Fin.last t)]
  · simp
  · intro j _ hj
    have hne:3*j.val≠3*t:= by
      intro h
      apply hj
      apply Fin.ext
      change j.val=t
      omega
    rw [if_neg hne,mul_zero]
  · simp
theorem numerator_nonzero (t:ℕ) (i:Node t) :
    numerator t i ≠ 0:= by
  intro hz
  have H:= congrArg (eval (spike t i)) hz
  rw [evaluate_numerator,spike_numerator,map_zero] at H
  exact (pow_ne_zero _ (by norm_num:(-1:ℂ)≠0)) H
noncomputable def lagrangeRows (t:ℕ) (x:Node t→ℂ) (i:Node t) :
    Fin (t+1)→ℂ :=
  fun j => x i * (Lagrange.basis Finset.univ x i).coeff (3*j.val)
theorem lagrange_detector (t:ℕ) (x:Node t→ℂ) (i:Node t) :
    DiagonalEvaluation.detector t (x i) (lagrangeRows t x i) =
      x i * Lagrange.nodalWeight Finset.univ x i * numericNumerator t x i:= by
  classical
  have hb:Lagrange.basis Finset.univ x i =
      Polynomial.C (Lagrange.nodalWeight Finset.univ x i) *
        Lagrange.nodal (Finset.univ.erase i) x:= by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ i),
      ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i)]
  unfold DiagonalEvaluation.detector lagrangeRows numericNumerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hb,Polynomial.coeff_C_mul]
  ring
noncomputable def goodNodes (t:ℕ):MvPolynomial (Node t) ℂ :=
  ∏ i:Node t, numerator t i * X i *
    (∏ j ∈ Finset.univ.erase i, (X i^3-X j^3))
theorem goodNodes_nonzero (t:ℕ):goodNodes t≠0:= by
  classical
  unfold goodNodes
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply mul_ne_zero (mul_ne_zero (numerator_nonzero t i) ?_) ?_
  · intro hz
    have H:= congrArg (eval (spike t i)) hz
    simp [spike] at H
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hn:= (Finset.mem_erase.mp hj).1
    intro hz
    have H:= congrArg (eval (spike t i)) hz
    simp [spike,hn] at H
end ResearchVerification.Friedland.RectH2.DiagonalDetector
end
section
namespace ResearchVerification.Friedland.RectH2.LagrangeRightChart
open Matrix WeightedMoments DiagonalDetector
open scoped BigOperators
theorem eval_fin (m:ℕ) (p:Polynomial ℂ)
    (hd:p.natDegree+1=m) (z:ℂ) :
    (∑ k:Fin m, p.coeff k.val*z^k.val)=p.eval z:= by
  rw [Polynomial.eval_eq_sum_range,hd,Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Finset.mem_range.mp hk]
theorem local_basis_eval (t:ℕ) (x:Node t→ℂ)
    (hx:Function.Injective x) (i j:Node t) :
    (∑ k:Node t, (Lagrange.basis Finset.univ x j).coeff k.val * (x i)^k.val) =
      if i=j then 1 else 0:= by
  have hd:(Lagrange.basis Finset.univ x j).natDegree=3*t:= by
    have H:= Lagrange.natDegree_basis hx.injOn (Finset.mem_univ j)
    simpa using H
  rw [eval_fin (3*t+1) _ (by omega) (x i)]
  by_cases hij:i=j
  · subst i
    rw [if_pos rfl,Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j)]
  · rw [if_neg hij,Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
section Chart
variable {H:Type} [Fintype H] [DecidableEq H]
abbrev Nodes (t:H→ℕ):= Index t 0
def groupNodes (t:H→ℕ) (x:Nodes t→ℂ) (h:H) :
    Node (t h)→ℂ:= fun i => x ⟨h,i⟩
noncomputable def inverseChart (t:H→ℕ) (x:Nodes t→ℂ) :
    Matrix (Index t 0) (Nodes t) ℂ :=
  fun j n => if j.1=n.1 then
    x n * (Lagrange.basis Finset.univ (groupNodes t x n.1) n.2).coeff j.2.val
    else 0
noncomputable def chart (t:H→ℕ) (x:Nodes t→ℂ) :
    Matrix (Nodes t) (Index t 0) ℂ :=
  evaluation t 0 x (EvaluationChart.supportWeights t 0 (Equiv.refl _))
theorem chart_right_inverse (t:H→ℕ) (x:Nodes t→ℂ)
    (hnz:∀ n,x n≠0)
    (hinj:∀ h,Function.Injective (groupNodes t x h)) :
    chart t x * inverseChart t x=1:= by
  classical
  ext a b
  rcases a with ⟨g,i⟩
  rcases b with ⟨h,j⟩
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  rw [Finset.sum_eq_single g]
  · by_cases he:g=h
    · subst h
      have hterm (k:Node (t g)) :
          chart t x ⟨g,i⟩ ⟨g,k⟩ * inverseChart t x ⟨g,k⟩ ⟨g,j⟩ =
          ((x ⟨g,i⟩)⁻¹*x ⟨g,j⟩) *
            ((Lagrange.basis Finset.univ (groupNodes t x g) j).coeff k.val *
              (x ⟨g,i⟩)^k.val):= by
        change (if g=g then (1:ℂ) else 0)*(x ⟨g,i⟩)⁻¹*(x ⟨g,i⟩)^k.val *
          (if g=g then x ⟨g,j⟩ *
            (Lagrange.basis Finset.univ (groupNodes t x g) j).coeff k.val else 0)=_
        simp
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      change ((x ⟨g,i⟩)⁻¹*x ⟨g,j⟩) *
        (∑ k:Node (t g), (Lagrange.basis Finset.univ
          (groupNodes t x g) j).coeff k.val * (groupNodes t x g i)^k.val) = _
      rw [local_basis_eval (t g) (groupNodes t x g) (hinj g)]
      by_cases hij:i=j
      · subst j
        simp [hnz]
      · have hne:(⟨g,i⟩:Nodes t) ≠ ⟨g,j⟩:= by
          intro H
          apply hij
          exact Fin.ext (congrArg (fun a:Nodes t => a.2.val) H)
        simp [hij,hne]
    · have hterm (k:Node (t g)) :
          inverseChart t x ⟨g,k⟩ ⟨h,j⟩=0:= by
        change (if g=h then x ⟨h,j⟩ *
          (Lagrange.basis Finset.univ (groupNodes t x h) j).coeff k.val else 0)=0
        rw [if_neg he]
      have hne:(⟨g,i⟩:Nodes t) ≠ ⟨h,j⟩ :=
        fun H => he (congrArg Sigma.fst H)
      simp [hterm,hne]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro a _
    have hz:chart t x ⟨g,i⟩ ⟨k,a⟩=0:= by
      change (if g=k then (1:ℂ) else 0)*(x ⟨g,i⟩)⁻¹*(x ⟨g,i⟩)^a.val=0
      rw [if_neg (Ne.symm hk),zero_mul,zero_mul]
    rw [hz,zero_mul]
  · simp
theorem chart_left_inverse (t:H→ℕ) (x:Nodes t→ℂ)
    (hnz:∀ n,x n≠0)
    (hinj:∀ h,Function.Injective (groupNodes t x h)) :
    inverseChart t x * chart t x=1 :=
  mul_eq_one_comm.mp (chart_right_inverse t x hnz hinj)
omit [Fintype H] in
theorem selected_lagrange (t:H→ℕ) (x:Nodes t→ℂ)
    (h:H) (i:Node (t h)) (j:Fin (t h+1)) :
    projection t 0 (inverseChart t x) ⟨h,j⟩ ⟨h,i⟩ =
      lagrangeRows (t h) (groupNodes t x h) i j:= by
  change (if h=h then x ⟨h,i⟩ *
    (Lagrange.basis Finset.univ (groupNodes t x h) i).coeff (3*j.val) else 0)=_
  rw [if_pos rfl]
  rfl
omit [Fintype H] in
theorem selected_off_group (t:H→ℕ) (x:Nodes t→ℂ)
    (h h':H) (hne:h≠h') (j:Fin (t h'+1)) (i:Node (t h)) :
    projection t 0 (inverseChart t x) ⟨h',j⟩ ⟨h,i⟩=0:= by
  change (if h'=h then x ⟨h,i⟩ *
    (Lagrange.basis Finset.univ (groupNodes t x h) i).coeff (3*j.val) else 0)=0
  rw [if_neg (Ne.symm hne)]
noncomputable def globalGood (t:H→ℕ):MvPolynomial (Nodes t) ℂ :=
  (∏ h:H, MvPolynomial.rename (fun i:Node (t h) => (⟨h,i⟩:Nodes t))
      (goodNodes (t h))) *
    (∏ n:Nodes t, MvPolynomial.X n *
      ∏ k ∈ Finset.univ.erase n, (MvPolynomial.X n^3-MvPolynomial.X k^3))
theorem globalGood_nonzero (t:H→ℕ):globalGood t ≠ 0:= by
  classical
  unfold globalGood
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro h _
    have hinj:Function.Injective (fun i:Node (t h) => (⟨h,i⟩:Nodes t)):= by
      intro i j hij
      exact Fin.ext (congrArg (fun a:Nodes t => a.2.val) hij)
    intro hz
    apply goodNodes_nonzero (t h)
    apply MvPolynomial.rename_injective _ hinj
    rwa [map_zero]
  · apply Finset.prod_ne_zero_iff.mpr
    intro n _
    apply mul_ne_zero
    · intro hz
      have H:= congrArg (MvPolynomial.eval (fun k:Nodes t => if k=n then (1:ℂ) else 0)) hz
      simp at H
    · apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      have hne:= (Finset.mem_erase.mp hk).1
      intro hz
      have H:= congrArg (MvPolynomial.eval (fun a:Nodes t => if a=n then (1:ℂ) else 0)) hz
      simp [hne] at H
theorem exists_global_nodes (t:H→ℕ) :
    ∃ x:Nodes t→ℂ, (∀ n,x n≠0) ∧
      Function.Injective (fun n => (x n)^3) ∧
      ∀ h (i:Node (t h)),
        DiagonalEvaluation.detector (t h) (x ⟨h,i⟩)
          (lagrangeRows (t h) (groupNodes t x h) i)≠0:= by
  classical
  have hex:∃ x:Nodes t→ℂ, MvPolynomial.eval x (globalGood t)≠0:= by
    by_contra! h
    apply globalGood_nonzero t
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩:= hex
  unfold globalGood at hx
  rw [map_mul] at hx
  have hgroups:= (mul_ne_zero_iff.mp hx).1
  have hpairs:= (mul_ne_zero_iff.mp hx).2
  rw [map_prod] at hgroups
  simp only [map_prod,map_mul,map_pow,map_sub,MvPolynomial.eval_X] at hpairs
  have hp (n:Nodes t) :
      x n * (∏ k ∈ Finset.univ.erase n, ((x n)^3-(x k)^3))≠0 :=
    (Finset.prod_ne_zero_iff.mp hpairs) n (Finset.mem_univ n)
  have hn (n:Nodes t):x n≠0:= (mul_ne_zero_iff.mp (hp n)).1
  have hcube:Function.Injective (fun n => (x n)^3):= by
    intro n k he
    by_contra hne
    have hm:k ∈ Finset.univ.erase n:= Finset.mem_erase.mpr
      ⟨Ne.symm hne,Finset.mem_univ k⟩
    exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (hp n)).2)
      k hm (sub_eq_zero.mpr he)
  refine ⟨x,hn,hcube,?_⟩
  intro h i
  have hg:= (Finset.prod_ne_zero_iff.mp hgroups) h (Finset.mem_univ h)
  rw [MvPolynomial.eval_rename] at hg
  change MvPolynomial.eval (groupNodes t x h) (goodNodes (t h))≠0 at hg
  unfold goodNodes at hg
  simp only [map_prod,map_mul,map_pow,map_sub,MvPolynomial.eval_X] at hg
  have hi:= (Finset.prod_ne_zero_iff.mp hg) i (Finset.mem_univ i)
  have hnum:numericNumerator (t h) (groupNodes t x h) i≠0:= by
    intro hz
    apply hi
    rw [evaluate_numerator,hz,zero_mul,zero_mul]
  have hlocal:Function.Injective (groupNodes t x h):= by
    intro a b hab
    have H:(⟨h,a⟩:Nodes t)=⟨h,b⟩ :=
      hcube (congrArg (fun z:ℂ => z^3) hab)
    exact Fin.ext (congrArg (fun n:Nodes t => n.2.val) H)
  change DiagonalEvaluation.detector (t h) (groupNodes t x h i)
    (lagrangeRows (t h) (groupNodes t x h) i) ≠ 0
  rw [lagrange_detector]
  exact mul_ne_zero (mul_ne_zero (hn ⟨h,i⟩)
    (Lagrange.nodalWeight_ne_zero hlocal.injOn (Finset.mem_univ i))) hnum
theorem exists_actual_right_detector {G:Type} [Fintype G] [DecidableEq G]
    (s:G→ℕ) (t:H→ℕ)
    (hcap:∀ (g:G) (h:H), s g-t h ≤ 3*t h+1) :
    ∃ x:Nodes t→ℂ, (∀ n,x n≠0) ∧ Function.Injective x ∧
      ∃ V:Matrix (Index t 0) (Nodes t) ℂ,
        V*chart t x=1 ∧
        ∀ X:Matrix (Input s) (Output t) ℂ,
          ActualPathBlocks.paired s t X=0 →
          DiagonalEvaluation.diagonalArray s t x (projection t 0 V) X=0→X=0:= by
  obtain ⟨x,hn,hcube,hdet⟩:= exists_global_nodes t
  have hi:Function.Injective x:= fun _ _ H => hcube (congrArg (fun z:ℂ => z^3) H)
  have hlocal (h:H):Function.Injective (groupNodes t x h):= by
    intro a b hab
    exact Fin.ext (congrArg (fun n:Nodes t => n.2.val) (hi hab))
  refine ⟨x,hn,hi,inverseChart t x,chart_left_inverse t x hn hlocal,?_⟩
  intro X hX hE
  apply DiagonalEvaluation.actual_diagonal_injective s t x
    (projection t 0 (inverseChart t x)) X (selected_off_group t x) hcap _ _ hX hE
  · intro h a b hab
    exact Fin.ext (congrArg (fun n:Nodes t => n.2.val) (hcube hab))
  · intro h i
    have H:(fun j => projection t 0 (inverseChart t x) ⟨h,j⟩ ⟨h,i⟩) =
      lagrangeRows (t h) (groupNodes t x h) i:= by
      funext j
      exact selected_lagrange t x h i j
    rw [H]
    exact hdet h i
end Chart
end ResearchVerification.Friedland.RectH2.LagrangeRightChart
end
section
namespace ResearchVerification.Friedland.RectH2.GenericRankOpen
open MvPolynomial Module
open scoped BigOperators
variable {I J P L:Type} [Fintype I] [Fintype J]
theorem rank_compression (A:Matrix I J ℂ) :
    ∃ B:Matrix (Fin A.rank) I ℂ,
      Function.Surjective (B * A).mulVec:= by
  classical
  let R:= LinearMap.range A.mulVecLin
  let e:R ≃ₗ[ℂ] (Fin A.rank→ℂ) :=
    (Module.finBasis ℂ R).equivFun
  obtain ⟨Q,hQ⟩:= R.exists_isCompl
  let f:(I→ℂ) →ₗ[ℂ] (Fin A.rank→ℂ) :=
    e.toLinearMap.comp (R.projectionOnto Q hQ)
  refine ⟨LinearMap.toMatrix' f,?_⟩
  intro y
  let u:R:= e.symm y
  obtain ⟨v,hv⟩:= u.property
  refine ⟨v,?_⟩
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  change f (A.mulVecLin v)=y
  rw [hv]
  change e (R.projectionOnto Q hQ (u:I→ℂ))=y
  rw [Submodule.projectionOnto_apply_left]
  exact e.apply_symm_apply y
theorem rank_bound_polynomial (M:Matrix I J (MvPolynomial P ℂ))
    (x₀:P→ℂ) :
    ∃ Q:MvPolynomial P ℂ, Q≠0 ∧
      ∀ x:P→ℂ, eval x Q≠0 →
        (M.map (eval x₀)).rank ≤ (M.map (eval x)).rank:= by
  classical
  let A₀:= M.map (eval x₀)
  obtain ⟨B,hB⟩:= rank_compression A₀
  let N:= B.map (C:ℂ →+* MvPolynomial P ℂ) * M
  have specialize (x:P→ℂ) :
      N.map (eval x) = B * M.map (eval x):= by
    have hconst:(B.map (C:ℂ →+* MvPolynomial P ℂ)).map (eval x) = B:= by
      ext i j
      simp [Matrix.map_apply]
    change (B.map (C:ℂ →+* MvPolynomial P ℂ) * M).map (eval x)=_
    rw [Matrix.map_mul,hconst]
  obtain ⟨Q,hQ,hq⟩:= CommonBorderGlue.surjectivity_polynomial N x₀
    (by rw [specialize]; exact hB)
  refine ⟨Q,hQ,?_⟩
  intro x hx
  have h:= hq x hx
  rw [specialize] at h
  have hr:(B * M.map (eval x)).rank = A₀.rank:= by
    change finrank ℂ (LinearMap.range (B * M.map (eval x)).mulVecLin)=_
    have hs:Function.Surjective (B * M.map (eval x)).mulVecLin:= h
    rw [LinearMap.range_eq_top.mpr hs,finrank_top]
    simp
  have hh:= Matrix.rank_mul_le_right B (M.map (eval x))
  rw [hr] at hh
  exact hh
theorem exists_rank_maximum (M:Matrix I J (MvPolynomial P ℂ)) :
    ∃ x:P→ℂ, ∀ y:P→ℂ,
      (M.map (eval y)).rank ≤ (M.map (eval x)).rank:= by
  classical
  have hb:∃ n:ℕ, ∀ x:P→ℂ, (M.map (eval x)).rank ≤ n :=
    ⟨Fintype.card I,fun x => Matrix.rank_le_card_height (M.map (eval x))⟩
  let n:= Nat.find hb
  have hn:∀ x:P→ℂ, (M.map (eval x)).rank ≤ n:= Nat.find_spec hb
  have hex:∃ x:P→ℂ, (M.map (eval x)).rank=n:= by
    by_cases hzero:n=0
    · refine ⟨fun _ => 0,?_⟩
      have H:= hn (fun _ => 0)
      omega
    · by_contra! h
      have hsmall:∀ x:P→ℂ, (M.map (eval x)).rank ≤ n-1:= by
        intro x
        have H:= hn x
        have H':= h x
        omega
      have H:= Nat.find_min' hb hsmall
      change n ≤ n-1 at H
      omega
  obtain ⟨x,hx⟩:= hex
  refine ⟨x,?_⟩
  intro y
  rw [hx]
  exact hn y
theorem simultaneous_rank_bounds [Fintype L]
    (M:L→Matrix I J (MvPolynomial P ℂ)) (b:L→ℕ)
    (Q₀:MvPolynomial P ℂ) (hQ₀:Q₀≠0)
    (hw:∀ i:L, ∃ x:P→ℂ, b i ≤ ((M i).map (eval x)).rank) :
    ∃ x:P→ℂ, eval x Q₀≠0 ∧
      ∀ i:L, b i ≤ ((M i).map (eval x)).rank:= by
  classical
  choose z hz using hw
  have hcert (i:L):∃ Q:MvPolynomial P ℂ, Q≠0 ∧
      ∀ x:P→ℂ, eval x Q≠0→b i ≤ ((M i).map (eval x)).rank:= by
    obtain ⟨Q,hQ,h⟩:= rank_bound_polynomial (M i) (z i)
    exact ⟨Q,hQ,fun x hx => (hz i).trans (h x hx)⟩
  choose Q hQ hbound using hcert
  let R:= Q₀ * ∏ i:L,Q i
  have hR:R≠0:= by
    apply mul_ne_zero hQ₀
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hQ i)
  have hex:∃ x:P→ℂ, eval x R≠0:= by
    by_contra! h
    apply hR
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩:= hex
  change eval x (Q₀ * ∏ i:L,Q i)≠0 at hx
  rw [map_mul,map_prod] at hx
  refine ⟨x,(mul_ne_zero_iff.mp hx).1,?_⟩
  intro i
  exact hbound i x
    ((Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2) i (Finset.mem_univ i))
theorem simultaneous_maximal_ranks [Fintype L]
    (M:L→Matrix I J (MvPolynomial P ℂ))
    (Q₀:MvPolynomial P ℂ) (hQ₀:Q₀≠0) :
    ∃ x:P→ℂ, eval x Q₀≠0 ∧
      ∀ (i:L) (y:P→ℂ),
        ((M i).map (eval y)).rank ≤ ((M i).map (eval x)).rank:= by
  classical
  have hex (i:L):= exists_rank_maximum (M i)
  choose z hz using hex
  let b (i:L):= ((M i).map (eval (z i))).rank
  obtain ⟨x,hx,h⟩:= simultaneous_rank_bounds M b Q₀ hQ₀
    (fun i => ⟨z i,le_rfl⟩)
  exact ⟨x,hx,fun i y => (hz i y).trans (h i)⟩
end ResearchVerification.Friedland.RectH2.GenericRankOpen
end
section
namespace ResearchVerification.Friedland.RectH2.PolynomialRightChart
open Matrix WeightedMoments MvPolynomial
open scoped BigOperators
variable {G H:Type} [Fintype H] [DecidableEq H]
abbrev Nodes (t:H→ℕ):= Index t 0
abbrev Param (t:H→ℕ):= Nodes t ⊕ (Nodes t × H)
abbrev R (t:H→ℕ):= MvPolynomial (Param t) ℂ
def node (t:H→ℕ) (p:Param t→ℂ) (n:Nodes t):ℂ :=
  p (.inl n)
def weight (t:H→ℕ) (p:Param t→ℂ) (n:Nodes t) (h:H):ℂ :=
  p (.inr (n,h))
noncomputable def polyChart (t:H→ℕ):Matrix (Nodes t) (Nodes t) (R t) :=
  fun n j => MvPolynomial.X (.inr (n,j.1)) * MvPolynomial.X (.inl n)^j.2.val
noncomputable def chartDet (t:H→ℕ):R t :=
  (polyChart t).det
private theorem scale_entry (a x:ℂ) (e:ℕ) (hx:x≠0) :
    a*x^e = x*(a*x⁻¹*x^e):= by
  calc
    _ = (x*x⁻¹)*(a*x^e):= by rw [mul_inv_cancel₀ hx,one_mul]
    _ = _:= by ring
set_option maxHeartbeats 1000000 in
theorem eval_polyChart (t:H→ℕ) (p:Param t→ℂ)
    (hn:∀ n, node t p n ≠ 0) :
    (polyChart t).map (eval p) =
      diagonal (node t p) * evaluation t 0 (node t p) (weight t p):= by
  classical
  apply Matrix.ext
  intro n j
  rw [Matrix.map_apply,Matrix.diagonal_mul]
  simp only [polyChart,map_mul,map_pow,eval_X,evaluation]
  exact scale_entry (weight t p n j.1) (node t p n) j.2.val (hn n)
theorem eval_chartDet (t:H→ℕ) (p:Param t→ℂ) :
    eval p (chartDet t) = ((polyChart t).map (eval p)).det:= by
  unfold chartDet
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
theorem chartDet_nonzero (t:H→ℕ):chartDet t ≠ 0:= by
  classical
  obtain ⟨x,hn,hcube,_⟩:= LagrangeRightChart.exists_global_nodes t
  have hx:Function.Injective x:= by
    intro a b hab
    exact hcube (congrArg (fun z:ℂ => z^3) hab)
  let α:= EvaluationChart.supportWeights t 0 (Equiv.refl (Nodes t))
  let p:Param t→ℂ:= Sum.elim x (fun a => α a.1 a.2)
  obtain ⟨V,hV⟩:= EvaluationChart.support_left_inverse t 0
    (Equiv.refl (Nodes t)) x hx hn
  have hd:(evaluation t 0 x α).det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse hV
  have hdiag:(diagonal x).det ≠ 0:= by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun n _ => hn n)
  intro hz
  have H:= congrArg (eval p) hz
  rw [map_zero,eval_chartDet,eval_polyChart t p hn,Matrix.det_mul] at H
  change (diagonal x).det * (evaluation t 0 x α).det = 0 at H
  exact (mul_ne_zero hdiag hd) H
noncomputable def inverseNumerator (t:H→ℕ) :
    Matrix (Nodes t) (Nodes t) (R t) :=
  (polyChart t).adjugate * diagonal (fun n => MvPolynomial.X (.inl n))
theorem eval_inverseNumerator (t:H→ℕ) (p:Param t→ℂ)
    (hn:∀ n, node t p n ≠ 0)
    (V:Matrix (Nodes t) (Nodes t) ℂ)
    (hV:V * evaluation t 0 (node t p) (weight t p) = 1) :
    (inverseNumerator t).map (eval p) = eval p (chartDet t) • V:= by
  classical
  let E:= evaluation t 0 (node t p) (weight t p)
  let W:= (polyChart t).map (eval p)
  have hW:W = diagonal (node t p) * E:= eval_polyChart t p hn
  have hadj:(polyChart t).adjugate.map (eval p) = W.adjugate :=
    (eval p).map_adjugate (polyChart t)
  have hdiag :
      (diagonal (fun n:Nodes t => (MvPolynomial.X (.inl n):R t))).map (eval p) =
        diagonal (node t p):= by
    ext i j
    by_cases h:i=j <;> simp [h,node]
  have hEV:E * V = 1:= mul_eq_one_comm.mp hV
  have hD:eval p (chartDet t) = W.det:= eval_chartDet t p
  unfold inverseNumerator
  rw [Matrix.map_mul,hadj,hdiag,hD]
  calc
    W.adjugate * diagonal (node t p) =
        (W.adjugate * diagonal (node t p)) * (E * V):= by rw [hEV,Matrix.mul_one]
    _ = (W.adjugate * W) * V:= by rw [hW]; simp only [Matrix.mul_assoc]
    _ = W.det • V:= by rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
noncomputable def diagonalNumerator (s:G→ℕ) (t:H→ℕ)
    (A:Matrix (Input s) (Output t) ℂ):Matrix G (Nodes t) (R t) :=
  fun g n => ∑ a:Fin (s g), MvPolynomial.X (.inl n)^(3*a.val) *
    (∑ j:Output t, C (A ⟨g,a⟩ j) *
      inverseNumerator t (rowIndex t 0 j) n)
private theorem scalar_sum_clear {A B:Type} [Fintype A] [Fintype B]
    (d:ℂ) (f:A→ℂ) (g:A→B→ℂ) (v:B→ℂ) :
    (∑ i:A, f i * (∑ j:B, g i j * (d*v j))) =
      d * (∑ i:A, f i * (∑ j:B, g i j*v j)):= by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
set_option maxHeartbeats 1000000 in
theorem eval_diagonalNumerator (s:G→ℕ) (t:H→ℕ)
    (p:Param t→ℂ) (hn:∀ n, node t p n ≠ 0)
    (V:Matrix (Nodes t) (Nodes t) ℂ)
    (hV:V * evaluation t 0 (node t p) (weight t p) = 1)
    (A:Matrix (Input s) (Output t) ℂ) :
    (diagonalNumerator s t A).map (eval p) =
      eval p (chartDet t) •
        DiagonalEvaluation.diagonalArray s t (node t p) (projection t 0 V) A:= by
  apply Matrix.ext
  intro g n
  have hi:= eval_inverseNumerator t p hn V hV
  have hentry (j:Output t) :
      eval p (inverseNumerator t (rowIndex t 0 j) n) =
        eval p (chartDet t) * V (rowIndex t 0 j) n:= by
    exact congrArg (fun M:Matrix (Nodes t) (Nodes t) ℂ => M (rowIndex t 0 j) n) hi
  simp only [Matrix.map_apply,diagonalNumerator,map_sum,map_mul,map_pow,
    eval_X,eval_C,hentry,Matrix.smul_apply,smul_eq_mul,
    DiagonalEvaluation.diagonalArray,Matrix.mul_apply,projection,Matrix.submatrix_apply,id_eq]
  exact scalar_sum_clear (eval p (chartDet t)) (fun a:Fin (s g) => (node t p n)^(3*a.val))
    (fun a j => A ⟨g,a⟩ j) (fun j:Output t => V (rowIndex t 0 j) n)
section Pole
noncomputable def poleInputPoly (t:H→ℕ):Matrix (Nodes t) (Input t) (R t) :=
  fun n i => MvPolynomial.X (.inr (n,i.1)) * MvPolynomial.X (.inl n)^(3*i.2.val)
omit [Fintype H] [DecidableEq H] in
theorem eval_poleInputPoly (t:H→ℕ) (p:Param t→ℂ)
    (hn:∀ n,node t p n≠0) :
    (poleInputPoly t).map (eval p)=columns t 0 (node t p) (weight t p):= by
  ext n i
  simp only [Matrix.map_apply,poleInputPoly,map_mul,map_pow,eval_X,
    columns,Matrix.submatrix_apply,id_eq,evaluation]
  change weight t p n i.1*(node t p n)^(3*i.2.val)=
    weight t p n i.1*(node t p n)⁻¹*(node t p n)^(3*i.2.val+1)
  rw [pow_succ]
  calc
    _ = weight t p n i.1*((node t p n)⁻¹*node t p n)*
        (node t p n)^(3*i.2.val):= by rw [inv_mul_cancel₀ (hn n),mul_one]
    _ = _:= by ring
noncomputable def poleDen (t:H→ℕ) (lam:ℂ):R t :=
  ∏ n:Nodes t, (MvPolynomial.X (.inl n)-C lam)
noncomputable def poleFactor (t:H→ℕ) (lam:ℂ) (n:Nodes t):R t :=
  ∏ k ∈ Finset.univ.erase n, (MvPolynomial.X (.inl k)-C lam)
omit [DecidableEq H] in
theorem eval_poleDen_ne_zero (t:H→ℕ) (p:Param t→ℂ)
    (lam:ℂ) (hl:∀ n,node t p n≠lam):eval p (poleDen t lam)≠0:= by
  classical
  simp only [poleDen,map_prod,map_sub,eval_X,eval_C]
  change (∏ n:Nodes t, (node t p n-lam))≠0
  exact Finset.prod_ne_zero_iff.mpr (fun n _ => sub_ne_zero.mpr (hl n))
theorem eval_poleFactor (t:H→ℕ) (p:Param t→ℂ)
    (lam:ℂ) (hl:∀ n,node t p n≠lam) (n:Nodes t) :
    eval p (poleFactor t lam n)=eval p (poleDen t lam)*(node t p n-lam)⁻¹:= by
  classical
  have h:= Finset.prod_erase_mul
    (s:=(Finset.univ:Finset (Nodes t)))
    (f:=fun k:Nodes t => (MvPolynomial.X (Sum.inl k):R t)-C lam)
    (Finset.mem_univ n)
  have H:= congrArg (eval p) h
  change eval p (poleFactor t lam n*((MvPolynomial.X (Sum.inl n):R t)-C lam))=
    eval p (poleDen t lam) at H
  rw [map_mul,map_sub,eval_X,eval_C] at H
  change eval p (poleFactor t lam n)*(node t p n-lam)=_ at H
  calc
    _ = eval p (poleFactor t lam n)*
          ((node t p n-lam)*(node t p n-lam)⁻¹):= by
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr (hl n)),mul_one]
    _ = _:= by rw [← mul_assoc,H]
noncomputable def poleNumerator (t:H→ℕ) (lam:ℂ) :
    Matrix (Output t) (Input t) (R t) :=
  (inverseNumerator t).submatrix (rowIndex t 0) id *
    diagonal (poleFactor t lam) * poleInputPoly t
theorem eval_poleNumerator (t:H→ℕ) (p:Param t→ℂ)
    (hn:∀ n,node t p n≠0)
    (V:Matrix (Nodes t) (Nodes t) ℂ)
    (hV:V*evaluation t 0 (node t p) (weight t p)=1)
    (lam:ℂ) (hl:∀ n,node t p n≠lam) :
    (poleNumerator t lam).map (eval p)=
      (eval p (chartDet t)*eval p (poleDen t lam)) •
        (projection t 0 V*
          diagonal (fun n => (node t p n-lam)⁻¹)*
          columns t 0 (node t p) (weight t p)):= by
  classical
  have hA:((inverseNumerator t).submatrix (rowIndex t 0) id).map (eval p)=
      eval p (chartDet t) • projection t 0 V:= by
    ext o n
    exact congrArg (fun M:Matrix (Nodes t) (Nodes t) ℂ =>
      M (rowIndex t 0 o) n) (eval_inverseNumerator t p hn V hV)
  have hD:(diagonal (poleFactor t lam)).map (eval p)=
      eval p (poleDen t lam) • diagonal (fun n => (node t p n-lam)⁻¹):= by
    ext i j
    by_cases he:i=j
    · subst j
      simpa only [Matrix.map_apply,Matrix.diagonal_apply_eq,
        Matrix.smul_apply,smul_eq_mul] using eval_poleFactor t p lam hl i
    · simp [Matrix.map_apply,he]
  rw [poleNumerator,Matrix.map_mul,Matrix.map_mul,hA,hD,
    eval_poleInputPoly t p hn,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.smul_mul]
omit [DecidableEq H] in
theorem poleDen_nonzero (t:H→ℕ) (lam:ℂ):poleDen t lam≠0:= by
  let p:Param t→ℂ:= Sum.elim (fun _ => lam+1) (fun _ => 0)
  have hp:∀ n,node t p n≠lam:= by
    intro n h
    change lam+1=lam at h
    exact one_ne_zero (add_left_cancel (h.trans (add_zero lam).symm))
  intro hz
  apply eval_poleDen_ne_zero t p lam hp
  rw [hz,map_zero]
end Pole
end ResearchVerification.Friedland.RectH2.PolynomialRightChart
end
section
namespace ResearchVerification.Friedland.RectH2.CastlingIdentity
open Module
variable {E F:Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]
noncomputable def intersectionEquiv (A:E →ₗ[ℂ] F) (I:Submodule ℂ E) :
    LinearMap.ker (A.domRestrict I) ≃ₗ[ℂ]
      LinearMap.ker (I.mkQ.domRestrict (LinearMap.ker A)) where
  toFun x:= by
    have hA:A (x.val.val)=0:= LinearMap.mem_ker.mp x.property
    have hI:x.val.val ∈ LinearMap.ker I.mkQ:= by
      rw [Submodule.ker_mkQ]
      exact x.val.property
    exact ⟨⟨x.val.val,LinearMap.mem_ker.mpr hA⟩,
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hI)⟩
  invFun x:= by
    have hI:x.val.val ∈ LinearMap.ker I.mkQ :=
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)
    rw [Submodule.ker_mkQ] at hI
    exact ⟨⟨x.val.val,hI⟩,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.val.property)⟩
  left_inv x:= by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x:= by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_add' x y:= by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' c x:= by
    apply Subtype.ext
    apply Subtype.ext
    rfl
theorem fixed_rank_identity [FiniteDimensional ℂ E] (A:E →ₗ[ℂ] F) (I:Submodule ℂ E) :
    finrank ℂ (LinearMap.range (A.domRestrict I))+
      finrank ℂ (LinearMap.ker A) =
    finrank ℂ I+
      finrank ℂ (LinearMap.range (I.mkQ.domRestrict (LinearMap.ker A))):= by
  have h₁:= (A.domRestrict I).finrank_range_add_finrank_ker
  have h₂:= (I.mkQ.domRestrict (LinearMap.ker A)).finrank_range_add_finrank_ker
  have h₃:= (intersectionEquiv A I).finrank_eq
  omega
section FiniteCofactors
open Matrix
variable {N D M:Type} [Fintype N] [Fintype D] [DecidableEq D]
end FiniteCofactors
section AugmentedComposition
variable {X Y:Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
end AugmentedComposition
section KernelRank
open Matrix
variable {I N D:Type} [Fintype N] [Fintype D]
end KernelRank
section StructuredCofactors
open Matrix
open scoped BigOperators
variable {I N D:Type} [Fintype N]
variable {R:Type} [CommRing R]
variable [Fintype D] [DecidableEq D]
end StructuredCofactors
section InitialVandermondeBlock
open Matrix
open scoped BigOperators
end InitialVandermondeBlock
section FullInitialWitness
open Matrix
open scoped BigOperators
end FullInitialWitness
section InitialRelationWitness
open Matrix
open scoped BigOperators
end InitialRelationWitness
section InitialColumnRanks
open Matrix
open scoped BigOperators
end InitialColumnRanks
section ColumnwiseTransfer
open Matrix
open scoped BigOperators
end ColumnwiseTransfer
section PolynomialSpecialization
open Matrix
open scoped BigOperators
variable {R S:Type} [CommRing R] [CommRing S]
end PolynomialSpecialization
section StructuredTransfer
open Matrix MvPolynomial
open scoped BigOperators
end StructuredTransfer
section FreeWitnessPreparation
open Matrix MvPolynomial
open scoped BigOperators
end FreeWitnessPreparation
section FreeKroneckerReflection
open Matrix
open scoped BigOperators
end FreeKroneckerReflection
section FreeReflectionRanks
open Matrix
open scoped BigOperators
end FreeReflectionRanks
section ReflectionExistence
open Matrix
open scoped BigOperators
end ReflectionExistence
section ReflectionGenericWitness
open Matrix MvPolynomial
open scoped BigOperators
end ReflectionGenericWitness
end ResearchVerification.Friedland.RectH2.CastlingIdentity
end
section
namespace ResearchVerification.Friedland.RectH2.LinearRado
open Module
open scoped BigOperators
variable {I E:Type} [AddCommGroup E] [Module ℂ E]
def join (L:I→Submodule ℂ E) (s:Finset I):Submodule ℂ E :=
  ⨆ i ∈ s, L i
theorem le_join (L:I→Submodule ℂ E) {s:Finset I} {i:I}
    (hi:i ∈ s):L i ≤ join L s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)
theorem join_le (L:I→Submodule ℂ E) (s:Finset I)
    (P:Submodule ℂ E) (h:∀ i ∈ s, L i ≤ P):join L s ≤ P:= by
  exact iSup_le (fun _i => iSup_le (fun hi => h _i hi))
theorem join_mono (L:I→Submodule ℂ E) {s t:Finset I}
    (hst:s ⊆ t):join L s ≤ join L t :=
  join_le L s _ (fun _i hi => le_join L (hst hi))
theorem join_singleton [DecidableEq I] (L:I→Submodule ℂ E) (i:I) :
    join L {i} = L i:= by
  apply le_antisymm
  · apply join_le
    intro j hj
    rw [Finset.mem_singleton.mp hj]
  · exact le_join L (Finset.mem_singleton_self i)
theorem join_union [DecidableEq I] (L:I→Submodule ℂ E) (s t:Finset I) :
    join L (s ∪ t) = join L s ⊔ join L t:= by
  apply le_antisymm
  · apply join_le
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (le_join L hi).trans le_sup_left
    · exact (le_join L hi).trans le_sup_right
  · apply sup_le
    · exact join_mono L Finset.subset_union_left
    · exact join_mono L Finset.subset_union_right
theorem join_quotient (L:I→Submodule ℂ E) (s:Finset I)
    (P:Submodule ℂ E) :
    join (fun i => (L i).map P.mkQ) s = (join L s).map P.mkQ:= by
  simp only [join,Submodule.map_iSup]
theorem quotient_budget [FiniteDimensional ℂ E] (P T:Submodule ℂ E) :
    finrank ℂ (P ⊔ T:Submodule ℂ E) ≤
      finrank ℂ P + finrank ℂ (T.map P.mkQ):= by
  have H:= CastlingIdentity.fixed_rank_identity P.mkQ (P ⊔ T)
  rw [Submodule.ker_mkQ,LinearMap.range_domRestrict,
    Submodule.map_sup,Submodule.mkQ_map_self,bot_sup_eq] at H
  omega
def IndependentOn (s:Finset I) (f:I→E):Prop :=
  ∀ c:I→ℂ, (∑ i ∈ s, c i • f i)=0→∀ i ∈ s, c i=0
def Selection (L:I→Submodule ℂ E) (s:Finset I):Prop :=
  ∃ f:I→E, (∀ i ∈ s, f i ∈ L i) ∧ IndependentOn s f
def Hall (L:I→Submodule ℂ E) (s:Finset I):Prop :=
  ∀ t:Finset I, t ⊆ s→t.card ≤ finrank ℂ (join L t)
theorem merge_selection [DecidableEq I]
    (L:I→Submodule ℂ E) (s t:Finset I) (hd:Disjoint s t)
    (P:Submodule ℂ E)
    (f:I→E) (hf:∀ i ∈ s, f i ∈ L i)
    (hfP:∀ i ∈ s, f i ∈ P) (hfi:IndependentOn s f)
    (hg:Selection (fun i => (L i).map P.mkQ) t) :
    Selection L (s ∪ t):= by
  classical
  obtain ⟨g,hg, hgi⟩:= hg
  have hlift:∀ i ∈ t, ∃ v:E, v ∈ L i ∧ P.mkQ v=g i:= by
    intro i hi
    exact Submodule.mem_map.mp (hg i hi)
  choose v hv hq using hlift
  let g':I→E:= fun i => if hi:i ∈ t then v i hi else 0
  have hg'mem (i:I) (hi:i ∈ t):g' i ∈ L i:= by
    simpa only [g',dif_pos hi] using hv i hi
  have hg'q (i:I) (hi:i ∈ t):P.mkQ (g' i)=g i:= by
    simpa only [g',dif_pos hi] using hq i hi
  let w:I→E:= fun i => if i ∈ s then f i else g' i
  have hws (i:I) (hi:i ∈ s):w i=f i:= by simp [w,hi]
  have hwt (i:I) (hi:i ∈ t):w i=g' i:= by
    have hn:i ∉ s:= fun hs => Finset.disjoint_left.mp hd hs hi
    simp [w,hn]
  refine ⟨w,?_,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [hws i hi]
      exact hf i hi
    · rw [hwt i hi]
      exact hg'mem i hi
  · intro c hc
    rw [Finset.sum_union hd] at hc
    have hsEq :
        (∑ i ∈ s,c i • w i) = ∑ i ∈ s,c i • f i:= by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hws i hi]
    have htEq :
        (∑ i ∈ t,c i • w i) = ∑ i ∈ t,c i • g' i:= by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hwt i hi]
    rw [hsEq,htEq] at hc
    have hs0:P.mkQ (∑ i ∈ s,c i • f i)=0:= by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hz:P.mkQ (f i)=0:= by
        apply LinearMap.mem_ker.mp
        rw [Submodule.ker_mkQ]
        exact hfP i hi
      rw [map_smul,hz,smul_zero]
    have H:= congrArg P.mkQ hc
    rw [map_add,hs0,zero_add,map_zero,map_sum] at H
    have hquot:(∑ i ∈ t,c i • g i)=0:= by
      calc
        _ = ∑ i ∈ t,P.mkQ (c i • g' i):= by
          apply Finset.sum_congr rfl
          intro i hi
          rw [map_smul,hg'q i hi]
        _ = 0:= H
    have hct:= hgi c hquot
    have ht0:(∑ i ∈ t,c i • g' i)=0:= by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hct i hi,zero_smul]
    rw [ht0,add_zero] at hc
    have hcs:= hfi c hc
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hcs i hi
    · exact hct i hi
theorem rado_aux (I:Type) [DecidableEq I] (n:ℕ) :
    ∀ (E:Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (L:I→Submodule ℂ E) (s:Finset I),
      s.card=n→Hall L s→Selection L s:= by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ L s hn hall
    by_cases hs:s=∅
    · subst s
      refine ⟨fun _ => 0,?_,?_⟩
      · simp
      · simp [IndependentOn]
    have hsne:s.Nonempty:= Finset.nonempty_iff_ne_empty.mpr hs
    by_cases tight:∃ a:Finset I, a ⊆ s ∧ a.Nonempty ∧
        a.card<s.card ∧ finrank ℂ (join L a)=a.card
    · obtain ⟨a,ha,hane,hac,hat⟩:= tight
      let t:= s \ a
      let P:= join L a
      have htc:t.card<n:= by
        have H:= Finset.card_sdiff_add_card_eq_card ha
        have Hpos:= Finset.card_pos.mpr hane
        change t.card+a.card=s.card at H
        omega
      have hdis:Disjoint a t:= by
        apply Finset.disjoint_left.mpr
        intro i hi hit
        exact (Finset.mem_sdiff.mp hit).2 hi
      have hta:t ⊆ s:= fun i hi => (Finset.mem_sdiff.mp hi).1
      have hHa:Hall L a:= fun b hb => hall b (hb.trans ha)
      obtain ⟨f,hf,hfi⟩:= ih a.card (by omega) E L a rfl hHa
      have hP (i:I) (hi:i ∈ a):f i ∈ P :=
        le_join L hi (hf i hi)
      have hHq:Hall (fun i => (L i).map P.mkQ) t:= by
        intro b hb
        have hbS:b ⊆ s:= hb.trans hta
        have hdb:Disjoint a b:= by
          apply Finset.disjoint_left.mpr
          intro i hi hib
          exact (Finset.mem_sdiff.mp (hb hib)).2 hi
        have hU:= hall (a ∪ b) (Finset.union_subset ha hbS)
        rw [Finset.card_union_of_disjoint hdb,join_union] at hU
        have H:= quotient_budget P (join L b)
        change a.card+b.card ≤ finrank ℂ (P ⊔ join L b:Submodule ℂ E) at hU
        change finrank ℂ P=a.card at hat
        rw [join_quotient]
        omega
      have hq:= ih t.card htc (E ⧸ P) (fun i => (L i).map P.mkQ) t rfl hHq
      have hout:= merge_selection L a t hdis P f hf hP hfi hq
      have hu:a ∪ t=s:= by
        rw [Finset.union_comm]
        exact Finset.sdiff_union_of_subset ha
      rwa [hu] at hout
    · obtain ⟨i,hi⟩:= hsne
      let a:Finset I:= {i}
      let t:= s \ a
      have ha:a ⊆ s:= by
        intro j hj
        have hj':j=i:= Finset.mem_singleton.mp hj
        rwa [hj']
      have hapos:a.card=1:= by simp [a]
      have htc:t.card<n:= by
        have H:= Finset.card_sdiff_add_card_eq_card ha
        change t.card+a.card=s.card at H
        omega
      have hdis:Disjoint a t:= by
        apply Finset.disjoint_left.mpr
        intro j hj hjt
        exact (Finset.mem_sdiff.mp hjt).2 hj
      have hta:t ⊆ s:= fun j hj => (Finset.mem_sdiff.mp hj).1
      have hiL:= hall a ha
      change a.card ≤ finrank ℂ (join L {i}) at hiL
      rw [join_singleton,hapos] at hiL
      have hne:L i ≠ ⊥:= by
        intro hz
        rw [hz,finrank_bot] at hiL
        omega
      have hex:∃ x:E, x ∈ L i ∧ x ≠ 0:= by
        by_contra! h
        apply hne
        apply le_antisymm _ bot_le
        intro x hx
        rw [h x hx]
        exact Submodule.zero_mem _
      obtain ⟨x,hx,hx0⟩:= hex
      let P:= Submodule.span ℂ ({x}:Set E)
      have hPdim:finrank ℂ P=1:= finrank_span_singleton hx0
      let f:I→E:= fun _ => x
      have hf (j:I) (hj:j ∈ a):f j ∈ L j:= by
        have hji:j=i:= Finset.mem_singleton.mp hj
        simpa only [f,hji] using hx
      have hfP (j:I) (_hj:j ∈ a):f j ∈ P:= by
        change x ∈ Submodule.span ℂ ({x}:Set E)
        exact Submodule.subset_span (by simp)
      have hfi:IndependentOn a f:= by
        intro c hc j hj
        have hji:j=i:= Finset.mem_singleton.mp hj
        have hc':c i • x=0:= by simpa [a,f] using hc
        rw [hji]
        exact (smul_eq_zero.mp hc').resolve_right hx0
      have hHq:Hall (fun j => (L j).map P.mkQ) t:= by
        intro b hb
        by_cases hb0:b=∅
        · subst b
          simp
        have hbS:b ⊆ s:= hb.trans hta
        have hbc:b.card<s.card:= (Finset.card_le_card hb).trans_lt (by omega)
        have hbne:= Finset.nonempty_iff_ne_empty.mpr hb0
        have hB:= hall b hbS
        have hstrict:b.card<finrank ℂ (join L b):= by
          by_contra! hbad
          exact tight ⟨b,hbS,hbne,hbc,by omega⟩
        have H:= quotient_budget P (join L b)
        have hle:finrank ℂ (join L b) ≤ finrank ℂ
            (P ⊔ join L b:Submodule ℂ E):= Submodule.finrank_mono le_sup_right
        rw [join_quotient]
        omega
      have hq:= ih t.card htc (E ⧸ P) (fun j => (L j).map P.mkQ) t rfl hHq
      have hout:= merge_selection L a t hdis P f hf hfP hfi hq
      have hu:a ∪ t=s:= by
        rw [Finset.union_comm]
        exact Finset.sdiff_union_of_subset ha
      rwa [hu] at hout
theorem independent_representatives [DecidableEq I] [Fintype I]
    [FiniteDimensional ℂ E] (L:I→Submodule ℂ E)
    (h:∀ s:Finset I, s.card ≤ finrank ℂ (join L s)) :
    ∃ f:I→E, (∀ i, f i ∈ L i) ∧ LinearIndependent ℂ f:= by
  obtain ⟨f,hf,hfi⟩:= rado_aux I (Finset.univ:Finset I).card E L
    Finset.univ rfl (fun s _ => h s)
  refine ⟨f,fun i => hf i (Finset.mem_univ i),?_⟩
  exact Fintype.linearIndependent_iff.mpr
    (fun c hc i => hfi c hc i (Finset.mem_univ i))
end ResearchVerification.Friedland.RectH2.LinearRado
end
section
namespace ResearchVerification.Friedland.RectH2.SupportDimension
open Module
variable {I E W:Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup W] [Module ℂ W]
def supported (C:I→E →ₗ[ℂ] W) (s:Finset I):Submodule ℂ E where
  carrier:= {v | ∀ i, i ∉ s→C i v=0}
  zero_mem':= by simp
  add_mem':= by
    intro v w hv hw i hi
    rw [map_add,hv i hi,hw i hi,add_zero]
  smul_mem':= by
    intro a v hv i hi
    rw [map_smul,hv i hi,smul_zero]
theorem supported_mono (C:I→E →ₗ[ℂ] W) {s t:Finset I}
    (h:s ⊆ t):supported C s ≤ supported C t:= by
  intro v hv i hi
  exact hv i (fun hs => hi (h hs))
theorem supported_inter [DecidableEq I] (C:I→E →ₗ[ℂ] W)
    (s t:Finset I) :
    supported C (s ∩ t) = supported C s ⊓ supported C t:= by
  ext v
  change (∀ i, i ∉ s ∩ t→C i v=0) ↔
    (∀ i, i ∉ s→C i v=0) ∧ (∀ i, i ∉ t→C i v=0)
  constructor
  · intro h
    exact ⟨fun i hi => h i (fun H => hi (Finset.mem_inter.mp H).1),
      fun i hi => h i (fun H => hi (Finset.mem_inter.mp H).2)⟩
  · rintro ⟨hs,ht⟩ i hi
    by_cases h:i ∈ s
    · exact ht i (fun h' => hi (Finset.mem_inter.mpr ⟨h,h'⟩))
    · exact hs i h
theorem supported_sup_le [DecidableEq I] (C:I→E →ₗ[ℂ] W)
    (s t:Finset I) :
    supported C s ⊔ supported C t ≤ supported C (s ∪ t):= by
  apply sup_le
  · exact supported_mono C Finset.subset_union_left
  · exact supported_mono C Finset.subset_union_right
theorem supported_empty (C:I→E →ₗ[ℂ] W)
    (h:∀ v:E, (∀ i, C i v=0)→v=0) :
    supported C ∅ = ⊥:= by
  apply le_antisymm _ bot_le
  intro v hv
  have hz:v=0:= h v (fun i => hv i (by simp))
  rw [hz]
  exact Submodule.zero_mem _
theorem supported_univ [Fintype I] (C:I→E →ₗ[ℂ] W) :
    supported C Finset.univ = ⊤:= by
  apply top_unique
  intro v _ i hi
  exact (hi (Finset.mem_univ i)).elim
theorem supermodular [DecidableEq I] [FiniteDimensional ℂ E]
    (C:I→E →ₗ[ℂ] W) (s t:Finset I) :
    finrank ℂ (supported C s)+finrank ℂ (supported C t) ≤
      finrank ℂ (supported C (s ∪ t))+finrank ℂ (supported C (s ∩ t)):= by
  have H:= Submodule.finrank_sup_add_finrank_inf_eq
    (supported C s) (supported C t)
  rw [← supported_inter] at H
  have H':= Submodule.finrank_mono (supported_sup_le C s t)
  omega
theorem convex_of_symmetry [DecidableEq I] [Fintype I]
    [FiniteDimensional ℂ E]
    (C:I→E →ₗ[ℂ] W) (f:ℕ→ℕ)
    (hsym:∀ s:Finset I, finrank ℂ (supported C s)=f s.card)
    (k:ℕ) (hk:k+2 ≤ Fintype.card I) :
    2*f (k+1) ≤ f (k+2)+f k:= by
  obtain ⟨s,_,hsc⟩:= Finset.exists_subset_card_eq
    (s:=(Finset.univ:Finset I)) (n:=k) (by simpa using (show k ≤ Fintype.card I by omega))
  obtain ⟨i,_,hi⟩:= Finset.exists_mem_notMem_of_card_lt_card
    (s:=s) (t:=(Finset.univ:Finset I)) (by simp [hsc]; omega)
  let a:= insert i s
  have ha:a.card=k+1:= by rw [show a=insert i s from rfl,Finset.card_insert_of_notMem hi,hsc]
  obtain ⟨j,_,hj⟩:= Finset.exists_mem_notMem_of_card_lt_card
    (s:=a) (t:=(Finset.univ:Finset I)) (by simp [ha]; omega)
  have hji:j≠i:= by
    intro h
    apply hj
    simp [a,h]
  have hjs:j ∉ s:= fun h => hj (Finset.mem_insert_of_mem h)
  let b:= insert j s
  have hb:b.card=k+1:= by rw [show b=insert j s from rfl,Finset.card_insert_of_notMem hjs,hsc]
  have hI:a ∩ b=s:= by
    ext v
    simp only [a,b,Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨hv₁,hv₂⟩
      rcases hv₁ with h|h
      · rcases hv₂ with h'|h'
        · exact (hji (h'.symm.trans h)).elim
        · exact h'
      · exact h
    · intro h
      exact ⟨Or.inr h,Or.inr h⟩
  have hU:a ∪ b=insert j a:= by
    ext v
    simp only [a,b,Finset.mem_union,Finset.mem_insert]
    tauto
  have hUc:(a ∪ b).card=k+2:= by
    rw [hU,Finset.card_insert_of_notMem hj,ha]
  have hIc:(a ∩ b).card=k:= by rw [hI,hsc]
  have H:= supermodular C a b
  rw [hsym a,hsym b,hsym (a ∪ b),hsym (a ∩ b),ha,hb,hUc,hIc] at H
  omega
theorem convex_diagonal_bound (p:ℕ) (f:ℕ→ℕ)
    (h0:f 0=0) (hp:f p≤p)
    (hc:∀ k, k+2≤p→2*f (k+1)≤f (k+2)+f k)
    (k:ℕ) (hk:k≤p):f k≤k:= by
  have jump:∀ j, j+1 ≤ p→j+1 < f (j+1)→f j+2 ≤ f (j+1):= by
    intro j
    induction j with
    | zero =>
      intro _ hj
      omega
    | succ j ih =>
      intro hj hj'
      have H:= hc j (by omega)
      change 2*f (j+1) ≤ f (j+1+1)+f j at H
      by_cases ht:j+1 < f (j+1)
      · have H':= ih (by omega) ht
        omega
      · omega
  have next:∀ j, j+1 ≤ p→j < f j→j+1 < f (j+1):= by
    intro j
    cases j with
    | zero =>
      intro _ hj
      omega
    | succ j =>
      intro hj hj'
      have H:= jump j (by omega) hj'
      have H':= hc j (by omega)
      change 2*f (j+1) ≤ f (j+1+1)+f j at H'
      omega
  by_contra! h
  have prop:∀ d, k+d ≤ p→k+d < f (k+d):= by
    intro d
    induction d with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using h
    | succ d ih =>
      simp only [← Nat.add_assoc]
      intro hd
      exact next (k+d) hd (ih (by omega))
  have H:= prop (p-k) (by omega)
  rw [show k+(p-k)=p by omega] at H
  omega
theorem support_card_bound [DecidableEq I] [Fintype I]
    [FiniteDimensional ℂ E]
    (C:I→E →ₗ[ℂ] W) (f:ℕ→ℕ)
    (hinj:∀ v:E, (∀ i, C i v=0)→v=0)
    (hdim:finrank ℂ E≤Fintype.card I)
    (hsym:∀ s:Finset I, finrank ℂ (supported C s)=f s.card)
    (s:Finset I):finrank ℂ (supported C s) ≤ s.card:= by
  have h0:= hsym ∅
  rw [supported_empty C hinj,finrank_bot,Finset.card_empty] at h0
  have hp:= hsym Finset.univ
  rw [supported_univ,finrank_top,Finset.card_univ] at hp
  have hc:= convex_of_symmetry C f hsym
  have hp':f (Fintype.card I) ≤ Fintype.card I:= by
    rw [← hp]
    exact hdim
  rw [hsym s]
  exact convex_diagonal_bound (Fintype.card I) f h0.symm
    hp' hc s.card (Finset.card_le_univ s)
end ResearchVerification.Friedland.RectH2.SupportDimension
end
section
namespace ResearchVerification.Friedland.RectH2.DiagonalCompletion
open Module
open LinearRado SupportDimension
variable {I E W D F:Type}
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
def tests (C:I→E →ₗ[ℂ] W) (i:I):Submodule ℂ (Module.Dual ℂ E) :=
  LinearMap.range (C i).dualMap
theorem coannihilator_join [Fintype I] [DecidableEq I]
    (C:I→E →ₗ[ℂ] W) (s:Finset I) :
    (join (tests C) s).dualCoannihilator = supported C (Finset.univ \ s):= by
  classical
  ext v
  rw [Submodule.mem_dualCoannihilator]
  change (∀ φ ∈ join (tests C) s, φ v=0) ↔
    (∀ i, i ∉ Finset.univ \ s→C i v=0)
  constructor
  · intro h i hi
    have his:i ∈ s:= by
      by_contra hn
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hn⟩)
    apply (Module.forall_dual_apply_eq_zero_iff ℂ (C i v)).mp
    intro ell
    have hm:(C i).dualMap ell ∈ tests C i:= ⟨ell,rfl⟩
    exact h _ (le_join (tests C) his hm)
  · intro h
    let P:= LinearMap.ker (Module.Dual.eval ℂ E v)
    have hle:join (tests C) s ≤ P:= by
      apply join_le
      intro i hi φ hφ
      obtain ⟨ell,rfl⟩:= hφ
      apply LinearMap.mem_ker.mpr
      change ell (C i v)=0
      rw [h i (by simp [hi]),map_zero]
    intro φ hφ
    exact LinearMap.mem_ker.mp (hle hφ)
theorem test_rank_identity [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E]
    (C:I→E →ₗ[ℂ] W) (s:Finset I) :
    finrank ℂ (join (tests C) s) +
      finrank ℂ (supported C (Finset.univ \ s)) = finrank ℂ E:= by
  rw [← coannihilator_join]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _
section Dummy
variable [AddCommGroup F] [Module ℂ F] [AddCommGroup D] [Module ℂ D]
def augment (L:Submodule ℂ F):Submodule ℂ (F × D) where
  carrier:= {x | x.1 ∈ L}
  zero_mem':= L.zero_mem
  add_mem':= fun hx hy => L.add_mem hx hy
  smul_mem':= fun a _ hx => L.smul_mem a hx
theorem augment_join (L:I→Submodule ℂ F) (s:Finset I)
    (hs:s.Nonempty) :
    join (fun i => augment (D:=D) (L i)) s = augment (D:=D) (join L s):= by
  let P:= join (fun i => augment (D:=D) (L i)) s
  apply le_antisymm
  · apply join_le
    intro i hi v hv
    exact le_join L hi hv
  · intro v hv
    let inl:F →ₗ[ℂ] (F × D):= {
      toFun:= fun x => (x,0)
      map_add':= by intros; simp
      map_smul':= by intros; simp }
    have hle:join L s ≤ P.comap inl:= by
      apply join_le
      intro i hi x hx
      change (x,0) ∈ P
      exact le_join (fun i => augment (D:=D) (L i)) hi hx
    have h1:(v.1,0) ∈ P:= hle hv
    obtain ⟨i,hi⟩:= hs
    have h2:(0,v.2) ∈ P :=
      le_join (fun i => augment (D:=D) (L i)) hi (L i).zero_mem
    have h:= P.add_mem h1 h2
    simpa using h
noncomputable def augmentEquiv (L:Submodule ℂ F) :
    (L × D) ≃ₗ[ℂ] augment (D:=D) L where
  toFun x:= ⟨(x.1.val,x.2),x.1.property⟩
  invFun x:= (⟨x.val.1,x.property⟩,x.val.2)
  left_inv x:= by cases x; rfl
  right_inv x:= by cases x; rfl
  map_add' x y:= by apply Subtype.ext; rfl
  map_smul' a x:= by apply Subtype.ext; rfl
theorem augment_finrank [FiniteDimensional ℂ F] [FiniteDimensional ℂ D]
    (L:Submodule ℂ F) :
    finrank ℂ (augment (D:=D) L)=finrank ℂ L+finrank ℂ D:= by
  rw [← (augmentEquiv (D:=D) L).finrank_eq,Module.finrank_prod]
end Dummy
theorem separate_of_support_bound [Fintype I] [DecidableEq I]
    [FiniteDimensional ℂ E]
    (C:I→E →ₗ[ℂ] W)
    (hdim:finrank ℂ E≤Fintype.card I)
    (hcap:∀ s:Finset I, finrank ℂ (supported C s) ≤ s.card) :
    ∃ ell:I→Module.Dual ℂ W,
      ∀ v:E, (∀ i, ell i (C i v)=0)→v=0:= by
  classical
  let d:= Fintype.card I-finrank ℂ E
  let D₀:= Fin d→ℂ
  let L:= tests C
  have hd:finrank ℂ D₀=d:= by simp [D₀,Module.finrank_fintype_fun_eq_card]
  have hHall:∀ s:Finset I, s.card ≤ finrank ℂ
      (join (fun i => augment (D:=D₀) (L i)) s):= by
    intro s
    by_cases hs:s=∅
    · subst s
      simp
    rw [augment_join L s (Finset.nonempty_iff_ne_empty.mpr hs),augment_finrank,hd]
    have hR:= test_rank_identity C s
    have hS:= hcap (Finset.univ \ s)
    have hc:(Finset.univ \ s).card+s.card=Fintype.card I:= by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
    change finrank ℂ (join L s)+finrank ℂ (supported C (Finset.univ \ s))=finrank ℂ E at hR
    dsimp [d]
    omega
  obtain ⟨g,hg,hgi⟩:= independent_representatives
    (fun i => augment (D:=D₀) (L i)) hHall
  have hfull:Fintype.card I=finrank ℂ (Module.Dual ℂ E × D₀):= by
    rw [Module.finrank_prod,Subspace.dual_finrank_eq,hd]
    dsimp [d]
    omega
  have hb:= hgi.span_eq_top_of_card_eq_finrank' hfull
  have hrow (i:I):∃ ell:Module.Dual ℂ W, (C i).dualMap ell=(g i).1:= by
    have H:= hg i
    change (g i).1 ∈ LinearMap.range (C i).dualMap at H
    exact H
  choose ell hell using hrow
  refine ⟨ell,?_⟩
  intro v hv
  let ev:(Module.Dual ℂ E × D₀) →ₗ[ℂ] ℂ:= {
    toFun:= fun a => a.1 v
    map_add':= by intros; rfl
    map_smul':= by intros; rfl }
  have hz:Submodule.span ℂ (Set.range g) ≤ LinearMap.ker ev:= by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (g i).1 v=0
    rw [← hell i]
    exact hv i
  rw [hb] at hz
  apply (Module.forall_dual_apply_eq_zero_iff ℂ v).mp
  intro φ
  have h:(φ, (0:D₀)) ∈ LinearMap.ker ev:= hz (Submodule.mem_top)
  exact LinearMap.mem_ker.mp h
theorem symmetric_diagonal_completion [Fintype I] [DecidableEq I]
    [FiniteDimensional ℂ E]
    (C:I→E →ₗ[ℂ] W) (f:ℕ→ℕ)
    (hinj:∀ v:E, (∀ i, C i v=0)→v=0)
    (hdim:finrank ℂ E≤Fintype.card I)
    (hsym:∀ s:Finset I, finrank ℂ (supported C s)=f s.card) :
    ∃ ell:I→Module.Dual ℂ W,
      ∀ v:E, (∀ i, ell i (C i v)=0)→v=0 :=
  separate_of_support_bound C hdim (support_card_bound C f hinj hdim hsym)
end ResearchVerification.Friedland.RectH2.DiagonalCompletion
end
section
namespace ResearchVerification.Friedland.RectH2.RightChartPermutation
open Matrix WeightedMoments
open scoped BigOperators
variable {G H:Type} [Fintype H] [DecidableEq H]
abbrev Nodes (t:H→ℕ):= Index t 0
omit [Fintype H] [DecidableEq H] in
theorem evaluation_permute (t:H→ℕ)
    (x:Nodes t→ℂ) (β:Nodes t→H→ℂ)
    (σ:Equiv.Perm (Nodes t)) :
    evaluation t 0 (x ∘ σ) (β ∘ σ) =
      (evaluation t 0 x β).submatrix σ id:= by
  rfl
theorem inverse_permute (t:H→ℕ)
    (x:Nodes t→ℂ) (β:Nodes t→H→ℂ)
    (V:Matrix (Nodes t) (Nodes t) ℂ)
    (hV:V * evaluation t 0 x β = 1)
    (σ:Equiv.Perm (Nodes t)) :
    V.submatrix id σ * evaluation t 0 (x ∘ σ) (β ∘ σ) = 1:= by
  classical
  ext i j
  rw [evaluation_permute]
  change (∑ n:Nodes t, V i (σ n) * evaluation t 0 x β (σ n) j) = _
  rw [Equiv.sum_comp σ (fun n => V i n * evaluation t 0 x β n j)]
  exact congrFun (congrFun hV i) j
omit [DecidableEq H] in
theorem diagonal_permute (s:G→ℕ) (t:H→ℕ)
    (x:Nodes t→ℂ) (B:Matrix (Output t) (Nodes t) ℂ)
    (A:Matrix (Input s) (Output t) ℂ)
    (σ:Equiv.Perm (Nodes t)) :
    DiagonalEvaluation.diagonalArray s t (x ∘ σ) (B.submatrix id σ) A =
      (DiagonalEvaluation.diagonalArray s t x B A).submatrix id σ:= by
  rfl
omit [Fintype H] [DecidableEq H] in
theorem projection_permute (t:H→ℕ)
    (V:Matrix (Nodes t) (Nodes t) ℂ) (σ:Equiv.Perm (Nodes t)) :
    projection t 0 (V.submatrix id σ) = (projection t 0 V).submatrix id σ:= by
  rfl
omit [DecidableEq H] in
theorem actual_diagonal_permute (s:G→ℕ) (t:H→ℕ)
    (x:Nodes t→ℂ) (V:Matrix (Nodes t) (Nodes t) ℂ)
    (A:Matrix (Input s) (Output t) ℂ) (σ:Equiv.Perm (Nodes t)) :
    DiagonalEvaluation.diagonalArray s t (x ∘ σ)
        (projection t 0 (V.submatrix id σ)) A =
      (DiagonalEvaluation.diagonalArray s t x (projection t 0 V) A).submatrix id σ:= by
  rw [projection_permute,diagonal_permute]
section Support
variable {I E W:Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup W] [Module ℂ W]
theorem supported_permute (C:I→E →ₗ[ℂ] W)
    (σ:Equiv.Perm I) (S:Finset I) :
    SupportDimension.supported (C ∘ σ) S =
      SupportDimension.supported C (S.map σ.toEmbedding):= by
  classical
  ext v
  change (∀ i, i ∉ S→C (σ i) v=0) ↔
    (∀ j, j ∉ S.map σ.toEmbedding→C j v=0)
  constructor
  · intro h j hj
    have hi:σ.symm j ∉ S:= by
      intro hm
      exact hj (Finset.mem_map.mpr ⟨σ.symm j,hm,σ.apply_symm_apply j⟩)
    simpa only [σ.apply_symm_apply] using h (σ.symm j) hi
  · intro h i hi
    apply h (σ i)
    intro hm
    obtain ⟨j,hj,he⟩:= Finset.mem_map.mp hm
    have hj':j=i:= σ.injective he
    exact hi (hj' ▸ hj)
theorem support_finrank_permute (C:I→E →ₗ[ℂ] W)
    (σ:Equiv.Perm I) (S:Finset I) :
    Module.finrank ℂ (SupportDimension.supported (C ∘ σ) S) =
      Module.finrank ℂ (SupportDimension.supported C (S.map σ.toEmbedding)):= by
  rw [supported_permute]
end Support
end ResearchVerification.Friedland.RectH2.RightChartPermutation
end
section
namespace ResearchVerification.Friedland.RectH2.SupportRankBridge
open Module Matrix MvPolynomial
variable {I W E P J:Type}
variable [AddCommGroup E] [Module ℂ E]
noncomputable def outsideMap (C₀:I→E →ₗ[ℂ] (W→ℂ)) (S:Finset I) :
    E →ₗ[ℂ] (I × W→ℂ):= by
  classical
  exact {
    toFun:= fun v i => if i.1 ∈ S then 0 else C₀ i.1 v i.2
    map_add':= by
      intro v w
      funext i
      by_cases hi:i.1 ∈ S <;> simp [hi]
    map_smul':= by
      intro c v
      funext i
      by_cases hi:i.1 ∈ S <;> simp [hi] }
theorem outside_ker (C₀:I→E →ₗ[ℂ] (W→ℂ)) (S:Finset I) :
    LinearMap.ker (outsideMap C₀ S) = SupportDimension.supported C₀ S:= by
  classical
  ext v
  rw [LinearMap.mem_ker]
  change (outsideMap C₀ S) v = 0 ↔ ∀ i, i ∉ S→C₀ i v=0
  constructor
  · intro h i hi
    funext w
    have H:= congrFun h (i,w)
    simpa [outsideMap,hi] using H
  · intro h
    funext q
    by_cases hq:q.1 ∈ S
    · simp [outsideMap,hq]
    · simp [outsideMap,hq,h q.1 hq]
section Rank
variable [FiniteDimensional ℂ E] [Fintype I] [Fintype W]
  [DecidableEq I] [DecidableEq W] [Fintype J] [DecidableEq J]
omit [DecidableEq I] [DecidableEq W] in
theorem support_rank_identity (b:Basis J ℂ E)
    (C₀:I→E →ₗ[ℂ] (W→ℂ)) (S:Finset I) :
    let A:= LinearMap.toMatrix b (Pi.basisFun ℂ (I × W)) (outsideMap C₀ S)
    A.rank + finrank ℂ (SupportDimension.supported C₀ S) = finrank ℂ E:= by
  classical
  dsimp only
  rw [Matrix.rank_eq_finrank_range_toLin _
      (Pi.basisFun ℂ (I × W)) b,Matrix.toLin_toMatrix,← outside_ker]
  exact (outsideMap C₀ S).finrank_range_add_finrank_ker
omit [DecidableEq I] [DecidableEq W] in
theorem cleared_support_rank (b:Basis J ℂ E)
    (C₀:I→E →ₗ[ℂ] (W→ℂ)) (S:Finset I)
    (M:Matrix (I × W) J ℂ) (d:ℂ) (hd:d≠0)
    (hM:M = d • LinearMap.toMatrix b (Pi.basisFun ℂ (I × W))
      (outsideMap C₀ S)) :
    M.rank + finrank ℂ (SupportDimension.supported C₀ S) = finrank ℂ E:= by
  classical
  rw [hM,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd)]
  exact support_rank_identity b C₀ S
omit [FiniteDimensional ℂ E] [DecidableEq I] [DecidableEq W] [DecidableEq J] in
theorem simultaneous_support_minima
    (C₀:(P→ℂ)→I→E →ₗ[ℂ] (W→ℂ))
    (M:Finset I→Matrix (I × W) J (MvPolynomial P ℂ))
    (Q:MvPolynomial P ℂ) (hQ:Q≠0)
    (hidentity:∀ (x:P→ℂ), eval x Q≠0→∀ S:Finset I,
      ((M S).map (eval x)).rank +
        finrank ℂ (SupportDimension.supported (C₀ x) S) = finrank ℂ E) :
    ∃ x:P→ℂ, eval x Q≠0 ∧
      ∀ (y:P→ℂ), eval y Q≠0→∀ S:Finset I,
        finrank ℂ (SupportDimension.supported (C₀ x) S) ≤
          finrank ℂ (SupportDimension.supported (C₀ y) S):= by
  classical
  obtain ⟨x,hx,hmax⟩:= GenericRankOpen.simultaneous_maximal_ranks M Q hQ
  refine ⟨x,hx,?_⟩
  intro y hy S
  have H₁:= hidentity x hx S
  have H₂:= hidentity y hy S
  have H₃:= hmax S y
  omega
end Rank
section RepairedSupport
noncomputable def restrictedSupportEquiv
    (K:Submodule ℂ E) (C₀:I→E →ₗ[ℂ] (W→ℂ)) (S:Finset I) :
    SupportDimension.supported (fun i => (C₀ i).comp K.subtype) S ≃ₗ[ℂ]
      ↥(K ⊓ SupportDimension.supported C₀ S) where
  toFun v:= ⟨v.val.val,⟨v.val.property,v.property⟩⟩
  invFun v:= ⟨⟨v.val,v.property.1⟩,v.property.2⟩
  left_inv v:= by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv v:= by
    apply Subtype.ext
    rfl
  map_add' v w:= by
    apply Subtype.ext
    rfl
  map_smul' c v:= by
    apply Subtype.ext
    rfl
noncomputable def combinedMap {F:Type}
    (A:E →ₗ[ℂ] (F→ℂ))
    (C₀:I→E →ₗ[ℂ] (W→ℂ)) (S:Finset I)
    (d₁ d₂:ℂ):E →ₗ[ℂ] (F ⊕ (I × W)→ℂ) where
  toFun v:= Sum.elim (fun i => d₁*A v i) (fun j => d₂*outsideMap C₀ S v j)
  map_add' v w:= by
    funext q
    cases q <;> simp [map_add,Pi.add_apply,mul_add]
  map_smul' c v:= by
    funext q
    cases q <;> simp [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]
theorem combined_ker {F:Type}
    (A:E →ₗ[ℂ] (F→ℂ))
    (C₀:I→E →ₗ[ℂ] (W→ℂ)) (S:Finset I)
    (d₁ d₂:ℂ) (h₁:d₁≠0) (h₂:d₂≠0) :
    LinearMap.ker (combinedMap A C₀ S d₁ d₂)=
      LinearMap.ker A ⊓ SupportDimension.supported C₀ S:= by
  ext v
  change combinedMap A C₀ S d₁ d₂ v=0 ↔
    v ∈ LinearMap.ker A ∧ v ∈ SupportDimension.supported C₀ S
  rw [← outside_ker C₀ S,LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    constructor
    · funext i
      have he:d₁*A v i=0:= congrFun h (.inl i)
      exact (mul_eq_zero.mp he).resolve_left h₁
    · funext j
      have he:d₂*outsideMap C₀ S v j=0:= congrFun h (.inr j)
      exact (mul_eq_zero.mp he).resolve_left h₂
  · rintro ⟨ha,hc⟩
    funext q
    cases q <;> simp [combinedMap,ha,hc]
theorem cleared_combined_rank {F:Type}
    [Fintype F] [Fintype I] [Fintype W] [Fintype J] [DecidableEq J]
    [FiniteDimensional ℂ E]
    (b:Basis J ℂ E) (A:E →ₗ[ℂ] (F→ℂ))
    (C₀:I→E →ₗ[ℂ] (W→ℂ)) (S:Finset I)
    (U:Matrix F J ℂ) (V:Matrix (I × W) J ℂ)
    (d₁ d₂:ℂ) (h₁:d₁≠0) (h₂:d₂≠0)
    (hU:U=d₁ • LinearMap.toMatrix b (Pi.basisFun ℂ F) A)
    (hV:V=d₂ • LinearMap.toMatrix b (Pi.basisFun ℂ (I × W))
      (outsideMap C₀ S)) :
    (FiniteDeformation.stack U V).rank +
      finrank ℂ ↥(LinearMap.ker A ⊓ SupportDimension.supported C₀ S)=
        finrank ℂ E:= by
  classical
  let T:= combinedMap A C₀ S d₁ d₂
  have hM:FiniteDeformation.stack U V =
      LinearMap.toMatrix b (Pi.basisFun ℂ (F ⊕ (I × W))) T:= by
    ext q j
    cases q with
    | inl i =>
      change U i j=_
      rw [hU,Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply]
      simp [Pi.basisFun_repr,T,combinedMap]
    | inr i =>
      change V i j=_
      rw [hV,Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply,
        LinearMap.toMatrix_apply]
      simp [Pi.basisFun_repr,T,combinedMap]
  rw [hM,Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ _) b,
    Matrix.toLin_toMatrix,← combined_ker A C₀ S d₁ d₂ h₁ h₂]
  exact T.finrank_range_add_finrank_ker
end RepairedSupport
end ResearchVerification.Friedland.RectH2.SupportRankBridge
end
section
namespace ResearchVerification.Friedland.RectH2.GroupedPathKernel
open Matrix Module WeightedMoments ActualPathBlocks
open scoped BigOperators
variable {G H:Type} [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]
noncomputable def pairedLin (s:G→ℕ) (t:H→ℕ) :
    Matrix (Input s) (Output t) ℂ →ₗ[ℂ] Matrix (Output s) (Input t) ℂ where
  toFun:= paired s t
  map_add' X Y:= by
    simp only [paired,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' c X:= by
    simp only [paired,Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]
noncomputable def blockKernelEquiv (s:G→ℕ) (t:H→ℕ) :
    LinearMap.ker (pairedLin s t) ≃ₗ[ℂ]
      (∀ g:G, ∀ h:H,
        LinearMap.ker (CanonicalMatrix.pair (t h) (s g)).mulVecLin) where
  toFun X g h :=
    ⟨block s t X.val g h,
      LinearMap.mem_ker.mpr
        ((paired_zero_iff s t X.val).mp (LinearMap.mem_ker.mp X.property) g h)⟩
  invFun Z:= ⟨fun i j => (Z i.1 j.1).val (j.2,i.2), by
    apply LinearMap.mem_ker.mpr
    change paired s t (fun i j => (Z i.1 j.1).val (j.2,i.2))=0
    apply (paired_zero_iff s t _).mpr
    intro g h
    exact LinearMap.mem_ker.mp (Z g h).property⟩
  left_inv X:= by
    apply Subtype.ext
    funext i j
    cases i
    cases j
    rfl
  right_inv Z:= by
    funext g h
    apply Subtype.ext
    rfl
  map_add' X Y:= by
    funext g h
    apply Subtype.ext
    rfl
  map_smul' c X:= by
    funext g h
    apply Subtype.ext
    rfl
theorem grouped_kernel_dimension (s:G→ℕ) (t:H→ℕ) :
    finrank ℂ (LinearMap.ker (pairedLin s t)) =
      ∑ g:G, ∑ h:H, (s g-t h):= by
  rw [(blockKernelEquiv s t).finrank_eq]
  simp only [Module.finrank_pi_fintype,PathDimensions.kernel_dimension]
theorem grouped_kernel_dimension_of_reverse (s:G→ℕ) (t:H→ℕ)
    (h:∀ (g:G) (j:H), t j ≤ s g) :
    finrank ℂ (LinearMap.ker (pairedLin s t)) +
        Fintype.card G * (∑ j:H,t j) =
      Fintype.card H * (∑ g:G,s g):= by
  rw [grouped_kernel_dimension]
  calc
    (∑ g:G, ∑ j:H, (s g-t j)) + Fintype.card G * (∑ j:H,t j) =
        ∑ g:G, ((∑ j:H, (s g-t j)) + (∑ j:H,t j)):= by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_const]
    _ = ∑ g:G, ∑ j:H, s g:= by
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (h g j))
    _ = Fintype.card H * (∑ g:G,s g):= by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp [Finset.sum_const]
section SecondaryShapes
open scoped BigOperators
end SecondaryShapes
end ResearchVerification.Friedland.RectH2.GroupedPathKernel
end
section
namespace ResearchVerification.Friedland.RectH2.ActualSupportRank
open Matrix Module WeightedMoments PolynomialRightChart
open scoped BigOperators
variable {G H:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]
noncomputable abbrev Residual (s:G→ℕ) (t:H→ℕ) :=
  LinearMap.ker (GroupedPathKernel.pairedLin s t)
abbrev BasisIndex (s:G→ℕ) (t:H→ℕ) :=
  Fin (finrank ℂ (Residual s t))
noncomputable def residualBasis (s:G→ℕ) (t:H→ℕ) :
    Basis (BasisIndex s t) ℂ (Residual s t) :=
  Module.finBasis ℂ (Residual s t)
noncomputable def columnMap (s:G→ℕ) (t:H→ℕ)
    (x:Nodes t→ℂ) (V:Matrix (Nodes t) (Nodes t) ℂ)
    (n:Nodes t):Residual s t →ₗ[ℂ] (G→ℂ) where
  toFun A g:= DiagonalEvaluation.diagonalArray s t x
    (projection t 0 V) A.val g n
  map_add' A B:= by
    funext g
    change DiagonalEvaluation.diagonalArray s t x (projection t 0 V)
        (A.val+B.val) g n =
      DiagonalEvaluation.diagonalArray s t x (projection t 0 V) A.val g n +
      DiagonalEvaluation.diagonalArray s t x (projection t 0 V) B.val g n
    simp only [DiagonalEvaluation.diagonalArray,Matrix.add_mul,
      Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c A:= by
    funext g
    change DiagonalEvaluation.diagonalArray s t x (projection t 0 V)
        (c • A.val) g n =
      c * DiagonalEvaluation.diagonalArray s t x (projection t 0 V) A.val g n
    simp only [DiagonalEvaluation.diagonalArray,Matrix.smul_mul,
      Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
noncomputable def supportMatrix (s:G→ℕ) (t:H→ℕ)
    (S:Finset (Nodes t)) :
    Matrix (Nodes t × G) (BasisIndex s t) (R t) :=
  fun i j => if i.1 ∈ S then 0 else
    diagonalNumerator s t ((residualBasis s t j).val) i.2 i.1
theorem eval_supportMatrix (s:G→ℕ) (t:H→ℕ)
    (p:Param t→ℂ) (hn:∀ n, node t p n ≠ 0)
    (V:Matrix (Nodes t) (Nodes t) ℂ)
    (hV:V * evaluation t 0 (node t p) (weight t p) = 1)
    (S:Finset (Nodes t)) :
    (supportMatrix s t S).map (MvPolynomial.eval p) =
      MvPolynomial.eval p (chartDet t) •
        LinearMap.toMatrix (residualBasis s t)
          (Pi.basisFun ℂ (Nodes t × G))
          (SupportRankBridge.outsideMap (columnMap s t (node t p) V) S):= by
  classical
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply]
  have h:MvPolynomial.eval p
      (diagonalNumerator s t ((residualBasis s t j).val) i.2 i.1) =
    MvPolynomial.eval p (chartDet t) *
      DiagonalEvaluation.diagonalArray s t (node t p) (projection t 0 V)
        ((residualBasis s t j).val) i.2 i.1 :=
    congrFun (congrFun (eval_diagonalNumerator s t p hn V hV
      ((residualBasis s t j).val)) i.2) i.1
  by_cases hi:i.1 ∈ S
  · simp [supportMatrix,SupportRankBridge.outsideMap,hi]
  · simp [supportMatrix,SupportRankBridge.outsideMap,columnMap,hi,h]
theorem actual_support_rank (s:G→ℕ) (t:H→ℕ)
    (p:Param t→ℂ) (hn:∀ n, node t p n ≠ 0)
    (V:Matrix (Nodes t) (Nodes t) ℂ)
    (hV:V * evaluation t 0 (node t p) (weight t p) = 1)
    (hD:MvPolynomial.eval p (chartDet t)≠0) (S:Finset (Nodes t)) :
    ((supportMatrix s t S).map (MvPolynomial.eval p)).rank +
      finrank ℂ (SupportDimension.supported (columnMap s t (node t p) V) S) =
        finrank ℂ (Residual s t):= by
  exact SupportRankBridge.cleared_support_rank
    (residualBasis s t) (columnMap s t (node t p) V) S
    ((supportMatrix s t S).map (MvPolynomial.eval p))
    (MvPolynomial.eval p (chartDet t)) hD
    (eval_supportMatrix s t p hn V hV S)
theorem exists_injective_columns (s:G→ℕ) (t:H→ℕ)
    (hcap:∀ (g:G) (h:H), s g-t h≤3*t h+1) :
    ∃ x:Nodes t→ℂ, (∀ n,x n≠0) ∧ Function.Injective x ∧
      ∃ V:Matrix (Nodes t) (Nodes t) ℂ,
        V * LagrangeRightChart.chart t x=1 ∧
        ∀ A:Residual s t, (∀ n, columnMap s t x V n A=0)→A=0:= by
  obtain ⟨x,hn,hi,V,hV,hdet⟩:= LagrangeRightChart.exists_actual_right_detector s t hcap
  refine ⟨x,hn,hi,V,hV,?_⟩
  intro A hA
  apply Subtype.ext
  apply hdet A.val (LinearMap.mem_ker.mp A.property)
  ext g n
  exact congrFun (hA n) g
end ResearchVerification.Friedland.RectH2.ActualSupportRank
end
section
namespace ResearchVerification.Friedland.RectH2.RegularRightChart
open Matrix WeightedMoments PolynomialRightChart MvPolynomial
open scoped BigOperators
variable {H:Type}
def permuteParams (t:H→ℕ) (p:Param t→ℂ)
    (σ:Equiv.Perm (Nodes t)):Param t→ℂ :=
  Sum.elim (node t p ∘ σ) (fun q => weight t p (σ q.1) q.2)
theorem node_permute (t:H→ℕ) (p:Param t→ℂ)
    (σ:Equiv.Perm (Nodes t)) :
    node t (permuteParams t p σ) = node t p ∘ σ:= rfl
theorem weight_permute (t:H→ℕ) (p:Param t→ℂ)
    (σ:Equiv.Perm (Nodes t)) :
    weight t (permuteParams t p σ) = weight t p ∘ σ:= rfl
section Regularity
variable [Fintype H] [DecidableEq H]
noncomputable def nodeGood (t:H→ℕ):R t :=
  ∏ n:Nodes t, MvPolynomial.X (.inl n) *
    (∏ k ∈ Finset.univ.erase n,
      (MvPolynomial.X (.inl n) - MvPolynomial.X (.inl k)))
theorem eval_nodeGood (t:H→ℕ) (p:Param t→ℂ) :
    eval p (nodeGood t) ≠ 0 ↔
      (∀ n, node t p n≠0) ∧ Function.Injective (node t p):= by
  classical
  unfold nodeGood
  simp only [map_prod,map_mul,map_sub,eval_X]
  change (∏ n:Nodes t, node t p n *
    (∏ k ∈ Finset.univ.erase n, (node t p n-node t p k))) ≠ 0 ↔ _
  constructor
  · intro h
    have hp (n:Nodes t):= (Finset.prod_ne_zero_iff.mp h) n (Finset.mem_univ n)
    refine ⟨fun n => (mul_ne_zero_iff.mp (hp n)).1,?_⟩
    intro n k he
    by_contra hne
    have hk:k ∈ Finset.univ.erase n :=
      Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ k⟩
    exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (hp n)).2)
      k hk (sub_eq_zero.mpr he)
  · rintro ⟨hn,hi⟩
    apply Finset.prod_ne_zero_iff.mpr
    intro n _
    apply mul_ne_zero (hn n)
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    apply sub_ne_zero.mpr
    intro he
    exact (Finset.mem_erase.mp hk).1 (hi he).symm
theorem nodeGood_nonzero (t:H→ℕ):nodeGood t≠0:= by
  classical
  obtain ⟨x,hn,hcube,_⟩:= LagrangeRightChart.exists_global_nodes t
  let p:Param t→ℂ:= Sum.elim x (fun _ => 0)
  have hi:Function.Injective x:= fun _ _ h => hcube (congrArg (fun z:ℂ => z^3) h)
  have h:eval p (nodeGood t)≠0:= (eval_nodeGood t p).mpr ⟨hn,hi⟩
  intro hz
  apply h
  rw [hz,map_zero]
noncomputable def regularPoly (t:H→ℕ):R t :=
  chartDet t * nodeGood t
theorem regularPoly_nonzero (t:H→ℕ):regularPoly t≠0 :=
  mul_ne_zero (chartDet_nonzero t) (nodeGood_nonzero t)
theorem regular_iff (t:H→ℕ) (p:Param t→ℂ) :
    eval p (regularPoly t)≠0 ↔
      (∀ n,node t p n≠0) ∧ Function.Injective (node t p) ∧
        (evaluation t 0 (node t p) (weight t p)).det≠0:= by
  classical
  unfold regularPoly
  rw [map_mul,mul_ne_zero_iff,eval_nodeGood]
  constructor
  · rintro ⟨hD,hn,hi⟩
    rw [eval_chartDet,eval_polyChart t p hn,Matrix.det_mul] at hD
    exact ⟨hn,hi,(mul_ne_zero_iff.mp hD).2⟩
  · rintro ⟨hn,hi,hE⟩
    refine ⟨?_,hn,hi⟩
    rw [eval_chartDet,eval_polyChart t p hn,Matrix.det_mul]
    apply mul_ne_zero _ hE
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun n _ => hn n)
noncomputable def canonicalInverse (t:H→ℕ) (p:Param t→ℂ) :
    Matrix (Nodes t) (Nodes t) ℂ :=
  (evaluation t 0 (node t p) (weight t p))⁻¹
theorem canonical_left_inverse (t:H→ℕ) (p:Param t→ℂ)
    (hp:eval p (regularPoly t)≠0) :
    canonicalInverse t p * evaluation t 0 (node t p) (weight t p)=1:= by
  have hD:= ((regular_iff t p).mp hp).2.2
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD)
theorem canonical_unique (t:H→ℕ) (p:Param t→ℂ)
    (hp:eval p (regularPoly t)≠0)
    (V:Matrix (Nodes t) (Nodes t) ℂ)
    (hV:V * evaluation t 0 (node t p) (weight t p)=1) :
    V=canonicalInverse t p:= by
  let E:= evaluation t 0 (node t p) (weight t p)
  have hE:E * canonicalInverse t p=1 :=
    Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr ((regular_iff t p).mp hp).2.2)
  calc
    V = V*(E*canonicalInverse t p):= by rw [hE,Matrix.mul_one]
    _ = (V*E)*canonicalInverse t p:= by rw [Matrix.mul_assoc]
    _ = canonicalInverse t p:= by rw [show V*E=1 from hV,Matrix.one_mul]
theorem regular_permute (t:H→ℕ) (p:Param t→ℂ)
    (hp:eval p (regularPoly t)≠0) (σ:Equiv.Perm (Nodes t)) :
    eval (permuteParams t p σ) (regularPoly t)≠0:= by
  obtain ⟨hn,hi,_⟩:= (regular_iff t p).mp hp
  apply (regular_iff t (permuteParams t p σ)).mpr
  rw [node_permute,weight_permute]
  refine ⟨fun n => hn (σ n),hi.comp σ.injective,?_⟩
  exact Matrix.det_ne_zero_of_left_inverse
    (RightChartPermutation.inverse_permute t (node t p) (weight t p)
      (canonicalInverse t p) (canonical_left_inverse t p hp) σ)
theorem canonical_inverse_permute (t:H→ℕ) (p:Param t→ℂ)
    (hp:eval p (regularPoly t)≠0) (σ:Equiv.Perm (Nodes t)) :
    canonicalInverse t (permuteParams t p σ) =
      (canonicalInverse t p).submatrix id σ:= by
  symm
  apply canonical_unique t (permuteParams t p σ) (regular_permute t p hp σ)
  rw [node_permute,weight_permute]
  exact RightChartPermutation.inverse_permute t (node t p) (weight t p)
    (canonicalInverse t p) (canonical_left_inverse t p hp) σ
theorem pole_moment_permute (t:H→ℕ) (p:Param t→ℂ)
    (hp:eval p (regularPoly t)≠0) (σ:Equiv.Perm (Nodes t)) (lam:ℂ) :
    projection t 0 (canonicalInverse t (permuteParams t p σ))*
      diagonal (fun n => (node t (permuteParams t p σ) n-lam)⁻¹)*
      columns t 0 (node t (permuteParams t p σ)) (weight t (permuteParams t p σ))=
    projection t 0 (canonicalInverse t p)*
      diagonal (fun n => (node t p n-lam)⁻¹)*
      columns t 0 (node t p) (weight t p):= by
  classical
  rw [canonical_inverse_permute t p hp σ,node_permute,weight_permute]
  ext o i
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,projection,columns,Matrix.submatrix_apply,
    id_eq,Function.comp_apply,evaluation]
  exact Equiv.sum_comp σ (fun n =>
    canonicalInverse t p (rowIndex t 0 o) n*(node t p n-lam)⁻¹*
      (weight t p n i.1*(node t p n)⁻¹*(node t p n)^(colIndex t 0 i).2.val))
noncomputable def regularPolePoly (t:H→ℕ) (lam:ℂ):R t :=
  regularPoly t*poleDen t lam
theorem regularPolePoly_nonzero (t:H→ℕ) (lam:ℂ) :
    regularPolePoly t lam≠0 :=
  mul_ne_zero (regularPoly_nonzero t) (poleDen_nonzero t lam)
theorem regularPole_iff (t:H→ℕ) (p:Param t→ℂ) (lam:ℂ) :
    eval p (regularPolePoly t lam)≠0 ↔
      eval p (regularPoly t)≠0 ∧ ∀ n,node t p n≠lam:= by
  classical
  rw [regularPolePoly,map_mul,mul_ne_zero_iff]
  constructor
  · rintro ⟨hp,hd⟩
    refine ⟨hp,?_⟩
    intro n hn
    simp only [poleDen,map_prod,map_sub,eval_X,eval_C] at hd
    exact (Finset.prod_ne_zero_iff.mp hd n (Finset.mem_univ n))
      (sub_eq_zero.mpr hn)
  · rintro ⟨hp,hl⟩
    exact ⟨hp,eval_poleDen_ne_zero t p lam hl⟩
theorem regularPole_permute (t:H→ℕ) (p:Param t→ℂ)
    (lam:ℂ) (hp:eval p (regularPolePoly t lam)≠0)
    (σ:Equiv.Perm (Nodes t)) :
    eval (permuteParams t p σ) (regularPolePoly t lam)≠0:= by
  obtain ⟨hr,hl⟩:= (regularPole_iff t p lam).mp hp
  exact (regularPole_iff t (permuteParams t p σ) lam).mpr
    ⟨regular_permute t p hr σ,fun n => hl (σ n)⟩
end Regularity
end ResearchVerification.Friedland.RectH2.RegularRightChart
end
section
namespace ResearchVerification.Friedland.RectH2.ActualGenericCompletion
open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart MvPolynomial
theorem exists_support_perm {I:Type} [Fintype I]
    (S T:Finset I) (h:S.card=T.card) :
    ∃ σ:Equiv.Perm I, S.map σ.toEmbedding=T:= by
  classical
  have he:Fintype.card S=Fintype.card T:= by
    simpa only [Fintype.card_coe] using h
  let e:S ≃ T:= Fintype.equivOfCardEq he
  have hc:Fintype.card {i:I // i ∉ S} =
      Fintype.card {i:I // i ∉ T}:= by
    rw [Fintype.card_subtype_compl (fun i:I => i ∈ S),
      Fintype.card_subtype_compl (fun i:I => i ∈ T),he]
  let ec:{i:I // i ∉ S} ≃ {i:I // i ∉ T} :=
    Fintype.equivOfCardEq hc
  let σ:Equiv.Perm I:= (Equiv.sumCompl (fun i:I => i ∈ S)).symm.trans
    ((e.sumCongr ec).trans (Equiv.sumCompl (fun i:I => i ∈ T)))
  refine ⟨σ,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩:= Finset.mem_map.mp hi
    change σ j ∈ T
    change Equiv.sumCompl (fun i:I => i ∈ T)
      ((e.sumCongr ec) ((Equiv.sumCompl (fun i:I => i ∈ S)).symm j)) ∈ T
    rw [Equiv.sumCompl_symm_apply_of_pos hj]
    exact (e ⟨j,hj⟩).property
  · rw [Finset.card_map,h]
section Actual
variable {G H:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]
noncomputable def canonicalColumns (s:G→ℕ) (t:H→ℕ)
    (p:Param t→ℂ):Nodes t→Residual s t →ₗ[ℂ] (G→ℂ) :=
  columnMap s t (node t p) (canonicalInverse t p)
theorem canonical_support_rank (s:G→ℕ) (t:H→ℕ)
    (p:Param t→ℂ) (hp:eval p (regularPoly t)≠0)
    (S:Finset (Nodes t)) :
    ((supportMatrix s t S).map (eval p)).rank +
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) =
      finrank ℂ (Residual s t):= by
  have hn:= ((regular_iff t p).mp hp).1
  have hd:eval p (chartDet t)≠0:= by
    change eval p (chartDet t * nodeGood t)≠0 at hp
    rw [map_mul] at hp
    exact (mul_ne_zero_iff.mp hp).1
  exact actual_support_rank s t p hn (canonicalInverse t p)
    (canonical_left_inverse t p hp) hd S
theorem exists_common_minimum (s:G→ℕ) (t:H→ℕ) :
    ∃ p:Param t→ℂ, eval p (regularPoly t)≠0 ∧
      ∀ q:Param t→ℂ, eval q (regularPoly t)≠0 →
        ∀ S:Finset (Nodes t),
          finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) ≤
          finrank ℂ (SupportDimension.supported (canonicalColumns s t q) S):= by
  classical
  exact SupportRankBridge.simultaneous_support_minima
    (canonicalColumns s t) (supportMatrix s t)
    (regularPoly t) (regularPoly_nonzero t) (canonical_support_rank s t)
theorem canonical_columns_permute (s:G→ℕ) (t:H→ℕ)
    (p:Param t→ℂ) (hp:eval p (regularPoly t)≠0)
    (σ:Equiv.Perm (Nodes t)) :
    canonicalColumns s t (permuteParams t p σ) =
      canonicalColumns s t p ∘ σ:= by
  funext n
  apply LinearMap.ext
  intro A
  funext g
  simp only [canonicalColumns,node_permute,canonical_inverse_permute t p hp,
    Function.comp_apply]
  exact congrArg (fun M:Matrix G (Nodes t) ℂ => M g n)
    (RightChartPermutation.actual_diagonal_permute s t (node t p)
      (canonicalInverse t p) A.val σ)
theorem canonical_support_permute (s:G→ℕ) (t:H→ℕ)
    (p:Param t→ℂ) (hp:eval p (regularPoly t)≠0)
    (σ:Equiv.Perm (Nodes t)) (S:Finset (Nodes t)) :
    finrank ℂ (SupportDimension.supported
      (canonicalColumns s t (permuteParams t p σ)) S) =
    finrank ℂ (SupportDimension.supported (canonicalColumns s t p)
      (S.map σ.toEmbedding)):= by
  rw [canonical_columns_permute s t p hp,
    RightChartPermutation.support_finrank_permute]
theorem minimum_symmetry (s:G→ℕ) (t:H→ℕ)
    (p:Param t→ℂ) (hp:eval p (regularPoly t)≠0)
    (hmin:∀ q:Param t→ℂ, eval q (regularPoly t)≠0 →
      ∀ S:Finset (Nodes t),
        finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) ≤
        finrank ℂ (SupportDimension.supported (canonicalColumns s t q) S))
    (S T:Finset (Nodes t)) (hST:S.card=T.card) :
    finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) =
    finrank ℂ (SupportDimension.supported (canonicalColumns s t p) T):= by
  obtain ⟨σ,hσ⟩:= exists_support_perm S T hST
  obtain ⟨τ,hτ⟩:= exists_support_perm T S hST.symm
  have h₁:= hmin (permuteParams t p σ) (regular_permute t p hp σ) S
  have h₂:= hmin (permuteParams t p τ) (regular_permute t p hp τ) T
  rw [canonical_support_permute s t p hp σ S,hσ] at h₁
  rw [canonical_support_permute s t p hp τ T,hτ] at h₂
  exact le_antisymm h₁ h₂
theorem regular_injective_witness (s:G→ℕ) (t:H→ℕ)
    (hcap:∀ g h, s g-t h≤3*t h+1) :
    ∃ p:Param t→ℂ, eval p (regularPoly t)≠0 ∧
      ∀ A:Residual s t, (∀ n,canonicalColumns s t p n A=0)→A=0:= by
  obtain ⟨x,hn,hi,V,hV,hdet⟩:= exists_injective_columns s t hcap
  let p:Param t→ℂ:= Sum.elim x
    (fun q => EvaluationChart.supportWeights t 0 (Equiv.refl (Nodes t)) q.1 q.2)
  have hV':V * evaluation t 0 (node t p) (weight t p)=1:= hV
  have hp:eval p (regularPoly t)≠0:= (regular_iff t p).mpr
    ⟨hn,hi,Matrix.det_ne_zero_of_left_inverse hV'⟩
  have hI:V=canonicalInverse t p:= canonical_unique t p hp V hV'
  refine ⟨p,hp,?_⟩
  intro A hA
  apply hdet A
  intro n
  rw [hI]
  exact hA n
theorem minimum_injective (s:G→ℕ) (t:H→ℕ)
    (hcap:∀ g h, s g-t h≤3*t h+1)
    (p:Param t→ℂ)
    (hmin:∀ q:Param t→ℂ, eval q (regularPoly t)≠0 →
      ∀ S:Finset (Nodes t),
        finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) ≤
        finrank ℂ (SupportDimension.supported (canonicalColumns s t q) S)) :
    ∀ A:Residual s t, (∀ n,canonicalColumns s t p n A=0)→A=0:= by
  obtain ⟨q,hq,hdet⟩:= regular_injective_witness s t hcap
  have H:= hmin q hq ∅
  rw [SupportDimension.supported_empty _ hdet,finrank_bot] at H
  have he:SupportDimension.supported (canonicalColumns s t p) ∅=⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero H)
  intro A hA
  have hmem:A ∈ SupportDimension.supported (canonicalColumns s t p) ∅ :=
    fun n _ => hA n
  rw [he] at hmem
  simpa only [Submodule.mem_bot] using hmem
theorem exists_actual_scalar_tests (s:G→ℕ) (t:H→ℕ)
    (hcap:∀ g h, s g-t h≤3*t h+1)
    (hdim:finrank ℂ (Residual s t)≤Fintype.card (Nodes t)) :
    ∃ p:Param t→ℂ, eval p (regularPoly t)≠0 ∧
      ∃ ell:Nodes t→Module.Dual ℂ (G→ℂ),
        ∀ A:Residual s t, (∀ n,ell n (canonicalColumns s t p n A)=0)→A=0:= by
  classical
  obtain ⟨p,hp,hmin⟩:= exists_common_minimum s t
  let f (k:ℕ):ℕ :=
    if h:∃ S:Finset (Nodes t), S.card=k then
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) (Classical.choose h))
    else 0
  have hsym (S:Finset (Nodes t)) :
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S)=f S.card:= by
    have he:∃ T:Finset (Nodes t), T.card=S.card:= ⟨S,rfl⟩
    dsimp only [f]
    rw [dif_pos he]
    exact minimum_symmetry s t p hp hmin S (Classical.choose he)
      (Classical.choose_spec he).symm
  exact ⟨p,hp,DiagonalCompletion.symmetric_diagonal_completion
    (canonicalColumns s t p) f (minimum_injective s t hcap p hmin) hdim hsym⟩
end Actual
section RepairedKernel
variable {I W E P J F:Type} [Fintype I] [Fintype J] [Fintype F]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
theorem exists_repaired_scalar_tests
    (K:(P→ℂ)→Submodule ℂ E)
    (C₀:(P→ℂ)→I→E →ₗ[ℂ] (W→ℂ))
    (M:Finset I→Matrix F J (MvPolynomial P ℂ))
    (Q:MvPolynomial P ℂ) (hQ:Q≠0) (U:MvPolynomial P ℂ) (hU:U≠0)
    (hidentity:∀ x:P→ℂ,eval x Q≠0→∀ S:Finset I,
      ((M S).map (eval x)).rank+
        finrank ℂ ↥(K x ⊓ SupportDimension.supported (C₀ x) S)=finrank ℂ E)
    (hperm:∀ x:P→ℂ,eval x Q≠0→∀ σ:Equiv.Perm I,
      ∃ y:P→ℂ,eval y Q≠0 ∧ K y=K x ∧ C₀ y=C₀ x ∘ σ)
    (hcap:∃ x:P→ℂ,eval x Q≠0 ∧ finrank ℂ (K x)≤Fintype.card I)
    (hinj:∃ x:P→ℂ,eval x Q≠0 ∧
      ∀ v:E,v ∈ K x→(∀ i,C₀ x i v=0)→v=0) :
    ∃ x:P→ℂ,eval x Q≠0 ∧ eval x U≠0 ∧
      ∃ ell:I→Module.Dual ℂ (W→ℂ),
        ∀ v:E,v ∈ K x→(∀ i,ell i (C₀ x i v)=0)→v=0:= by
  classical
  obtain ⟨x,hxu,hmax⟩:= GenericRankOpen.simultaneous_maximal_ranks M (Q*U) (mul_ne_zero hQ hU)
  rw [map_mul,mul_ne_zero_iff] at hxu
  obtain ⟨hx,hu⟩:= hxu
  have hmin (y:P→ℂ) (hy:eval y Q≠0) (S:Finset I) :
      finrank ℂ ↥(K x ⊓ SupportDimension.supported (C₀ x) S)≤
        finrank ℂ ↥(K y ⊓ SupportDimension.supported (C₀ y) S):= by
    have h₁:= hidentity x hx S
    have h₂:= hidentity y hy S
    have h₃:= hmax S y
    omega
  let D:I→K x →ₗ[ℂ] (W→ℂ):= fun i => (C₀ x i).comp (K x).subtype
  have hD (S:Finset I) :
      finrank ℂ (SupportDimension.supported D S)=
        finrank ℂ ↥(K x ⊓ SupportDimension.supported (C₀ x) S) :=
    (SupportRankBridge.restrictedSupportEquiv (K x) (C₀ x) S).finrank_eq
  obtain ⟨y,hy,hdim⟩:= hcap
  have hdim':= hmin y hy (Finset.univ:Finset I)
  rw [SupportDimension.supported_univ,SupportDimension.supported_univ,
    inf_top_eq,inf_top_eq] at hdim'
  have hdimx:finrank ℂ (K x)≤Fintype.card I:= hdim'.trans hdim
  obtain ⟨z,hz,hsep⟩:= hinj
  have hbot:K z ⊓ SupportDimension.supported (C₀ z) (∅:Finset I)=⊥:= by
    apply le_antisymm _ bot_le
    intro v hv
    have hzero:v=0:= hsep v hv.1 (fun i => hv.2 i (by simp))
    rw [hzero]
    exact Submodule.zero_mem _
  have h0:= hmin z hz (∅:Finset I)
  rw [hbot,finrank_bot] at h0
  have hD0:SupportDimension.supported D ∅=⊥:= by
    apply Submodule.finrank_eq_zero.mp
    rw [hD]
    exact Nat.eq_zero_of_le_zero h0
  have hDin:∀ v:K x,(∀ i,D i v=0)→v=0:= by
    intro v hv
    have hm:v ∈ SupportDimension.supported D ∅:= fun i _ => hv i
    rw [hD0] at hm
    simpa only [Submodule.mem_bot] using hm
  have hsym' (S T:Finset I) (hST:S.card=T.card) :
      finrank ℂ (SupportDimension.supported D S)=
        finrank ℂ (SupportDimension.supported D T):= by
    obtain ⟨σ,hσ⟩:= exists_support_perm S T hST
    obtain ⟨τ,hτ⟩:= exists_support_perm T S hST.symm
    obtain ⟨a,ha,hKa,hCa⟩:= hperm x hx σ
    obtain ⟨b,hb,hKb,hCb⟩:= hperm x hx τ
    have h₁:= hmin a ha S
    have h₂:= hmin b hb T
    rw [hKa,hCa,RightChartPermutation.supported_permute,hσ] at h₁
    rw [hKb,hCb,RightChartPermutation.supported_permute,hτ] at h₂
    rw [hD,hD]
    exact le_antisymm h₁ h₂
  let f (k:ℕ):ℕ:= if h:∃ S:Finset I,S.card=k then
    finrank ℂ (SupportDimension.supported D (Classical.choose h)) else 0
  have hsym (S:Finset I):finrank ℂ (SupportDimension.supported D S)=f S.card:= by
    have he:∃ T:Finset I,T.card=S.card:= ⟨S,rfl⟩
    dsimp only [f]
    rw [dif_pos he]
    exact hsym' S (Classical.choose he) (Classical.choose_spec he).symm
  obtain ⟨ell,hell⟩:= DiagonalCompletion.symmetric_diagonal_completion
    D f hDin hdimx hsym
  refine ⟨x,hx,hu,ell,?_⟩
  intro v hv h
  have hv':(⟨v,hv⟩:K x)=0:= hell ⟨v,hv⟩ h
  exact congrArg Subtype.val hv'
end RepairedKernel
section ActualPoleRepair
variable {G H W:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype W]
noncomputable def actualPoleMoment (t:H→ℕ) (p:Param t→ℂ)
    (lam:ℂ):Matrix (Output t) (Input t) ℂ :=
  projection t 0 (canonicalInverse t p) *
    diagonal (fun n => (node t p n-lam)⁻¹) *
      columns t 0 (node t p) (weight t p)
noncomputable def actualPoleRepair (s:G→ℕ) (t:H→ℕ)
    (L:Matrix W (Input s) ℂ) (lam:ℂ) (p:Param t→ℂ) :
    Residual s t →ₗ[ℂ] (W × Input t→ℂ) where
  toFun A q:= (L*A.val*actualPoleMoment t p lam) q.1 q.2
  map_add' A B:= by
    funext q
    change (L*(A.val+B.val)*actualPoleMoment t p lam) q.1 q.2 =
      (L*A.val*actualPoleMoment t p lam) q.1 q.2+
      (L*B.val*actualPoleMoment t p lam) q.1 q.2
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
  map_smul' c A:= by
    funext q
    change (L*(c • A.val)*actualPoleMoment t p lam) q.1 q.2 =
      c*(L*A.val*actualPoleMoment t p lam) q.1 q.2
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
noncomputable def actualPoleRepairMatrix (s:G→ℕ) (t:H→ℕ)
    (L:Matrix W (Input s) ℂ) (lam:ℂ) :
    Matrix (W × Input t) (BasisIndex s t) (R t) :=
  fun q j => (L.map (C:ℂ →+* R t) *
    ((residualBasis s t j).val.map (C:ℂ →+* R t)) *
    poleNumerator t lam) q.1 q.2
theorem eval_actualPoleRepairMatrix (s:G→ℕ) (t:H→ℕ)
    (L:Matrix W (Input s) ℂ) (lam:ℂ) (p:Param t→ℂ)
    (hp:eval p (regularPolePoly t lam)≠0) :
    (actualPoleRepairMatrix s t L lam).map (eval p)=
      (eval p (chartDet t)*eval p (poleDen t lam)) •
        LinearMap.toMatrix (residualBasis s t) (Pi.basisFun ℂ (W × Input t))
          (actualPoleRepair s t L lam p):= by
  classical
  obtain ⟨hr,hl⟩:= (regularPole_iff t p lam).mp hp
  have hn:= ((regular_iff t p).mp hr).1
  have hPole:= eval_poleNumerator t p hn (canonicalInverse t p)
    (canonical_left_inverse t p hr) lam hl
  have hL:(L.map (C:ℂ →+* R t)).map (eval p)=L:= by
    ext i j
    simp [Matrix.map_apply]
  ext q j
  rw [Matrix.smul_apply,smul_eq_mul,LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_repr]
  let A:= (residualBasis s t j).val
  have hA:(A.map (C:ℂ →+* R t)).map (eval p)=A:= by
    ext i k
    simp [Matrix.map_apply]
  have he:(L.map (C:ℂ →+* R t) *
      A.map (C:ℂ →+* R t) * poleNumerator t lam).map (eval p)=
        (eval p (chartDet t)*eval p (poleDen t lam)) •
          (L*A*actualPoleMoment t p lam):= by
    rw [Matrix.map_mul,Matrix.map_mul,hL,hA,hPole,Matrix.mul_smul]
    rfl
  exact congrArg (fun M:Matrix W (Input t) ℂ => M q.1 q.2) he
noncomputable def repairedSupportMatrix (s:G→ℕ) (t:H→ℕ)
    (L:Matrix W (Input s) ℂ) (lam:ℂ) (S:Finset (Nodes t)) :
    Matrix ((W × Input t) ⊕ (Nodes t × G)) (BasisIndex s t) (R t) :=
  FiniteDeformation.stack (actualPoleRepairMatrix s t L lam) (supportMatrix s t S)
theorem actual_repaired_support_rank (s:G→ℕ) (t:H→ℕ)
    (L:Matrix W (Input s) ℂ) (lam:ℂ) (p:Param t→ℂ)
    (hp:eval p (regularPolePoly t lam)≠0) (S:Finset (Nodes t)) :
    ((repairedSupportMatrix s t L lam S).map (eval p)).rank+
      finrank ℂ ↥(LinearMap.ker (actualPoleRepair s t L lam p) ⊓
        SupportDimension.supported (canonicalColumns s t p) S)=
      finrank ℂ (Residual s t):= by
  classical
  obtain ⟨hr,hl⟩:= (regularPole_iff t p lam).mp hp
  have hn:= ((regular_iff t p).mp hr).1
  have hd:eval p (chartDet t)≠0:= by
    change eval p (chartDet t*nodeGood t)≠0 at hr
    rw [map_mul] at hr
    exact (mul_ne_zero_iff.mp hr).1
  have hdp:= eval_poleDen_ne_zero t p lam hl
  have hs:(repairedSupportMatrix s t L lam S).map (eval p)=
      FiniteDeformation.stack ((actualPoleRepairMatrix s t L lam).map (eval p))
        ((supportMatrix s t S).map (eval p)):= by
    ext q j
    cases q <;> rfl
  rw [hs]
  exact SupportRankBridge.cleared_combined_rank
    (residualBasis s t) (actualPoleRepair s t L lam p) (canonicalColumns s t p) S
    _ _ _ _ (mul_ne_zero hd hdp) hd
    (eval_actualPoleRepairMatrix s t L lam p hp)
    (eval_supportMatrix s t p hn (canonicalInverse t p)
      (canonical_left_inverse t p ((regularPole_iff t p lam).mp hp).1) S)
omit [Fintype W] in
theorem actualPoleRepair_permute (s:G→ℕ) (t:H→ℕ)
    (L:Matrix W (Input s) ℂ) (lam:ℂ) (p:Param t→ℂ)
    (hp:eval p (regularPoly t)≠0) (σ:Equiv.Perm (Nodes t)) :
    actualPoleRepair s t L lam (permuteParams t p σ)=
      actualPoleRepair s t L lam p:= by
  apply LinearMap.ext
  intro A
  funext q
  change (L*A.val*actualPoleMoment t (permuteParams t p σ) lam) q.1 q.2 =
    (L*A.val*actualPoleMoment t p lam) q.1 q.2
  have he:actualPoleMoment t (permuteParams t p σ) lam=
      actualPoleMoment t p lam:= pole_moment_permute t p hp σ lam
  rw [he]
end ActualPoleRepair
section PoleFreeDetector
variable {G H:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]
theorem pole_free_injective_witness (s:G→ℕ) (t:H→ℕ)
    (lam:ℂ) (hcap:∀ g h,s g-t h≤3*t h+1) :
    ∃ p:Param t→ℂ,eval p (regularPolePoly t lam)≠0 ∧
      ∀ A:Residual s t,(∀ n,canonicalColumns s t p n A=0)→A=0:= by
  classical
  obtain ⟨q,hq,hdet⟩:= regular_injective_witness s t hcap
  have hqrank:= canonical_support_rank s t q hq ∅
  rw [SupportDimension.supported_empty _ hdet,finrank_bot,add_zero] at hqrank
  obtain ⟨p,hp,hmax⟩:= GenericRankOpen.simultaneous_maximal_ranks
    (supportMatrix s t) (regularPolePoly t lam) (regularPolePoly_nonzero t lam)
  have hprank:= canonical_support_rank s t p ((regularPole_iff t p lam).mp hp).1 ∅
  have hbound:= hmax (∅:Finset (Nodes t)) q
  rw [hqrank] at hbound
  have hz:finrank ℂ (SupportDimension.supported (canonicalColumns s t p) ∅)=0 :=
    by omega
  have he:= Submodule.finrank_eq_zero.mp hz
  refine ⟨p,hp,?_⟩
  intro A hA
  have hm:A ∈ SupportDimension.supported (canonicalColumns s t p) ∅ :=
    fun n _ => hA n
  rw [he] at hm
  simpa only [Submodule.mem_bot] using hm
end PoleFreeDetector
section PoleScalarTests
variable {G H W:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype W]
theorem exists_actual_pole_scalar_tests (s:G→ℕ) (t:H→ℕ)
    (L:Matrix W (Input s) ℂ) (lam:ℂ)
    (hpath:∀ g h,s g-t h≤3*t h+1)
    (hdim:∃ p:Param t→ℂ,eval p (regularPolePoly t lam)≠0 ∧
      finrank ℂ (LinearMap.ker (actualPoleRepair s t L lam p))≤
        Fintype.card (Nodes t)) :
    ∃ p:Param t→ℂ,eval p (regularPolePoly t lam)≠0 ∧
      ∃ ell:Nodes t→Module.Dual ℂ (G→ℂ),
        ∀ A:Residual s t,actualPoleRepair s t L lam p A=0 →
          (∀ n,ell n (canonicalColumns s t p n A)=0)→A=0:= by
  classical
  obtain ⟨q,hq,hdet⟩:= pole_free_injective_witness s t lam hpath
  obtain ⟨p,hp,_,ell,hell⟩:= exists_repaired_scalar_tests
    (fun p => LinearMap.ker (actualPoleRepair s t L lam p))
    (canonicalColumns s t) (repairedSupportMatrix s t L lam)
    (regularPolePoly t lam) (regularPolePoly_nonzero t lam) 1 one_ne_zero
    (fun p hp S => actual_repaired_support_rank s t L lam p hp S)
    (by
      intro p hp σ
      have hr:= ((regularPole_iff t p lam).mp hp).1
      refine ⟨permuteParams t p σ,regularPole_permute t p lam hp σ,?_,?_⟩
      · rw [actualPoleRepair_permute s t L lam p hr σ]
      · exact canonical_columns_permute s t p hr σ)
    hdim ⟨q,hq,fun A _ => hdet A⟩
  exact ⟨p,hp,ell,fun A hA => hell A (LinearMap.mem_ker.mpr hA)⟩
end PoleScalarTests
end ResearchVerification.Friedland.RectH2.ActualGenericCompletion
end
section
namespace ResearchVerification.Friedland.RectH2.SharedWeightOpen
open Module Matrix MvPolynomial
open scoped BigOperators
theorem dual_as_sum {G:Type} [Fintype G]
    (ell:Module.Dual ℂ (G→ℂ)) (v:G→ℂ) :
    ell v = ∑ g:G, ell (Pi.basisFun ℂ G g) * v g:= by
  classical
  calc
    ell v = ell (∑ g:G, v g • Pi.basisFun ℂ G g):= by
      congr 1
      simpa only [Pi.basisFun_repr] using ((Pi.basisFun ℂ G).sum_repr v).symm
    _ = _:= by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
section Weights
variable {I J G K E:Type} [Fintype I] [Fintype G] [Fintype K]
  [AddCommGroup E] [Module ℂ E]
abbrev Alpha (I J G:Type):= (I ⊕ J) × G
noncomputable def testLin (C₀:I→E →ₗ[ℂ] (G→ℂ))
    (a:Alpha I J G→ℂ):E →ₗ[ℂ] (I→ℂ) where
  toFun v i:= ∑ g:G, a (Sum.inl i,g) * C₀ i v g
  map_add' v w:= by
    funext i
    simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v:= by
    funext i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    simp only [RingHom.id_apply]
    ring
noncomputable def testMatrix (b:Basis K ℂ E)
    (C₀:I→E →ₗ[ℂ] (G→ℂ)) :
    Matrix I K (MvPolynomial (Alpha I J G) ℂ) :=
  fun i j => ∑ g:G, MvPolynomial.X (Sum.inl i,g) *
    MvPolynomial.C (C₀ i (b j) g)
theorem eval_testMatrix [DecidableEq K] (b:Basis K ℂ E)
    (C₀:I→E →ₗ[ℂ] (G→ℂ)) (a:Alpha I J G→ℂ) :
    (testMatrix (J:=J) b C₀).map (eval a) =
      LinearMap.toMatrix b (Pi.basisFun ℂ I) (testLin C₀ a):= by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr]
  change eval a (∑ g:G, MvPolynomial.X (Sum.inl i,g) *
    MvPolynomial.C (C₀ i (b j) g)) = ∑ g:G, a (Sum.inl i,g) * C₀ i (b j) g
  simp only [map_sum,map_mul,eval_X,eval_C]
section Rank
variable [FiniteDimensional ℂ E]
theorem full_rank_iff (b:Basis K ℂ E)
    (C₀:I→E →ₗ[ℂ] (G→ℂ)) (a:Alpha I J G→ℂ) :
    finrank ℂ E ≤ ((testMatrix (J:=J) b C₀).map (eval a)).rank ↔
      ∀ v:E, (∀ i, (testLin C₀ a) v i=0)→v=0:= by
  classical
  rw [eval_testMatrix,Matrix.rank_eq_finrank_range_toLin _
    (Pi.basisFun ℂ I) b,Matrix.toLin_toMatrix]
  let F:= testLin C₀ a
  constructor
  · intro h v hv
    have hR:= F.finrank_range_add_finrank_ker
    change finrank ℂ E ≤ finrank ℂ (LinearMap.range F) at h
    have hz:finrank ℂ (LinearMap.ker F)=0:= by omega
    have he:= Submodule.finrank_eq_zero.mp hz
    have hv':v ∈ LinearMap.ker F:= LinearMap.mem_ker.mpr (funext hv)
    rw [he] at hv'
    simpa only [Submodule.mem_bot] using hv'
  · intro h
    have hi:Function.Injective F:= by
      intro u v he
      apply sub_eq_zero.mp
      apply h (u-v)
      intro i
      change F (u-v) i=0
      rw [map_sub,he,sub_self]; rfl
    exact le_of_eq (LinearMap.finrank_range_of_inj hi).symm
end Rank
omit [Fintype I] [Fintype K] in
theorem exists_weight_witness (C₀:I→E →ₗ[ℂ] (G→ℂ))
    (ell:I→Module.Dual ℂ (G→ℂ))
    (hell:∀ v:E, (∀ i,ell i (C₀ i v)=0)→v=0) :
    ∃ a:Alpha I J G→ℂ,
      ∀ v:E, (∀ i,(testLin C₀ a) v i=0)→v=0:= by
  let a:Alpha I J G→ℂ:= fun q =>
    q.1.elim (fun i => ell i (Pi.basisFun ℂ G q.2)) (fun _ => 0)
  refine ⟨a,?_⟩
  intro v hv
  apply hell v
  intro i
  rw [dual_as_sum]
  exact hv i
section Open
variable [FiniteDimensional ℂ E]
theorem exists_weights_with_open (b:Basis K ℂ E)
    (C₀:I→E →ₗ[ℂ] (G→ℂ))
    (ell:I→Module.Dual ℂ (G→ℂ))
    (hell:∀ v:E, (∀ i,ell i (C₀ i v)=0)→v=0)
    (Q:MvPolynomial (Alpha I J G) ℂ) (hQ:Q≠0) :
    ∃ a:Alpha I J G→ℂ, eval a Q≠0 ∧
      ∀ v:E, (∀ i,(testLin C₀ a) v i=0)→v=0:= by
  classical
  obtain ⟨a₀,h₀⟩:= exists_weight_witness (J:=J) C₀ ell hell
  have hr:= (full_rank_iff b C₀ a₀).mpr h₀
  obtain ⟨D,hD,hbound⟩:= GenericRankOpen.rank_bound_polynomial
    (testMatrix (J:=J) b C₀) a₀
  have he:∃ a:Alpha I J G→ℂ, eval a (Q*D)≠0:= by
    by_contra! h
    apply mul_ne_zero hQ hD
    apply MvPolynomial.funext
    intro a
    rw [h a,map_zero]
  obtain ⟨a,ha⟩:= he
  rw [map_mul] at ha
  exact ⟨a,(mul_ne_zero_iff.mp ha).1,
    (full_rank_iff b C₀ a).mp (hr.trans (hbound a (mul_ne_zero_iff.mp ha).2))⟩
end Open
end Weights
section IndexedWeights
variable {I J N G K E:Type} [Fintype I] [Fintype G] [Fintype K]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
theorem exists_indexed_weights_with_open
    (e:I ⊕ J ≃ N) (b:Basis K ℂ E)
    (C₀:I→E →ₗ[ℂ] (G→ℂ)) (ell:I→Module.Dual ℂ (G→ℂ))
    (hell:∀ v:E, (∀ i,ell i (C₀ i v)=0)→v=0)
    (Q:MvPolynomial (N × G) ℂ) (hQ:Q≠0) :
    ∃ a:Alpha I J G→ℂ,
      eval (fun q:N × G => a (e.symm q.1,q.2)) Q≠0 ∧
      ∀ v:E,(∀ i,testLin C₀ a v i=0)→v=0:= by
  classical
  let k:N × G→Alpha I J G:= fun q => (e.symm q.1,q.2)
  have hk:Function.Injective k:= by
    intro x y h
    apply Prod.ext
    · exact e.symm.injective (congrArg Prod.fst h)
    · exact congrArg (fun a:Alpha I J G => a.2) h
  have hR:MvPolynomial.rename k Q≠0:= by
    intro h
    apply hQ
    apply MvPolynomial.rename_injective _ hk
    rwa [map_zero]
  obtain ⟨a,ha,hsep⟩:= exists_weights_with_open b C₀ ell hell
    (MvPolynomial.rename k Q) hR
  refine ⟨a,?_,hsep⟩
  rw [MvPolynomial.eval_rename] at ha
  exact ha
end IndexedWeights
section Actual
open WeightedMoments PolynomialRightChart ActualSupportRank RegularRightChart
  ActualGenericCompletion
variable {G H J:Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
end Actual
end ResearchVerification.Friedland.RectH2.SharedWeightOpen
end
section
namespace ResearchVerification.Friedland.RectH2.LeftRankOpen
open Matrix Module MvPolynomial WeightedMoments
open scoped BigOperators
variable {G I J:Type} [Fintype G] [DecidableEq G]
abbrev AParam (I J G:Type):= SharedWeightOpen.Alpha I J G
noncomputable def leftEvalPoly (s:G→ℕ) (e:I ⊕ J ≃ Index s 1)
    (x:I ⊕ J→ℂ) :
    Matrix (Index s 1) (Index s 1) (MvPolynomial (AParam I J G) ℂ) :=
  fun i j => MvPolynomial.X (e.symm i,j.1) *
    MvPolynomial.C ((x (e.symm i))⁻¹*(x (e.symm i))^j.2.val)
noncomputable def leftAlpha (s:G→ℕ) (e:I ⊕ J ≃ Index s 1)
    (a:AParam I J G→ℂ):Index s 1→G→ℂ :=
  fun i g => a (e.symm i,g)
omit [Fintype G] [DecidableEq G] in
theorem eval_leftEvalPoly (s:G→ℕ) (e:I ⊕ J ≃ Index s 1)
    (x:I ⊕ J→ℂ) (a:AParam I J G→ℂ) :
    (leftEvalPoly s e x).map (eval a) =
      evaluation s 1 (x ∘ e.symm) (leftAlpha s e a):= by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,leftEvalPoly,map_mul,eval_X,eval_C,
    evaluation,Function.comp_apply,leftAlpha]
  ring
noncomputable def leftDet (s:G→ℕ) (e:I ⊕ J ≃ Index s 1)
    (x:I ⊕ J→ℂ):MvPolynomial (AParam I J G) ℂ :=
  (leftEvalPoly s e x).det
theorem eval_leftDet (s:G→ℕ) (e:I ⊕ J ≃ Index s 1)
    (x:I ⊕ J→ℂ) (a:AParam I J G→ℂ) :
    eval a (leftDet s e x) =
      (evaluation s 1 (x ∘ e.symm) (leftAlpha s e a)).det:= by
  unfold leftDet
  rw [RingHom.map_det,RingHom.mapMatrix_apply,eval_leftEvalPoly]
noncomputable def leftStackPoly (s:G→ℕ)
    (e:I ⊕ J ≃ Index s 1) (x:I ⊕ J→ℂ) :
    Matrix (Output s ⊕ Output s) (Index s 1)
      (MvPolynomial (AParam I J G) ℂ) :=
  let P:= (leftEvalPoly s e x).adjugate.submatrix (rowIndex s 1) id
  FiniteDeformation.stack P
    (P * diagonal (fun i => MvPolynomial.C (x (e.symm i))))
private theorem adj_of_left_inverse {N:Type} [Fintype N] [DecidableEq N]
    (E V:Matrix N N ℂ) (hV:V*E=1):E.adjugate=E.det • V:= by
  have hEV:E*V=1:= mul_eq_one_comm.mp hV
  calc
    E.adjugate = E.adjugate*(E*V):= by rw [hEV,Matrix.mul_one]
    _ = (E.adjugate*E)*V:= by rw [Matrix.mul_assoc]
    _ = E.det • V:= by rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
theorem eval_leftStackPoly (s:G→ℕ)
    (e:I ⊕ J ≃ Index s 1) (x:I ⊕ J→ℂ)
    (a:AParam I J G→ℂ) (V:Matrix (Index s 1) (Index s 1) ℂ)
    (hV:V*evaluation s 1 (x ∘ e.symm) (leftAlpha s e a)=1) :
    (leftStackPoly s e x).map (eval a) =
      eval a (leftDet s e x) • LeftStackedRank.leftStack s (x ∘ e.symm) V:= by
  classical
  let P:Matrix (Output s) (Index s 1) (MvPolynomial (AParam I J G) ℂ) :=
    (leftEvalPoly s e x).adjugate.submatrix (rowIndex s 1) id
  let D:Matrix (Index s 1) (Index s 1) (MvPolynomial (AParam I J G) ℂ) :=
    diagonal (fun i => MvPolynomial.C (x (e.symm i)))
  have hadj:(leftEvalPoly s e x).adjugate.map (eval a) =
      eval a (leftDet s e x) • V:= by
    have hm:= (eval a).map_adjugate (leftEvalPoly s e x)
    simp only [RingHom.mapMatrix_apply] at hm
    rw [hm,eval_leftEvalPoly,eval_leftDet]
    exact adj_of_left_inverse _ V hV
  have hP:P.map (eval a) = eval a (leftDet s e x) • projection s 1 V:= by
    apply Matrix.ext
    intro i j
    exact congrArg (fun M:Matrix (Index s 1) (Index s 1) ℂ =>
      M (rowIndex s 1 i) j) hadj
  have hD:D.map (eval a) = diagonal (x ∘ e.symm):= by
    ext i j
    by_cases hij:i=j <;> simp [D,hij]
  have hPD:(P*D).map (eval a) =
      eval a (leftDet s e x) • (projection s 1 V * diagonal (x ∘ e.symm)):= by
    have hm:= Matrix.map_mul (L:=P) (M:=D) (f:=eval a)
    rw [hm,hP,hD,Matrix.smul_mul]
  apply Matrix.ext
  intro i j
  cases i with
  | inl i => exact congrArg (fun M:Matrix (Output s) (Index s 1) ℂ => M i j) hP
  | inr i => exact congrArg (fun M:Matrix (Output s) (Index s 1) ℂ => M i j) hPD
theorem exists_left_rank_open (s:G→ℕ) (e:I ⊕ J ≃ Index s 1)
    (x:I ⊕ J→ℂ) (hx:Function.Injective x) (hn:∀ i,x i≠0) :
    ∃ Q:MvPolynomial (AParam I J G) ℂ, Q≠0 ∧
      ∀ a:AParam I J G→ℂ, eval a Q≠0 →
        ∃ V:Matrix (Index s 1) (Index s 1) ℂ,
          V*evaluation s 1 (x ∘ e.symm) (leftAlpha s e a)=1 ∧
          (LeftStackedRank.leftStack s (x ∘ e.symm) V).rank =
            2*Fintype.card (Output s):= by
  classical
  let z:= x ∘ e.symm
  let a₀:AParam I J G→ℂ:= fun q =>
    EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)) (e q.1) q.2
  have ha₀:leftAlpha s e a₀ =
      EvaluationChart.supportWeights s 1 (Equiv.refl (Index s 1)):= by
    funext i g
    simp [leftAlpha,a₀]
  obtain ⟨V₀,hV₀⟩:= EvaluationChart.support_left_inverse s 1
    (Equiv.refl (Index s 1)) z (hx.comp e.symm.injective) (fun i => hn (e.symm i))
  have hV₀':V₀*evaluation s 1 z (leftAlpha s e a₀)=1:= by
    rw [ha₀]
    exact hV₀
  have hdet₀:eval a₀ (leftDet s e x)≠0:= by
    rw [eval_leftDet]
    exact Matrix.det_ne_zero_of_left_inverse hV₀'
  have hdet:leftDet s e x≠0:= by
    intro hz
    exact hdet₀ (by rw [hz,map_zero])
  have hr₀:((leftStackPoly s e x).map (eval a₀)).rank =
      2*Fintype.card (Output s):= by
    rw [eval_leftStackPoly s e x a₀ V₀ hV₀',
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hdet₀)]
    exact LeftStackedRank.left_stack_full_rank s (Equiv.refl (Index s 1))
      z (fun i => hn (e.symm i)) V₀ hV₀
  obtain ⟨D,hD,hbound⟩:= GenericRankOpen.rank_bound_polynomial
    (leftStackPoly s e x) a₀
  refine ⟨leftDet s e x*D,mul_ne_zero hdet hD,?_⟩
  intro a ha
  rw [map_mul] at ha
  have hdet':= (mul_ne_zero_iff.mp ha).1
  let E:= evaluation s 1 z (leftAlpha s e a)
  have hE:E.det≠0:= by
    rw [← eval_leftDet s e x a]
    exact hdet'
  let V:= E⁻¹
  have hV:V*E=1:= Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE)
  refine ⟨V,hV,?_⟩
  have hr:= hbound a (mul_ne_zero_iff.mp ha).2
  rw [hr₀,eval_leftStackPoly s e x a V hV,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hdet')] at hr
  apply le_antisymm _ hr
  simpa only [Fintype.card_sum,two_mul] using
    (Matrix.rank_le_card_height (LeftStackedRank.leftStack s z V))
theorem exact_generic_left_kernel (s:G→ℕ) (x:Index s 1→ℂ)
    (alpha:Index s 1→G→ℂ) (V:Matrix (Index s 1) (Index s 1) ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (hr:(LeftStackedRank.leftStack s x V).rank=2*Fintype.card (Output s)) :
    LinearMap.ker (LeftStackedRank.leftStack s x V).mulVecLin =
      LinearMap.range (columns s 1 x alpha).mulVecLin:= by
  classical
  let A:= (LeftStackedRank.leftStack s x V).mulVecLin
  let B:= (columns s 1 x alpha).mulVecLin
  have hsub:LinearMap.range B ≤ LinearMap.ker A:= by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (LeftStackedRank.leftStack s x V).mulVec ((columns s 1 x alpha).mulVec v)=0
    rw [Matrix.mulVec_mulVec,LeftKernel.annihilates_columns s x alpha V hV,Matrix.zero_mulVec]
  have hA:finrank ℂ (LinearMap.range A)=2*Fintype.card (Output s):= hr
  have hB:finrank ℂ (LinearMap.range B)=Fintype.card (Input s):= by
    have hi:Function.Injective B:= LeftKernel.columns_injective s 1 x alpha V hV
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card]
  have H:= A.finrank_range_add_finrank_ker
  rw [hA,Module.finrank_fintype_fun_eq_card,LeftKernel.left_cardinality] at H
  exact (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm
section PrescribedRepair
variable {N O B L:Type}
  [Fintype N] [Fintype O] [Fintype B] [Fintype L]
  [DecidableEq N] [DecidableEq B] [DecidableEq L]
noncomputable def repairNumerator {R:Type} [CommRing R]
    (S:Matrix O N R) (J:Matrix O L R) (T:Matrix L O R)
    (H:Matrix B N R) (W:Matrix N B R) (M:Matrix L B R) (d:R) :
    Matrix O N R :=
  (H*W).det • S + J*((d • M-T*S*W)*(H*W).adjugate)*H
omit [DecidableEq N] in
theorem repairNumerator_target {R:Type} [CommRing R]
    (S:Matrix O N R) (J:Matrix O L R) (T:Matrix L O R)
    (H:Matrix B N R) (W:Matrix N B R) (M:Matrix L B R) (d:R)
    (hTJ:T*J=1) :
    T*repairNumerator S J T H W M d*W=(H*W).det • (d • M):= by
  classical
  let K:= H*W
  let X:= d • M-T*S*W
  have hX:(X*K.adjugate)*K=K.det • X:= by
    rw [Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  change T*(K.det • S+J*(X*K.adjugate)*H)*W=K.det • (d • M)
  calc
    _ = K.det • (T*S*W)+(T*J)*((X*K.adjugate)*K):= by
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.mul_assoc,K]
    _ = K.det • (T*S*W)+K.det • X:= by rw [hTJ,Matrix.one_mul,hX]
    _ = _:= by rw [← smul_add]; simp only [X]; abel
omit [DecidableEq N] [DecidableEq L] in
theorem repairNumerator_entry {R:Type} [CommRing R]
    (S:Matrix O N R) (J:Matrix O L R) (T:Matrix L O R)
    (H:Matrix B N R) (W:Matrix N B R) (M:Matrix L B R) (d:R)
    (o:O) (n:N) (h:(∀ l,J o l=0) ∨ (∀ b,H b n=0)) :
    repairNumerator S J T H W M d o n=(H*W).det*S o n:= by
  classical
  unfold repairNumerator
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hz:(J*((d • M-T*S*W)*(H*W).adjugate)*H) o n=0:= by
    rcases h with hJ|hH
    · rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp only [hJ,zero_mul,Finset.sum_const_zero]
    · rw [Matrix.mul_apply]
      simp only [hH,mul_zero,Finset.sum_const_zero]
  rw [hz,add_zero]
end PrescribedRepair
section PolynomialPrescription
variable {N O B L P:Type}
  [Fintype N] [Fintype O] [Fintype B] [Fintype L]
  [DecidableEq N] [DecidableEq B] [DecidableEq L]
private theorem eval_scalar_matrix {U V:Type}
    (x:P→ℂ) (a:MvPolynomial P ℂ)
    (M:Matrix U V (MvPolynomial P ℂ)) :
    (a • M).map (eval x)=eval x a • M.map (eval x):= by
  ext i j
  simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
noncomputable def prescribedStackPoly
    (E:Matrix N N (MvPolynomial P ℂ))
    (F:Matrix O N (MvPolynomial P ℂ)) (z:N→ℂ) :
    Matrix (O ⊕ O) N (MvPolynomial P ℂ) :=
  let U:= F*E.adjugate
  FiniteDeformation.stack U
    (U*diagonal (fun n => MvPolynomial.C (z n)))
omit [Fintype O] in
theorem eval_prescribedStackPoly
    (E:Matrix N N (MvPolynomial P ℂ))
    (F:Matrix O N (MvPolynomial P ℂ)) (z:N→ℂ)
    (x:P→ℂ) (V:Matrix N N ℂ)
    (hV:V*E.map (eval x)=1) :
    (prescribedStackPoly E F z).map (eval x)=
      eval x E.det • FiniteDeformation.stack
        (F.map (eval x)*V) (F.map (eval x)*V*diagonal z):= by
  classical
  have hadj:E.adjugate.map (eval x)=eval x E.det • V:= by
    have hd:eval x E.det=(E.map (eval x)).det:= by
      rw [RingHom.map_det,RingHom.mapMatrix_apply]
    have hm:= (eval x).map_adjugate E
    simp only [RingHom.mapMatrix_apply] at hm
    rw [hm,hd]
    exact adj_of_left_inverse _ V hV
  let U:= F*E.adjugate
  have hU:U.map (eval x)=eval x E.det • (F.map (eval x)*V):= by
    rw [show U=F*E.adjugate from rfl,Matrix.map_mul,hadj,Matrix.mul_smul]
  have hD:(diagonal (fun n => MvPolynomial.C (z n))).map (eval x)=diagonal z:= by
    ext i j
    by_cases h:i=j <;> simp [h]
  have hUD:(U*diagonal (fun n => MvPolynomial.C (z n))).map (eval x)=
      eval x E.det • (F.map (eval x)*V*diagonal z):= by
    have hprod:= Matrix.map_mul (L:=U)
      (M:=diagonal (fun n => (MvPolynomial.C (z n):MvPolynomial P ℂ))) (f:=eval x)
    exact hprod.trans (by rw [hU,hD,Matrix.smul_mul])
  apply Matrix.ext
  intro i j
  cases i with
  | inl i => exact congrArg (fun M:Matrix O N ℂ => M i j) hU
  | inr i => exact congrArg (fun M:Matrix O N ℂ => M i j) hUD
theorem exists_prescribed_rank_open
    (E:Matrix N N (MvPolynomial P ℂ))
    (S:Matrix O N (MvPolynomial P ℂ))
    (J:Matrix O L (MvPolynomial P ℂ))
    (T:Matrix L O (MvPolynomial P ℂ))
    (H:Matrix B N (MvPolynomial P ℂ))
    (W:Matrix N B (MvPolynomial P ℂ))
    (M:Matrix L B (MvPolynomial P ℂ))
    (hTJ:T*J=1) (z:N→ℂ) (x₀:P→ℂ)
    (he₀:eval x₀ E.det≠0) (hk₀:eval x₀ (H*W).det≠0)
    (hr₀:((prescribedStackPoly E
      (repairNumerator S J T H W M E.det) z).map (eval x₀)).rank=
        2*Fintype.card O) :
    ∃ Q:MvPolynomial P ℂ,Q≠0 ∧ ∀ x:P→ℂ,eval x Q≠0 →
      ∃ V:Matrix N N ℂ, ∃ F:Matrix O N ℂ,
        V*E.map (eval x)=1 ∧
        T.map (eval x)*F*W.map (eval x)=eval x E.det • M.map (eval x) ∧
        (∀ o n, (∀ l,J o l=0) ∨ (∀ b,H b n=0) →
          F o n=eval x (S o n)) ∧
        (FiniteDeformation.stack (F*V) (F*V*diagonal z)).rank=
          2*Fintype.card O:= by
  classical
  let K:= H*W
  let Fnum:= repairNumerator S J T H W M E.det
  let A:= prescribedStackPoly E Fnum z
  have he:E.det≠0:= by
    intro h
    exact he₀ (by rw [h,map_zero])
  have hk:K.det≠0:= by
    intro h
    exact hk₀ (by change eval x₀ K.det=0; rw [h,map_zero])
  obtain ⟨Q,hQ,hbound⟩:= GenericRankOpen.rank_bound_polynomial A x₀
  refine ⟨E.det*K.det*Q,mul_ne_zero (mul_ne_zero he hk) hQ,?_⟩
  intro x hx
  rw [map_mul,map_mul] at hx
  obtain ⟨hdet,hkdet⟩:= mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1
  have hq:= (mul_ne_zero_iff.mp hx).2
  have hE:(E.map (eval x)).det≠0:= by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact hdet
  let V:= (E.map (eval x))⁻¹
  have hV:V*E.map (eval x)=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE)
  let F:Matrix O N ℂ:= (eval x K.det)⁻¹ • Fnum.map (eval x)
  have hnum:Fnum.map (eval x)=eval x K.det • F:= by
    unfold F
    rw [smul_smul,mul_inv_cancel₀ hkdet,one_smul]
  refine ⟨V,F,hV,?_,?_,?_⟩
  · have htarget:= congrArg (fun Z:Matrix L B (MvPolynomial P ℂ) =>
      Z.map (eval x)) (repairNumerator_target S J T H W M E.det hTJ)
    simp only [Matrix.map_mul,eval_scalar_matrix] at htarget
    change T.map (eval x)*Fnum.map (eval x)*W.map (eval x)=
      eval x K.det • (eval x E.det • M.map (eval x)) at htarget
    rw [hnum,Matrix.mul_smul,Matrix.smul_mul] at htarget
    ext i j
    have H':= congrArg (fun Z:Matrix L B ℂ => Z i j) htarget
    simp only [Matrix.smul_apply,smul_eq_mul] at H'
    exact mul_left_cancel₀ hkdet H'
  · intro o n hz
    have H':= congrArg (eval x)
      (repairNumerator_entry S J T H W M E.det o n hz)
    change eval x (Fnum o n)=eval x (K.det*S o n) at H'
    rw [map_mul] at H'
    have heq:= congrArg (fun Z:Matrix O N ℂ => Z o n) hnum
    change eval x (Fnum o n)=eval x K.det*F o n at heq
    rw [heq] at H'
    exact mul_left_cancel₀ hkdet H'
  · have hr:= hbound x hq
    change (A.map (eval x₀)).rank=2*Fintype.card O at hr₀
    rw [hr₀] at hr
    have hstack:A.map (eval x)=
        (eval x E.det*eval x K.det) •
          FiniteDeformation.stack (F*V) (F*V*diagonal z):= by
      change (prescribedStackPoly E Fnum z).map (eval x)=_
      rw [eval_prescribedStackPoly E Fnum z x V hV,hnum,
        Matrix.smul_mul (eval x K.det) F V,
        Matrix.smul_mul (eval x K.det) (F*V) (diagonal z)]
      have hS:FiniteDeformation.stack (eval x K.det • (F*V))
          (eval x K.det • (F*V*diagonal z)) =
          eval x K.det • FiniteDeformation.stack (F*V) (F*V*diagonal z):= by
        ext i j
        cases i <;> rfl
      rw [hS,smul_smul]
    rw [hstack,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hdet hkdet))] at hr
    apply le_antisymm _ hr
    simpa only [Fintype.card_sum,two_mul] using
      (Matrix.rank_le_card_height
        (FiniteDeformation.stack (F*V) (F*V*diagonal z)))
end PolynomialPrescription
end ResearchVerification.Friedland.RectH2.LeftRankOpen
end
section
namespace ResearchVerification.Friedland.RectH2.JointEvaluationChart
open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart ActualGenericCompletion
  SharedWeightOpen LeftRankOpen MvPolynomial
open scoped BigOperators
theorem extend_nodes {I J:Type} [Fintype I] [Fintype J]
    (x:I→ℂ) (hx:Function.Injective x) (hn:∀ i,x i≠0) :
    ∃ z:I ⊕ J→ℂ, Function.Injective z ∧
      (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=x i):= by
  classical
  let S:Set ℂ:= {0} ∪ Set.range x
  have hS:S.Finite:= (Set.finite_singleton 0).union (Set.finite_range x)
  let emb:= hS.infinite_compl.natEmbedding Sᶜ
  let k:J→↥(Sᶜ:Set ℂ):= fun j => emb (Fintype.equivFin J j).val
  have hk:Function.Injective k:= by
    intro i j he
    apply (Fintype.equivFin J).injective
    exact Fin.ext (emb.injective he)
  let z:I ⊕ J→ℂ:= Sum.elim x (fun j => (k j).val)
  have hf (j:J):(k j).val ∉ S:= (k j).property
  have hcross (i:I) (j:J):x i ≠ (k j).val:= by
    intro h
    apply hf j
    rw [← h]
    exact Or.inr ⟨i,rfl⟩
  refine ⟨z,?_,?_,fun _ => rfl⟩
  · intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (hx hab)
      | inr j => exact (hcross i j hab).elim
    | inr i =>
      cases b with
      | inl j => exact (hcross j i hab.symm).elim
      | inr j => exact congrArg Sum.inr (hk (Subtype.ext hab))
  · intro i
    cases i with
    | inl i => exact hn i
    | inr j =>
      intro h
      apply hf j
      change (k j).val=0 at h
      exact Or.inl h
section Chart
variable {G H J:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]
theorem shared_diagonal (s:G→ℕ) (t:H→ℕ)
    (p:Param t→ℂ) (z:Nodes t ⊕ J→ℂ)
    (hz:∀ i,z (.inl i)=node t p i)
    (hn:∀ i,node t p i≠0)
    (a:Alpha (Nodes t) J G→ℂ) (X:Residual s t) (i:Nodes t) :
    (columns s 1 z (fun n g => a (n,g)) * X.val *
      projection t 0 (canonicalInverse t p)) (.inl i) i =
      testLin (canonicalColumns s t p) a X i:= by
  classical
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_sigma]
  change (∑ g:G, ∑ j:Fin (s g),
    (a (Sum.inl i,g) * (z (.inl i))⁻¹ *
        (z (.inl i))^(3*j.val+1)) *
      (X.val * projection t 0 (canonicalInverse t p)) ⟨g,j⟩ i) =
    ∑ g:G, a (Sum.inl i,g) *
      (∑ j:Fin (s g), (node t p i)^(3*j.val) *
        (X.val * projection t 0 (canonicalInverse t p)) ⟨g,j⟩ i)
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hz i,pow_succ]
  have H:(node t p i)⁻¹*node t p i=1:= inv_mul_cancel₀ (hn i)
  calc
    _ = ((node t p i)⁻¹*node t p i) *
        (a (Sum.inl i,g) * (node t p i)^(3*j.val) *
          (X.val * projection t 0 (canonicalInverse t p)) ⟨g,j⟩ i):= by ring
    _ = _:= by rw [H,one_mul,mul_assoc]
theorem exists_joint_chart [Fintype J] (s:G→ℕ) (t:H→ℕ)
    (e:Nodes t ⊕ J ≃ Index s 1)
    (hcap:∀ g h, s g-t h≤3*t h+1)
    (hdim:finrank ℂ (Residual s t)≤Fintype.card (Nodes t)) :
    ∃ p:Param t→ℂ, eval p (regularPoly t)≠0 ∧
      ∃ z:Nodes t ⊕ J→ℂ, Function.Injective z ∧
        (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=node t p i) ∧
      ∃ a:Alpha (Nodes t) J G→ℂ,
      ∃ V:Matrix (Index s 1) (Index s 1) ℂ,
        V*evaluation s 1 (z ∘ e.symm) (leftAlpha s e a)=1 ∧
        (LeftStackedRank.leftStack s (z ∘ e.symm) V).rank =
          2*Fintype.card (Output s) ∧
        LinearMap.ker (LeftStackedRank.leftStack s (z ∘ e.symm) V).mulVecLin =
          LinearMap.range (columns s 1 (z ∘ e.symm) (leftAlpha s e a)).mulVecLin ∧
        LinearMap.ker (RightStackedRank.rightStack t (node t p) (weight t p)).mulVecLin =
          LinearMap.range (projection t 0 (canonicalInverse t p)).transpose.mulVecLin ∧
        (∀ X:Residual s t,
          (∀ i:Nodes t, (columns s 1 z (fun n g => a (n,g)) * X.val *
            projection t 0 (canonicalInverse t p)) (.inl i) i=0)→X=0):= by
  classical
  obtain ⟨p,hp,ell,hell⟩:= exists_actual_scalar_tests s t hcap hdim
  obtain ⟨hn,hi,_⟩:= (regular_iff t p).mp hp
  obtain ⟨z,hzi,hzn,hze⟩:= extend_nodes (J:=J) (node t p) hi hn
  obtain ⟨Q,hQ,hleft⟩:= exists_left_rank_open s e z hzi hzn
  obtain ⟨a,ha,hsep⟩:= exists_weights_with_open (residualBasis s t)
    (canonicalColumns s t p) ell hell Q hQ
  obtain ⟨V,hV,hr⟩:= hleft a ha
  refine ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,?_,?_,?_⟩
  · exact exact_generic_left_kernel s (z ∘ e.symm) (leftAlpha s e a) V hV hr
  · exact RightStackedRank.exact_right_kernel t (node t p) (weight t p)
      (canonicalInverse t p) (Equiv.refl (Nodes t)) (canonical_left_inverse t p hp)
  · intro X hX
    apply hsep X
    intro i
    rw [← shared_diagonal s t p z hze hn a X i]
    exact hX i
end Chart
end ResearchVerification.Friedland.RectH2.JointEvaluationChart
end
section
namespace ResearchVerification.Friedland.RectH2.ResidualFactorization
open Matrix Module WeightedMoments
section MatrixFactorization
variable {L R A B U V:Type}
variable [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]
omit [Fintype R] in
theorem reconstruct_columns (A₀:Matrix L A ℂ) (I₀:Matrix A L ℂ)
    (M:Matrix L R ℂ) (hI:I₀*A₀=1)
    (hM:∀ j:R, ∃ v:A→ℂ, A₀.mulVec v=fun i => M i j) :
    A₀*(I₀*M)=M:= by
  apply Matrix.ext
  intro i j
  obtain ⟨v,hv⟩:= hM j
  have H:A₀.mulVec (I₀.mulVec (A₀.mulVec v)) = A₀.mulVec v:= by
    have hinner:I₀.mulVec (A₀.mulVec v) = v:= by
      rw [Matrix.mulVec_mulVec,hI,Matrix.one_mulVec]
    rw [hinner]
  rw [hv] at H
  have H':= congrFun H i
  change (∑ k:A,A₀ i k*(∑ l:L,I₀ k l*M l j))=M i j at H'
  simpa only [Matrix.mul_apply] using H'
theorem factor_two_sided (A₀:Matrix L A ℂ) (B₀:Matrix R B ℂ)
    (I₀:Matrix A L ℂ) (J₀:Matrix B R ℂ) (M:Matrix L R ℂ)
    (hI:I₀*A₀=1) (hJ:J₀*B₀=1)
    (hL:∀ j:R, ∃ v:A→ℂ, A₀.mulVec v=fun i => M i j)
    (hR:∀ i:L, ∃ v:B→ℂ, B₀.mulVec v=fun j => M i j) :
    ∃ X:Matrix A B ℂ, M=A₀*X*B₀.transpose:= by
  have hleft:= reconstruct_columns A₀ I₀ M hI hL
  have hrightT:= reconstruct_columns B₀ J₀ M.transpose hJ hR
  have hright:(M*J₀.transpose)*B₀.transpose=M:= by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using
      congrArg (fun N:Matrix R L ℂ => N.transpose) hrightT
  refine ⟨I₀*M*J₀.transpose,?_⟩
  calc
    M = (M*J₀.transpose)*B₀.transpose:= hright.symm
    _ = (A₀*(I₀*M)*J₀.transpose)*B₀.transpose:= by rw [hleft]
    _ = A₀*(I₀*M*J₀.transpose)*B₀.transpose:= by
      simp only [Matrix.mul_assoc]
theorem factor_of_stacked (P:Matrix U L ℂ) (Q:Matrix V R ℂ)
    (A₀:Matrix L A ℂ) (B₀:Matrix R B ℂ)
    (I₀:Matrix A L ℂ) (J₀:Matrix B R ℂ) (M:Matrix L R ℂ)
    (hI:I₀*A₀=1) (hJ:J₀*B₀=1)
    (hPL:LinearMap.ker P.mulVecLin=LinearMap.range A₀.mulVecLin)
    (hQR:LinearMap.ker Q.mulVecLin=LinearMap.range B₀.mulVecLin)
    (hPM:P*M=0) (hQM:Q*M.transpose=0) :
    ∃ X:Matrix A B ℂ, M=A₀*X*B₀.transpose:= by
  apply factor_two_sided A₀ B₀ I₀ J₀ M hI hJ
  · intro j
    have hz:(fun i:L => M i j) ∈ LinearMap.ker P.mulVecLin:= by
      apply LinearMap.mem_ker.mpr
      funext u
      exact congrArg (fun N:Matrix U R ℂ => N u j) hPM
    rw [hPL] at hz
    exact hz
  · intro i
    have hz:(fun j:R => M i j) ∈ LinearMap.ker Q.mulVecLin:= by
      apply LinearMap.mem_ker.mpr
      funext v
      exact congrArg (fun N:Matrix V L ℂ => N v i) hQM
    rw [hQR] at hz
    exact hz
end MatrixFactorization
section Actual
variable {G H N O:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
  [Fintype O] [DecidableEq O]
omit [DecidableEq O] in
theorem actual_factorization (s:G→ℕ) (t:H→ℕ)
    (x:N→ℂ) (y:O→ℂ) (alpha:N→G→ℂ) (beta:O→H→ℂ)
    (V:Matrix (Index s 1) N ℂ) (W:Matrix (Index t 0) O ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (hW:W*evaluation t 0 y beta=1)
    (hL:LinearMap.ker (LeftStackedRank.leftStack s x V).mulVecLin =
      LinearMap.range (columns s 1 x alpha).mulVecLin)
    (hR:LinearMap.ker (RightStackedRank.rightStack t y beta).mulVecLin =
      LinearMap.range (projection t 0 W).transpose.mulVecLin)
    (M:Matrix N O ℂ)
    (hPM:LeftStackedRank.leftStack s x V*M=0)
    (hQM:RightStackedRank.rightStack t y beta*M.transpose=0) :
    ∃ X:Matrix (Input s) (Output t) ℂ,
      M=columns s 1 x alpha*X*projection t 0 W:= by
  have hI:= LeftKernel.columns_left_inverse s 1 x alpha V hV
  have H:= RightStackedRank.selected_inverse t y beta W hW
    (rowIndex t 0) (row_injective t 0)
  have hJ:((evaluation t 0 y beta).submatrix id (rowIndex t 0)).transpose *
      (projection t 0 W).transpose=1:= by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one,projection] using
      congrArg (fun M:Matrix (Output t) (Output t) ℂ => M.transpose) H
  obtain ⟨X,hX⟩:= factor_of_stacked (LeftStackedRank.leftStack s x V)
    (RightStackedRank.rightStack t y beta)
    (columns s 1 x alpha) (projection t 0 W).transpose
    (V.submatrix (colIndex s 1) id)
    ((evaluation t 0 y beta).submatrix id (rowIndex t 0)).transpose
    M hI hJ hL hR hPM hQM
  exact ⟨X,by simpa only [Matrix.transpose_transpose] using hX⟩
theorem residual_zero_of_projection_and_diagonal
    (s:G→ℕ) (t:H→ℕ)
    (x:N→ℂ) (y:O→ℂ) (alpha:N→G→ℂ) (beta:O→H→ℂ)
    (V:Matrix (Index s 1) N ℂ) (W:Matrix (Index t 0) O ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (hW:W*evaluation t 0 y beta=1)
    (hx:∀ n,x n≠0) (hy:∀ j,y j≠0)
    (hL:LinearMap.ker (LeftStackedRank.leftStack s x V).mulVecLin =
      LinearMap.range (columns s 1 x alpha).mulVecLin)
    (hR:LinearMap.ker (RightStackedRank.rightStack t y beta).mulVecLin =
      LinearMap.range (projection t 0 W).transpose.mulVecLin)
    (d:O→N)
    (hsep:∀ X:ActualSupportRank.Residual s t,
      (∀ j:O, (columns s 1 x alpha*X.val*projection t 0 W) (d j) j=0) →
      X=0)
    (M:Matrix N O ℂ)
    (hPM:LeftStackedRank.leftStack s x V*M=0)
    (hQM:RightStackedRank.rightStack t y beta*M.transpose=0)
    (hproj:projection s 1 V*LaurentProjection.laurentWeight x y M*
      columns t 0 y beta=0)
    (hdiag:∀ j:O,M (d j) j=0):M=0:= by
  obtain ⟨X,hX⟩:= actual_factorization s t x y alpha beta V W hV hW
    hL hR M hPM hQM
  have hp:ActualPathBlocks.paired s t X=0:= by
    rw [hX, ActualPathBlocks.actual_projected_paired s t x y alpha beta V W
      hV hW hx hy X] at hproj
    exact hproj
  let Z:ActualSupportRank.Residual s t :=
    ⟨X, LinearMap.mem_ker.mpr hp⟩
  have hz:Z=0:= by
    apply hsep
    intro j
    change (columns s 1 x alpha*X*projection t 0 W) (d j) j=0
    rw [← hX]
    exact hdiag j
  have hz':X=0:= congrArg Subtype.val hz
  rw [hX,hz',Matrix.mul_zero,Matrix.zero_mul]
omit [DecidableEq G] [DecidableEq H] in
theorem diagonal_reindex {J:Type}
    (s:G→ℕ) (t:H→ℕ)
    (e:PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (z:PolynomialRightChart.Nodes t ⊕ J→ℂ)
    (a:SharedWeightOpen.Alpha (PolynomialRightChart.Nodes t) J G→ℂ)
    (W:Matrix (Index t 0) (PolynomialRightChart.Nodes t) ℂ)
    (X:Matrix (Input s) (Output t) ℂ)
    (j:PolynomialRightChart.Nodes t) :
    (columns s 1 (z ∘ e.symm) (LeftRankOpen.leftAlpha s e a)*X*
      projection t 0 W) (e (.inl j)) j =
    (columns s 1 z (fun n g => a (n,g))*X*
      projection t 0 W) (.inl j) j:= by
  classical
  have h (k:Input s) :
      columns s 1 (z ∘ e.symm) (LeftRankOpen.leftAlpha s e a) (e (.inl j)) k =
      columns s 1 z (fun n g => a (n,g)) (.inl j) k:= by
    simp only [columns,Matrix.submatrix_apply,id_eq,evaluation,
      Function.comp_apply,LeftRankOpen.leftAlpha,Equiv.symm_apply_apply]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
  simp only [h]
theorem exists_residual_elimination_chart {J:Type} [Fintype J]
    (s:G→ℕ) (t:H→ℕ)
    (e:PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (hcap:∀ g h, s g-t h≤3*t h+1)
    (hdim:finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t)) :
    ∃ p:PolynomialRightChart.Param t→ℂ,
      MvPolynomial.eval p (RegularRightChart.regularPoly t)≠0 ∧
      ∃ z:PolynomialRightChart.Nodes t ⊕ J→ℂ, Function.Injective z ∧
        (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=PolynomialRightChart.node t p i) ∧
      ∃ a:SharedWeightOpen.Alpha (PolynomialRightChart.Nodes t) J G→ℂ,
      ∃ V:Matrix (Index s 1) (Index s 1) ℂ,
        V*evaluation s 1 (z ∘ e.symm) (LeftRankOpen.leftAlpha s e a)=1 ∧
        (LeftStackedRank.leftStack s (z ∘ e.symm) V).rank =
          2*Fintype.card (Output s) ∧
        ∀ M:Matrix (Index s 1) (PolynomialRightChart.Nodes t) ℂ,
          LeftStackedRank.leftStack s (z ∘ e.symm) V*M=0 →
          RightStackedRank.rightStack t (PolynomialRightChart.node t p)
            (PolynomialRightChart.weight t p)*M.transpose=0 →
          projection s 1 V*
            LaurentProjection.laurentWeight (z ∘ e.symm)
              (PolynomialRightChart.node t p) M*
            columns t 0 (PolynomialRightChart.node t p)
              (PolynomialRightChart.weight t p)=0 →
          (∀ j:PolynomialRightChart.Nodes t,M (e (.inl j)) j=0) →
          M=0:= by
  classical
  obtain ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,hL,hR,hsep⟩ :=
    JointEvaluationChart.exists_joint_chart s t e hcap hdim
  have hW:= RegularRightChart.canonical_left_inverse t p hp
  have hn:= ((RegularRightChart.regular_iff t p).mp hp).1
  refine ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,?_⟩
  intro M hPM hQM hproj hdiag
  apply residual_zero_of_projection_and_diagonal s t (z ∘ e.symm)
    (PolynomialRightChart.node t p) (LeftRankOpen.leftAlpha s e a)
    (PolynomialRightChart.weight t p) V (RegularRightChart.canonicalInverse t p)
    hV hW (fun i => hzn (e.symm i)) hn hL hR (fun j => e (.inl j))
    _ M hPM hQM hproj hdiag
  intro X hX
  apply hsep X
  intro j
  rw [← diagonal_reindex s t e z a (RegularRightChart.canonicalInverse t p) X.val j]
  exact hX j
end Actual
end ResearchVerification.Friedland.RectH2.ResidualFactorization
end
section
namespace ResearchVerification.Friedland.RectH2.ConormalElimination
open Matrix WeightedMoments ActualNormalProjection LoewnerNormal
section Slice
variable {N O J K U V:Type}
variable [Fintype N] [Fintype O] [Fintype J] [Fintype K]
def leftFactors (y:N→J→ℂ):Matrix N J ℂ :=
  Matrix.of y
def rightFactors (owner:O→N) (z:N→K→ℂ):Matrix K O ℂ :=
  Matrix.of (fun k o => z (owner o) k)
omit [Fintype O] in
theorem slice_left_zero (P:Matrix U N ℂ)
    (owner:O→N) (y:N→J→ℂ) (z:N→K→ℂ)
    (F:Fin 3 × J × K→ℂ) (i:Fin 3)
    (hP:P*leftFactors y=0):P*slices owner y z F i=0:= by
  rw [slice_factorization]
  change P*(leftFactors y * Matrix.of (fun j k => F (i,j,k)) *
    rightFactors owner z)=0
  rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P,hP,Matrix.zero_mul,Matrix.zero_mul]
omit [Fintype N] in
theorem slice_right_zero (Q:Matrix O V ℂ)
    (owner:O→N) (y:N→J→ℂ) (z:N→K→ℂ)
    (F:Fin 3 × J × K→ℂ) (i:Fin 3)
    (hQ:rightFactors owner z*Q=0):slices owner y z F i*Q=0:= by
  rw [slice_factorization]
  change (leftFactors y * Matrix.of (fun j k => F (i,j,k)) *
    rightFactors owner z)*Q=0
  rw [Matrix.mul_assoc _ (rightFactors owner z) Q,hQ,Matrix.mul_zero]
theorem slice_recover [DecidableEq J] [DecidableEq K]
    (owner:O→N) (y:N→J→ℂ) (z:N→K→ℂ)
    (L:Matrix J N ℂ) (R:Matrix O K ℂ)
    (hL:L*leftFactors y=1) (hR:rightFactors owner z*R=1)
    (F:Fin 3 × J × K→ℂ) (i:Fin 3)
    (hM:slices owner y z F i=0):∀ j k,F (i,j,k)=0:= by
  let A:Matrix J K ℂ:= Matrix.of (fun j k => F (i,j,k))
  have hA:A=0:= by
    calc
      A = (1:Matrix J J ℂ)*A*(1:Matrix K K ℂ):= by simp
      _ = (L*leftFactors y)*A*(rightFactors owner z*R):= by rw [hL,hR]
      _ = L*(leftFactors y*A*rightFactors owner z)*R:= by
        simp only [Matrix.mul_assoc]
      _ = L*slices owner y z F i*R:= by rw [slice_factorization]; rfl
      _ = 0:= by rw [hM,Matrix.mul_zero,Matrix.zero_mul]
  intro j k
  exact congrArg (fun M:Matrix J K ℂ => M j k) hA
end Slice
section Conormal
variable {N O J K U V:Type}
variable [Fintype N] [Fintype O] [Fintype J] [Fintype K]
variable [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]
noncomputable def direction (x:N→ℂ):N→ℂ :=
  fun n => x n^5-1/x n
omit [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O] in
theorem conormal_weight (own:N→Bool) (owner:O→N)
    (hown:∀ o,own (owner o)=true)
    (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (eps:ℂ) (y:N→J→ℂ) (z:N→K→ℂ)
    (F:Fin 3 × J × K→ℂ)
    (hF:(PartialTangent.matrix own
      (conic x (fun n => x n^2+eps*direction x n)) y z).transpose.mulVec F=0) :
    dividedWeight owner x (direction x) (slices owner y z F 2) =
      LaurentProjection.laurentWeight x (x ∘ owner) (slices owner y z F 2):= by
  have H:= (conormal_iff own
    (conic x (fun n => x n^2+eps*direction x n)) y z F).mp hF
  apply LaurentProjection.actual_weight x (x ∘ owner) _ hn
    (fun o => hn (owner o))
  intro n o he
  have h:n=owner o:= hx he
  subst n
  exact H.1 (owner o) (hown o) 2
theorem conormal_auxiliary (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (own:N→Bool) (owner:O→N) (hown:∀ o,own (owner o)=true)
    (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (eps:ℂ) (heps:eps≠0)
    (y:N→J→ℂ) (z:N→K→ℂ)
    (hP:P*leftFactors y=0) (hQ:rightFactors owner z*Q=0)
    (F:Fin 3 × J × K→ℂ)
    (hF:(PartialTangent.matrix own
      (conic x (fun n => x n^2+eps*direction x n)) y z).transpose.mulVec F=0) :
    P*LaurentProjection.laurentWeight x (x ∘ owner)
      (slices owner y z F 2)*Q=0:= by
  have H:= actual_identity own owner hown x (direction x) hx eps y z F hF
  rw [conormal_weight own owner hown x hx hn eps y z F hF] at H
  exact projected_equation P Q _ _ _ x (x ∘ owner) eps heps
    (slice_left_zero P owner y z F 2 hP)
    (slice_right_zero Q owner y z F 2 hQ)
    (slice_left_zero P owner y z F 1 hP) H
theorem conormal_base_zero (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (own:N→Bool) (owner:O→N) (hown:∀ o,own (owner o)=true)
    (x:N→ℂ) (hx:Function.Injective x)
    (y:N→J→ℂ) (z:N→K→ℂ)
    (hP:P*leftFactors y=0) (hQ:rightFactors owner z*Q=0)
    (L:Matrix J N ℂ) (R:Matrix O K ℂ)
    (hL:L*leftFactors y=1) (hR:rightFactors owner z*R=1)
    (hkill:∀ M:Matrix N O ℂ,
      P*M=0→M*Q=0 →
      P*diagonal x*M=0→M*diagonal (x ∘ owner)*Q=0 →
      P*LaurentProjection.laurentWeight x (x ∘ owner) M*Q=0 →
      (∀ o,M (owner o) o=0)→M=0)
    (F:Fin 3 × J × K→ℂ)
    (hF:(PartialTangent.matrix own
      (conic x (fun n => x n^2)) y z).transpose.mulVec F=0)
    (hAux:P*LaurentProjection.laurentWeight x (x ∘ owner)
      (slices owner y z F 2)*Q=0):F=0:= by
  have hF':(PartialTangent.matrix own
      (conic x (fun n => x n^2+0*direction x n)) y z).transpose.mulVec F=0:= by
    simpa only [zero_mul,add_zero] using hF
  have H:= actual_identity own owner hown x (direction x) hx 0 y z F hF'
  rw [zero_smul,add_zero] at H
  have hPM:= slice_left_zero P owner y z F 2 hP
  have hMQ:= slice_right_zero Q owner y z F 2 hQ
  have hMom:= base_moments P Q _ _ x (x ∘ owner) hPM hMQ
    (slice_left_zero P owner y z F 1 hP)
    (slice_right_zero Q owner y z F 1 hQ) H
  have hC:= (conormal_iff own (conic x (fun n => x n^2)) y z F).mp hF
  have hdiag (o:O):slices owner y z F 2 (owner o) o=0 :=
    hC.1 (owner o) (hown o) 2
  have h2:= hkill _ hPM hMQ hMom.1 hMom.2 hAux hdiag
  have h1:slices owner y z F 1=0:= by
    simpa only [h2,Matrix.mul_zero,Matrix.zero_mul,add_zero] using H
  have h0:slices owner y z F 0=0:= by
    ext n o
    have hh:= conic_left x (fun n => x n^2) y z F n (owner o) (hC.2.2 n)
    change slices owner y z F 0 n o + x n*slices owner y z F 1 n o +
      x n^2*slices owner y z F 2 n o=0 at hh
    simpa only [h1,h2,Matrix.zero_apply,mul_zero,add_zero] using hh
  funext a
  obtain ⟨i,j,k⟩:= a
  fin_cases i
  · exact slice_recover owner y z L R hL hR F 0 h0 j k
  · exact slice_recover owner y z L R hL hR F 1 h1 j k
  · exact slice_recover owner y z L R hL hR F 2 h2 j k
end Conormal
end ResearchVerification.Friedland.RectH2.ConormalElimination
end
section
namespace ResearchVerification.Friedland.RectH2.RationalPoleProjection
open Matrix WeightedMoments LaurentProjection ActualPathBlocks
open scoped BigOperators
theorem pole_divided (x y lam:ℂ)
    (hx:x≠lam) (hy:y≠lam) (hxy:x≠y) :
    ((x-lam)⁻¹-(y-lam)⁻¹)/(x-y)= -((x-lam)⁻¹*(y-lam)⁻¹):= by
  field_simp [sub_ne_zero.mpr hx,sub_ne_zero.mpr hy,sub_ne_zero.mpr hxy]
  ring
section Pole
variable {N O:Type}
noncomputable def poleWeight (x:N→ℂ) (y:O→ℂ)
    (lam:ℂ) (M:Matrix N O ℂ):Matrix N O ℂ :=
  weight (fun n => (x n-lam)⁻¹) (fun o => (y o-lam)⁻¹) M
theorem divided_pole_weight (x:N→ℂ) (y:O→ℂ)
    (lam:ℂ) (M:Matrix N O ℂ)
    (hx:∀ n,x n≠lam) (hy:∀ o,y o≠lam)
    (hdiag:∀ n o,x n=y o→M n o=0) :
    (fun n o => (((x n-lam)⁻¹-(y o-lam)⁻¹)/(x n-y o))*M n o :
      Matrix N O ℂ) = -poleWeight x y lam M:= by
  ext n o
  by_cases h:x n=y o
  · simp [poleWeight,weight,hdiag n o h]
  · rw [pole_divided _ _ _ (hx n) (hy o) h]
    simp only [poleWeight,weight,Matrix.neg_apply]
    ring
end Pole
section Projection
variable {I N O H U V:Type} [Fintype N] [Fintype O]
  [Fintype U] [Fintype V] [DecidableEq N] [DecidableEq O]
theorem project_pole (P:Matrix I N ℂ) (A:Matrix N U ℂ)
    (X:Matrix U V ℂ) (B:Matrix V O ℂ) (Q:Matrix O H ℂ)
    (x:N→ℂ) (y:O→ℂ) (lam:ℂ) :
    P*poleWeight x y lam (A*X*B)*Q =
      (P*diagonal (fun n => (x n-lam)⁻¹)*A)*X*
      (B*diagonal (fun o => (y o-lam)⁻¹)*Q):= by
  exact project_weight P A X B Q _ _
end Projection
section Free
variable {G N:Type} [Fintype G] [Fintype N]
  [DecidableEq G] [DecidableEq N]
theorem free_selected_moment (s:G→ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s 1) N ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (F:Matrix (Output s) (Index s 1) ℂ)
    (d:N→ℂ) (c:Input s→Index s 1)
    (hc:∀ n i,d n*evaluation s 1 x alpha n (colIndex s 1 i)=
      evaluation s 1 x alpha n (c i)) :
    (F*V)*diagonal d*columns s 1 x alpha=F.submatrix id c:= by
  have hE:diagonal d*columns s 1 x alpha =
      (evaluation s 1 x alpha).submatrix id c:= by
    ext n i
    rw [Matrix.diagonal_mul]
    exact hc n i
  have hI:V*(evaluation s 1 x alpha).submatrix id c=selector c:= by
    ext j i
    change (V*evaluation s 1 x alpha) j (c i)=(if j=c i then 1 else 0)
    rw [hV,Matrix.one_apply]
  rw [Matrix.mul_assoc (F*V),hE,Matrix.mul_assoc F,hI]
  ext o i
  exact right_select F c o i
theorem free_preserves_moments (s:G→ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s 1) N ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (hx:∀ n,x n≠0)
    (F:Matrix (Output s) (Index s 1) ℂ)
    (h0:∀ o i,F o (colIndex s 1 i)=0)
    (h1:∀ o i,F o (oneIndex s 1 i)=0)
    (hm:∀ o i,F o (rowIndex s 1 (low s i))=
      (if o=low s i then 1 else 0))
    (h2:∀ o i,F o (rowIndex s 1 (high s i))=
      (if o=high s i then 1 else 0)) :
    (F*V)*columns s 1 x alpha=0 ∧
    (F*V)*diagonal x*columns s 1 x alpha=0 ∧
    (F*V)*diagonal (fun n => (x n)⁻¹)*columns s 1 x alpha=selector (low s) ∧
    (F*V)*diagonal (fun n => (x n)^2)*columns s 1 x alpha=selector (high s):= by
  have e0:= free_selected_moment s x alpha V hV F (fun _ => 1)
    (colIndex s 1) (fun n i => one_mul _)
  simp only [Matrix.diagonal_one,Matrix.mul_one] at e0
  refine ⟨?_,?_,?_,?_⟩
  · rw [e0]
    ext o i
    exact h0 o i
  · rw [free_selected_moment s x alpha V hV F x (oneIndex s 1)
      (fun n i => eval_one s 1 x alpha n i)]
    ext o i
    exact h1 o i
  · rw [free_selected_moment s x alpha V hV F (fun n => (x n)⁻¹)
      (rowIndex s 1 ∘ low s) (fun n i => eval_inverse s 1 x alpha n i (hx n))]
    ext o i
    exact hm o i
  · rw [free_selected_moment s x alpha V hV F (fun n => (x n)^2)
      (rowIndex s 1 ∘ high s) (fun n i => eval_two s 1 x alpha n i)]
    ext o i
    exact h2 o i
end Free
end ResearchVerification.Friedland.RectH2.RationalPoleProjection
end
section
namespace ResearchVerification.Friedland.RectH2.PoleInterpolation
open scoped BigOperators
open Polynomial Module
variable {L P:Type} [Fintype L] [Fintype P]
section Allocated
variable {B U:Type} {S T:B→Type} [Fintype U]
  [∀ b,Fintype (S b)] [∀ b,Fintype (T b)]
end Allocated
end ResearchVerification.Friedland.RectH2.PoleInterpolation
end
section
namespace ResearchVerification.Friedland.RectH2.PoleQuartic
open scoped BigOperators
open Polynomial
end ResearchVerification.Friedland.RectH2.PoleQuartic
end
section
namespace ResearchVerification.Friedland.RectH2.PoleFinitePerturbation
open Matrix Module Filter
open scoped BigOperators Topology
section Rank
variable {I J:Type} [Fintype I] [Fintype J]
end Rank
section Pole
variable {B L A G P:Type} [Fintype B] [Fintype L] [Fintype A]
  [Fintype G] [Fintype P]
end Pole
section AllNodes
variable {I J U:Type} [Fintype I] [Fintype J] [Fintype U]
end AllNodes
section MovingPole
variable {B L A G P:Type} [Fintype B] [Fintype L] [Fintype A]
  [Fintype G] [Fintype P]
end MovingPole
end ResearchVerification.Friedland.RectH2.PoleFinitePerturbation
end
section
namespace ResearchVerification.Friedland.RectH2.TriangularPoleInterpolation
open Polynomial
open scoped BigOperators
theorem eval_fin_le (m:ℕ) (P:Polynomial ℂ)
    (hd:P.natDegree+1 ≤ m) (z:ℂ) :
    (∑ j:Fin m, P.coeff j.val*z^j.val) = P.eval z:= by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < m from hd)]
  exact Fin.sum_univ_eq_sum_range (fun i => P.coeff i*z^i) m
noncomputable def poleInterpolant {m:ℕ} (x:Fin m→ℂ) (lam:ℂ) :
    Polynomial ℂ :=
  Lagrange.interpolate Finset.univ x (fun i => x i/(x i-lam))
theorem pole_degree {m:ℕ} (x:Fin m→ℂ) (hx:Function.Injective x)
    (lam:ℂ):(poleInterpolant x lam).natDegree ≤ m-1:= by
  classical
  unfold poleInterpolant
  rw [Lagrange.interpolate_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add,Lagrange.natDegree_basis hx.injOn hi]
  simp
theorem pole_at_node {m:ℕ} (x:Fin m→ℂ) (hx:Function.Injective x)
    (lam:ℂ) (i:Fin m) :
    (poleInterpolant x lam).eval (x i) = x i/(x i-lam) :=
  Lagrange.eval_interpolate_at_node (fun j => x j/(x j-lam)) hx.injOn (Finset.mem_univ i)
theorem pole_identity {m:ℕ} (hm:0 < m)
    (x:Fin m→ℂ) (hx:Function.Injective x)
    (lam:ℂ) (hl:∀ i, x i ≠ lam) :
    let f:= Lagrange.nodal Finset.univ x
    (Polynomial.X-Polynomial.C lam)*poleInterpolant x lam =
      Polynomial.X-Polynomial.C (lam/f.eval lam)*f:= by
  classical
  dsimp only
  let f:= Lagrange.nodal Finset.univ x
  let P:= poleInterpolant x lam
  let Q:= (Polynomial.X-Polynomial.C lam)*P-Polynomial.X+
      Polynomial.C (lam/f.eval lam)*f
  have hf:f.eval lam ≠ 0:= by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hl i)
  have hfd:f.natDegree=m:= by simp [f]
  have hPd:P.natDegree ≤ m-1:= pole_degree x hx lam
  have hmul:((Polynomial.X-Polynomial.C lam)*P).natDegree ≤ m :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_sub_C]; omega)
  have hX:(Polynomial.X:Polynomial ℂ).natDegree ≤ m:= by rw [Polynomial.natDegree_X]; omega
  have hsub:((Polynomial.X-Polynomial.C lam)*P-Polynomial.X).natDegree ≤ m :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hmul hX)
  have hconst:(Polynomial.C (lam/f.eval lam)*f).natDegree ≤ m :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C,hfd,zero_add])
  have hQd:Q.natDegree ≤ m :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hsub hconst)
  let nodes:Fin m ⊕ Unit→ℂ:= Sum.elim x (fun _ => lam)
  have hn:Function.Injective nodes:= by
    intro i j he
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (hx he)
    · exact (hl i he).elim
    · exact (hl j he.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have hQeval (i:Fin m ⊕ Unit):Q.eval (nodes i)=0:= by
    rcases i with i|i
    · change Q.eval (x i)=0
      have hf0:f.eval (x i)=0 :=
        Lagrange.eval_nodal_at_node (v:=x) (Finset.mem_univ i)
      have hp0:P.eval (x i)=x i/(x i-lam):= pole_at_node x hx lam i
      have hcancel:(x i-lam)*(x i/(x i-lam))=x i:= by
        rw [mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr (hl i))]
      simp only [Q,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,hf0,hp0,hcancel,sub_self,mul_zero,add_zero]
    · change Q.eval lam=0
      simp only [Q,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_mul,zero_sub,
        div_mul_cancel₀ _ hf,neg_add_cancel]
  have hcard:Q.natDegree < Fintype.card (Fin m ⊕ Unit):= by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  have hzero:Q=0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hn hQeval hcard
  change (Polynomial.X-Polynomial.C lam)*P=
    Polynomial.X-Polynomial.C (lam/f.eval lam)*f
  apply sub_eq_zero.mp
  calc
    _ = Q:= by dsimp only [Q]; ring
    _ = 0:= hzero
theorem pole_residual {m:ℕ} (hm:0 < m)
    (x:Fin m→ℂ) (hx:Function.Injective x)
    (lam z:ℂ) (hl:∀ i, x i ≠ lam) (hz:z ≠ lam) :
    let f:= Lagrange.nodal Finset.univ x
    z/(z-lam)-(poleInterpolant x lam).eval z =
      lam*f.eval z/((z-lam)*f.eval lam):= by
  dsimp only
  let f:= Lagrange.nodal Finset.univ x
  let P:= poleInterpolant x lam
  have hf:f.eval lam ≠ 0:= by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hl i)
  have H:= congrArg (Polynomial.eval z) (pole_identity hm x hx lam hl)
  have he:(z-lam)*P.eval z=z-(lam/f.eval lam)*f.eval z:= by
    simpa only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C] using H
  change z/(z-lam)-P.eval z=lam*f.eval z/((z-lam)*f.eval lam)
  apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hz) hf)).mpr
  calc
    _ = ((z/(z-lam))*(z-lam)-(z-lam)*P.eval z)*f.eval lam:= by ring
    _ = (z-(z-(lam/f.eval lam)*f.eval z))*f.eval lam:= by
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hz),he]
    _ = (lam/f.eval lam)*f.eval lam*f.eval z:= by ring
    _ = lam*f.eval z:= by rw [div_mul_cancel₀ _ hf]
theorem pole_top_five (x:Fin 5→ℂ) (hx:Function.Injective x)
    (lam:ℂ) (hl:∀ i, x i ≠ lam) :
    let f:= Lagrange.nodal Finset.univ x
    (poleInterpolant x lam).coeff 4 = -(lam/f.eval lam):= by
  dsimp only
  let f:= Lagrange.nodal Finset.univ x
  let P:= poleInterpolant x lam
  have hfd:f.natDegree=5:= by simp [f]
  have hf5:f.coeff 5=1:= by
    rw [← hfd]
    change f.leadingCoeff=1
    exact Lagrange.nodal_monic
  have hPd:P.natDegree ≤ 4:= pole_degree x hx lam
  have hp5:P.coeff 5=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have H:= congrArg (fun q:Polynomial ℂ => q.coeff 5)
    (pole_identity (by decide:0 < 5) x hx lam hl)
  change (((Polynomial.X-Polynomial.C lam)*P).coeff 5)=
    (Polynomial.X-Polynomial.C (lam/f.eval lam)*f).coeff 5 at H
  rw [sub_mul,Polynomial.coeff_sub,Polynomial.coeff_X_mul P 4,
    Polynomial.coeff_C_mul,hp5,mul_zero,sub_zero,
    Polynomial.coeff_sub,Polynomial.coeff_C_mul,hf5,mul_one] at H
  have hx5:(Polynomial.X:Polynomial ℂ).coeff 5=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp)
  rw [hx5,zero_sub] at H
  exact H
noncomputable def highInterpolant (x:Fin 4→ℂ) (lam:ℂ) :
    Polynomial ℂ:= poleInterpolant x lam
theorem high_degree (x:Fin 4→ℂ) (hx:Function.Injective x)
    (lam:ℂ):(highInterpolant x lam).natDegree ≤ 3 :=
  pole_degree x hx lam
theorem high_at_node (x:Fin 4→ℂ) (hx:Function.Injective x)
    (lam:ℂ) (i:Fin 4) :
    (highInterpolant x lam).eval (x i) = x i/(x i-lam) :=
  pole_at_node x hx lam i
theorem high_residual (x:Fin 4→ℂ) (hx:Function.Injective x)
    (lam z:ℂ) (hl:∀ i, x i ≠ lam) (hz:z ≠ lam) :
    let f:= Lagrange.nodal Finset.univ x
    z/(z-lam)-(highInterpolant x lam).eval z =
      lam*f.eval z/((z-lam)*f.eval lam) :=
  pole_residual (by decide:0 < 4) x hx lam z hl hz
end ResearchVerification.Friedland.RectH2.TriangularPoleInterpolation
end
section
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments TriangularPoleInterpolation
open scoped BigOperators
variable {B L:Type}
abbrev lengths:B ⊕ L→ℕ:= Sum.elim (fun _ => 1) (fun _ => 0)
abbrev Nodes (B L:Type):= Index (lengths (B:=B) (L:=L)) 0
def highNode (b:B) (i:Fin 4):Nodes B L:= ⟨.inl b,i⟩
def lowNode (l:L):Nodes B L:= ⟨.inr l,0⟩
def nodes (x:B→Fin 4→ℂ) (z:L→ℂ):Nodes B L→ℂ
  | ⟨.inl b,i⟩ => x b i
  | ⟨.inr l,_⟩ => z l
def weights [DecidableEq B] [DecidableEq L] (beta:B→L→ℂ) :
    Nodes B L→B ⊕ L→ℂ
  | ⟨.inl b,_⟩,.inl c => if c=b then 1 else 0
  | ⟨.inl _,_⟩,.inr _ => 0
  | ⟨.inr l,_⟩,.inl b => beta b l
  | ⟨.inr l,_⟩,.inr k => if k=l then 1 else 0
noncomputable def chart [DecidableEq B] [DecidableEq L]
    (x:B→Fin 4→ℂ) (z:L→ℂ) (beta:B→L→ℂ) :
    Matrix (Nodes B L) (Nodes B L) ℂ :=
  evaluation lengths 0 (nodes x z) (weights beta)
section Actions
variable [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
theorem high_action (x:B→Fin 4→ℂ) (z:L→ℂ)
    (beta:B→L→ℂ) (v:Nodes B L→ℂ) (b:B) (i:Fin 4) :
    (chart x z beta).mulVec v (highNode b i) =
      (x b i)⁻¹*(∑ j:Fin 4,(x b i)^j.val*v (highNode b j)):= by
  classical
  change (∑ n:Nodes B L, chart x z beta (highNode b i) n*v n)=_
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ c:B,∑ j:Fin 4,
    (if c=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^j.val*v (highNode c j))+
    (∑ k:L,∑ j:Fin 1,0*(x b i)⁻¹*(x b i)^j.val*v ⟨.inr k,j⟩)=_
  have h:(∑ c:B,∑ j:Fin 4,
    (if c=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^j.val*v (highNode c j))=
    ∑ j:Fin 4,(x b i)⁻¹*(x b i)^j.val*v (highNode b j):= by
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hne
      simp [hne]
    · simp
  rw [h]
  simp only [zero_mul,Finset.sum_const_zero,add_zero,mul_assoc,Finset.mul_sum]
theorem low_action (x:B→Fin 4→ℂ) (z:L→ℂ)
    (beta:B→L→ℂ) (v:Nodes B L→ℂ) (l:L) :
    (chart x z beta).mulVec v (lowNode l) =
      (z l)⁻¹*((∑ b:B,beta b l*
        (∑ j:Fin 4,(z l)^j.val*v (highNode b j)))+v (lowNode l)):= by
  classical
  change (∑ n:Nodes B L, chart x z beta (lowNode l) n*v n)=_
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ b:B,∑ j:Fin 4,beta b l*(z l)⁻¹*(z l)^j.val*v (highNode b j))+
    (∑ k:L,∑ j:Fin 1,(if k=l then (1:ℂ) else 0)*(z l)⁻¹*
      (z l)^j.val*v ⟨.inr k,j⟩)=_
  have h:(∑ k:L,∑ j:Fin 1,(if k=l then (1:ℂ) else 0)*(z l)⁻¹*
      (z l)^j.val*v ⟨.inr k,j⟩)=(z l)⁻¹*v (lowNode l):= by
    rw [Finset.sum_eq_single l]
    · simp [lowNode]
      exact Or.inl rfl
    · intro k _ hne
      simp [hne]
    · simp
  rw [h,mul_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem chart_injective (x:B→Fin 4→ℂ) (z:L→ℂ)
    (beta:B→L→ℂ) (hx:∀ b,Function.Injective (x b))
    (hx0:∀ b i,x b i ≠ 0) (hz0:∀ l,z l ≠ 0) :
    Function.Injective (chart x z beta).mulVec:= by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  have hh (b:B):(fun j:Fin 4 => v (highNode b j))=0:= by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hx b)
    intro i
    have H:= congrFun hv (highNode b i)
    rw [high_action] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hx0 b i))
  have hhigh (b:B) (j:Fin 4):v (highNode b j)=0:= congrFun (hh b) j
  have hlow (l:L):v (lowNode l)=0:= by
    have H:= congrFun hv (lowNode l)
    rw [low_action] at H
    simp only [hhigh,mul_zero,Finset.sum_const_zero,zero_add] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hz0 l))
  funext n
  rcases n with ⟨b,i⟩
  rcases b with b|l
  · exact hhigh b i
  · have he:i=0:= Subsingleton.elim (α:= Fin 1) _ _
    subst i
    exact hlow l
theorem exists_inverse (x:B→Fin 4→ℂ) (z:L→ℂ)
    (beta:B→L→ℂ) (hx:∀ b,Function.Injective (x b))
    (hx0:∀ b i,x b i ≠ 0) (hz0:∀ l,z l ≠ 0) :
    ∃ V:Matrix (Nodes B L) (Nodes B L) ℂ,V*chart x z beta=1:= by
  obtain ⟨C,hC⟩:= Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (FiniteDeformation.transpose_surjective _ (chart_injective x z beta hx hx0 hz0))
  refine ⟨C.transpose,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
    using congrArg (fun M:Matrix (Nodes B L) (Nodes B L) ℂ => M.transpose) hC
end Actions
section Pole
variable [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
theorem inverse_pole_entry (x:B→Fin 4→ℂ) (z:L→ℂ)
    (beta:B→L→ℂ) (V:Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV:V*chart x z beta=1)
    (hx:∀ b,Function.Injective (x b)) (hx0:∀ b i,x b i ≠ 0)
    (hz0:∀ l,z l ≠ 0) (lam:ℂ)
    (hxl:∀ b i,x b i ≠ lam) (hzl:∀ l,z l ≠ lam)
    (b:B) (l:L) :
    let f:= Lagrange.nodal Finset.univ (x b)
    (V.mulVec (fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))) (lowNode l) =
      beta b l*lam*f.eval (z l)/((z l-lam)*f.eval lam):= by
  classical
  dsimp only
  let P:= highInterpolant (x b) lam
  let v:Nodes B L→ℂ:= fun n =>
    match n with
    | ⟨.inl c,i⟩ => if c=b then P.coeff i.val else 0
    | ⟨.inr k,_⟩ => beta b k*(z k/(z k-lam)-P.eval (z k))
  let rhs:Nodes B L→ℂ:= fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1)
  have hpoly (w:ℂ) :
      (∑ j:Fin 4,w^j.val*P.coeff j.val)=P.eval w:= by
    simpa only [mul_comm] using eval_fin_le 4 P
      (by have H:= high_degree (x b) (hx b) lam; change P.natDegree ≤ 3 at H; omega) w
  have hrow (c:B) (w:ℂ) :
      (∑ j:Fin 4,w^j.val*v (highNode c j))=
        if c=b then P.eval w else 0:= by
    by_cases he:c=b
    · subst c
      simp only [v,highNode,if_pos rfl]
      exact hpoly w
    · simp [v,highNode,he]
  have hsol:(chart x z beta).mulVec v=rhs:= by
    funext n
    rcases n with ⟨c,i⟩
    rcases c with c|k
    · change (chart x z beta).mulVec v (highNode c i)=rhs (highNode c i)
      rw [high_action x z beta v c i,hrow]
      by_cases he:c=b
      · subst c
        rw [if_pos rfl]
        have H:P.eval (x b i)=x b i/(x b i-lam) :=
          high_at_node (x b) (hx b) lam i
        rw [H]
        change (x b i)⁻¹*(x b i/(x b i-lam))=
          (x b i-lam)⁻¹*((if b=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^1)
        rw [if_pos rfl]
        field_simp [hx0 b i,sub_ne_zero.mpr (hxl b i)]
      · rw [if_neg he,mul_zero]
        change 0=(x c i-lam)⁻¹*
          ((if b=c then (1:ℂ) else 0)*(x c i)⁻¹*(x c i)^1)
        simp [Ne.symm he]
    · have hi:i=0:= Subsingleton.elim (α:= Fin 1) _ _
      subst i
      change (chart x z beta).mulVec v (lowNode k)=rhs (lowNode k)
      rw [low_action]
      simp_rw [hrow]
      have H:(∑ c:B,beta c k*(if c=b then P.eval (z k) else 0))=
          beta b k*P.eval (z k):= by
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hne
          simp [hne]
        · simp
      rw [H]
      change (z k)⁻¹*(beta b k*P.eval (z k)+
        beta b k*(z k/(z k-lam)-P.eval (z k)))=
          (z k-lam)⁻¹*(beta b k*(z k)⁻¹*(z k)^1)
      field_simp [hz0 k,sub_ne_zero.mpr (hzl k)]
      all_goals ring
  have H:= congrArg (fun w => V.mulVec w) hsol
  rw [Matrix.mulVec_mulVec,hV,Matrix.one_mulVec] at H
  have He:= congrFun H (lowNode l)
  change beta b l*(z l/(z l-lam)-P.eval (z l))=
    V.mulVec rhs (lowNode l) at He
  change V.mulVec rhs (lowNode l)=_
  rw [← He]
  have hh:= high_residual (x b) (hx b) lam (z l) (hxl b) (hzl l)
  change z l/(z l-lam)-P.eval (z l)=_ at hh
  rw [hh]
  ring
theorem selected_pole_entry (x:B→Fin 4→ℂ) (z:L→ℂ)
    (beta:B→L→ℂ) (V:Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV:V*chart x z beta=1)
    (hx:∀ b,Function.Injective (x b)) (hx0:∀ b i,x b i ≠ 0)
    (hz0:∀ l,z l ≠ 0) (lam:ℂ)
    (hxl:∀ b i,x b i ≠ lam) (hzl:∀ l,z l ≠ lam)
    (b:B) (l:L) :
    let f:= Lagrange.nodal Finset.univ (x b)
    (projection lengths 0 V * diagonal (fun n:Nodes B L => (nodes x z n-lam)⁻¹) *
      columns lengths 0 (nodes x z) (weights beta)) ⟨.inr l,0⟩ ⟨.inl b,(0:Fin 1)⟩ =
      beta b l*lam*f.eval (z l)/((z l-lam)*f.eval lam):= by
  dsimp only
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,projection,columns,Matrix.submatrix_apply,id_eq]
  change (∑ n:Nodes B L,V (lowNode l) n*(nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))=_
  simp_rw [show ∀ n, V (lowNode l) n*(nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1) = V (lowNode l) n*((nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1)) from fun n => mul_assoc _ _ _]
  exact inverse_pole_entry x z beta V hV hx hx0 hz0 lam hxl hzl b l
theorem prescribe_single_pole
    (x:B→Fin 4→ℂ) (z:L→ℂ)
    (hx:∀ b,Function.Injective (x b))
    (hx0:∀ b i,x b i ≠ 0) (hz0:∀ l,z l ≠ 0)
    (lam:ℂ) (hlam:lam ≠ 0)
    (hxl:∀ b i,x b i ≠ lam) (hzl:∀ l,z l ≠ lam)
    (hxz:∀ b i l,x b i ≠ z l)
    (M:Matrix B L ℂ) :
    ∃ beta:B→L→ℂ,
      ∃ V:Matrix (Nodes B L) (Nodes B L) ℂ,
        V*chart x z beta=1 ∧
        ∀ b l,
          (projection lengths 0 V *
            diagonal (fun n:Nodes B L => (nodes x z n-lam)⁻¹) *
            columns lengths 0 (nodes x z) (weights beta))
              ⟨.inr l,0⟩ ⟨.inl b,(0:Fin 1)⟩=M b l:= by
  classical
  let f (b:B):= Lagrange.nodal Finset.univ (x b)
  have hf (b:B):(f b).eval lam ≠ 0:= by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hxl b i)
  have hfz (b:B) (l:L):(f b).eval (z l) ≠ 0:= by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hxz b i l)
  let a (b:B) (l:L) :=
    lam*(f b).eval (z l)/((z l-lam)*(f b).eval lam)
  have ha (b:B) (l:L):a b l ≠ 0 :=
    div_ne_zero (mul_ne_zero hlam (hfz b l))
      (mul_ne_zero (sub_ne_zero.mpr (hzl l)) (hf b))
  let beta (b:B) (l:L):= M b l/a b l
  obtain ⟨V,hV⟩:= exists_inverse x z beta hx hx0 hz0
  refine ⟨beta,V,hV,?_⟩
  intro b l
  rw [selected_pole_entry x z beta V hV hx hx0 hz0 lam hxl hzl b l]
  change beta b l*lam*(f b).eval (z l)/
    ((z l-lam)*(f b).eval lam)=M b l
  calc
    _ = beta b l*a b l:= by
      simp only [a,div_eq_mul_inv]
      ring
    _ = M b l:= div_mul_cancel₀ _ (ha b l)
end Pole
section ActualMultiPole
variable {A G P:Type} [Fintype B] [Fintype L] [Fintype A]
  [Fintype G] [Fintype P] [DecidableEq B] [DecidableEq L]
end ActualMultiPole
end ResearchVerification.Friedland.RectH2.TriangularRightChart
end
section
namespace ResearchVerification.Friedland.RectH2.TriangularLeftChart
open Matrix WeightedMoments TriangularPoleInterpolation Polynomial
open scoped BigOperators
variable {B L:Type}
abbrev lengths:B ⊕ L→ℕ:= Sum.elim (fun _ => 1) (fun _ => 0)
abbrev Nodes (B L:Type):= Index (lengths (B:=B) (L:=L)) 1
def highNode (b:B) (i:Fin 5):Nodes B L:= ⟨.inl b,i⟩
def lowNode (l:L) (i:Fin 2):Nodes B L:= ⟨.inr l,i⟩
def nodes (x:B→Fin 5→ℂ) (z:L→Fin 2→ℂ) :
    Nodes B L→ℂ
  | ⟨.inl b,i⟩ => x b i
  | ⟨.inr l,i⟩ => z l i
def weights [DecidableEq B] [DecidableEq L] (beta:B→L→Fin 2→ℂ) :
    Nodes B L→B ⊕ L→ℂ
  | ⟨.inl b,_⟩,.inl c => if c=b then 1 else 0
  | ⟨.inl _,_⟩,.inr _ => 0
  | ⟨.inr l,i⟩,.inl b => beta b l i
  | ⟨.inr l,_⟩,.inr k => if k=l then 1 else 0
noncomputable def chart [DecidableEq B] [DecidableEq L]
    (x:B→Fin 5→ℂ) (z:L→Fin 2→ℂ)
    (beta:B→L→Fin 2→ℂ):Matrix (Nodes B L) (Nodes B L) ℂ :=
  evaluation lengths 1 (nodes x z) (weights beta)
noncomputable def highValue (v:Nodes B L→ℂ) (b:B) (w:ℂ):ℂ :=
  ∑ j:Fin 5,w^j.val*v (highNode b j)
noncomputable def lowValue (v:Nodes B L→ℂ) (l:L) (w:ℂ):ℂ :=
  ∑ j:Fin 2,w^j.val*v (lowNode l j)
section Chart
variable [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
theorem high_action (x:B→Fin 5→ℂ) (z:L→Fin 2→ℂ)
    (beta:B→L→Fin 2→ℂ) (v:Nodes B L→ℂ) (b:B) (i:Fin 5) :
    (chart x z beta).mulVec v (highNode b i) =
      (x b i)⁻¹*highValue v b (x b i):= by
  classical
  change (∑ n:Nodes B L, chart x z beta (highNode b i) n*v n)=_
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ c:B,∑ j:Fin 5,
    (if c=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^j.val*v (highNode c j))+
    (∑ k:L,∑ j:Fin 2,0*(x b i)⁻¹*(x b i)^j.val*v (lowNode k j))=_
  have h:(∑ c:B,∑ j:Fin 5,
    (if c=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^j.val*v (highNode c j))=
    ∑ j:Fin 5,(x b i)⁻¹*(x b i)^j.val*v (highNode b j):= by
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hne
      simp [hne]
    · simp
  rw [h]
  simp only [zero_mul,Finset.sum_const_zero,add_zero,highValue,mul_assoc,Finset.mul_sum]
theorem low_action (x:B→Fin 5→ℂ) (z:L→Fin 2→ℂ)
    (beta:B→L→Fin 2→ℂ) (v:Nodes B L→ℂ) (l:L) (i:Fin 2) :
    (chart x z beta).mulVec v (lowNode l i) =
      (z l i)⁻¹*((∑ b:B,beta b l i*highValue v b (z l i))+
        lowValue v l (z l i)):= by
  classical
  change (∑ n:Nodes B L, chart x z beta (lowNode l i) n*v n)=_
  rw [Fintype.sum_sigma,Fintype.sum_sum_type]
  change (∑ b:B,∑ j:Fin 5,beta b l i*(z l i)⁻¹*
      (z l i)^j.val*v (highNode b j))+
    (∑ k:L,∑ j:Fin 2,(if k=l then (1:ℂ) else 0)*(z l i)⁻¹*
      (z l i)^j.val*v (lowNode k j))=_
  have hlow:(∑ k:L,∑ j:Fin 2,(if k=l then (1:ℂ) else 0)*(z l i)⁻¹*
      (z l i)^j.val*v (lowNode k j))=(z l i)⁻¹*lowValue v l (z l i):= by
    rw [Finset.sum_eq_single l]
    · simp only [ite_true,one_mul,lowValue,Finset.mul_sum,mul_assoc]
    · intro k _ hne
      simp [hne]
    · simp
  rw [hlow,mul_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [highValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem inverse_coordinates (x:B→Fin 5→ℂ) (z:L→Fin 2→ℂ)
    (beta:B→L→Fin 2→ℂ) (V:Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV:V*chart x z beta=1)
    (hx:∀ b,Function.Injective (x b)) (hx0:∀ b i,x b i ≠ 0)
    (hz0:∀ l i,z l i ≠ 0)
    (b:B) (P:Polynomial ℂ) (hdeg:P.natDegree ≤ 4)
    (rhs:Nodes B L→ℂ)
    (hR:∀ c i,rhs (highNode c i) =
      (x c i)⁻¹*(if c=b then P.eval (x c i) else 0)) :
    (∀ c j,(V.mulVec rhs) (highNode c j)=
      if c=b then P.coeff j.val else 0) ∧
    (∀ l i,lowValue (V.mulVec rhs) l (z l i)=
      z l i*rhs (lowNode l i)-beta b l i*P.eval (z l i)):= by
  classical
  let v:= V.mulVec rhs
  have hs:(chart x z beta).mulVec v=rhs:= by
    change (chart x z beta).mulVec (V.mulVec rhs)=rhs
    rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hV,Matrix.one_mulVec]
  have heval (w:ℂ) :
      (∑ j:Fin 5,w^j.val*P.coeff j.val)=P.eval w:= by
    simpa only [mul_comm] using eval_fin_le 5 P (by omega) w
  have hvalues (c:B) (i:Fin 5) :
      highValue v c (x c i)=if c=b then P.eval (x c i) else 0:= by
    apply mul_left_cancel₀ (inv_ne_zero (hx0 c i))
    rw [← high_action]
    exact (congrFun hs (highNode c i)).trans (hR c i)
  have hh (c:B) (j:Fin 5):v (highNode c j)=
      if c=b then P.coeff j.val else 0:= by
    let u:Fin 5→ℂ:= fun j => if c=b then P.coeff j.val else 0
    have H:(fun j:Fin 5 => v (highNode c j)-u j)=0:= by
      apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (hx c)
      intro i
      simp only [mul_sub,Finset.sum_sub_distrib,sub_eq_zero]
      change highValue v c (x c i)=∑ j:Fin 5,(x c i)^j.val*u j
      rw [hvalues]
      by_cases hc:c=b
      · simp only [u,if_pos hc,heval]
      · simp [u,hc]
    exact sub_eq_zero.mp (congrFun H j)
  have hv (c:B) (w:ℂ) :
      highValue v c w=if c=b then P.eval w else 0:= by
    unfold highValue
    simp only [hh]
    by_cases hc:c=b
    · simp only [if_pos hc,heval]
    · simp [hc]
  refine ⟨hh,?_⟩
  intro l i
  have H:= congrFun hs (lowNode l i)
  rw [low_action] at H
  simp_rw [hv] at H
  have hsum:(∑ c:B,beta c l i*(if c=b then P.eval (z l i) else 0))=
      beta b l i*P.eval (z l i):= by
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hne
      simp [hne]
    · simp
  rw [hsum] at H
  have H':beta b l i*P.eval (z l i)+lowValue v l (z l i)=
      z l i*rhs (lowNode l i):= by
    calc
      _ = z l i*((z l i)⁻¹*
          (beta b l i*P.eval (z l i)+lowValue v l (z l i))):= by
        rw [← mul_assoc,mul_inv_cancel₀ (hz0 l i),one_mul]
      _ = _:= by rw [H]
  change lowValue v l (z l i)=_
  calc
    _ = (beta b l i*P.eval (z l i)+lowValue v l (z l i))-
          beta b l i*P.eval (z l i):= by ring
    _ = _:= by rw [H']
theorem inverse_pole_high_final
    (x:B→Fin 5→ℂ) (z:L→Fin 2→ℂ)
    (beta:B→L→Fin 2→ℂ) (V:Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV:V*chart x z beta=1)
    (hx:∀ b,Function.Injective (x b)) (hx0:∀ b i,x b i ≠ 0)
    (hz0:∀ l i,z l i ≠ 0) (lam:ℂ)
    (hxl:∀ b i,x b i ≠ lam) (c b:B) :
    let f:= Lagrange.nodal Finset.univ (x b)
    (V.mulVec (fun n => (nodes x z n-lam)⁻¹*
      chart x z beta n (highNode b 1))) (highNode c 4) =
      if c=b then -(lam/f.eval lam) else 0:= by
  classical
  dsimp only
  let P:= poleInterpolant (x b) lam
  let rhs:Nodes B L→ℂ:= fun n => (nodes x z n-lam)⁻¹*
    chart x z beta n (highNode b 1)
  have hR (k:B) (i:Fin 5):rhs (highNode k i)=
      (x k i)⁻¹*(if k=b then P.eval (x k i) else 0):= by
    by_cases hk:k=b
    · subst k
      rw [if_pos rfl,pole_at_node (x b) (hx b) lam i]
      change (x b i-lam)⁻¹*((if b=b then (1:ℂ) else 0)*(x b i)⁻¹*(x b i)^1)=
        (x b i)⁻¹*(x b i/(x b i-lam))
      simp only [ite_true,pow_one,one_mul,div_eq_mul_inv]
      ring
    · rw [if_neg hk,mul_zero]
      change (x k i-lam)⁻¹*
        ((if b=k then (1:ℂ) else 0)*(x k i)⁻¹*(x k i)^1)=0
      simp [Ne.symm hk]
  obtain ⟨hH,_⟩:= inverse_coordinates x z beta V hV hx hx0 hz0 b P
    (pole_degree (x b) (hx b) lam) rhs hR
  change (V.mulVec rhs) (highNode c 4)=_
  rw [hH c 4]
  exact congrArg (fun a:ℂ => if c=b then a else 0)
    (pole_top_five (x b) (hx b) lam (hxl b))
section JointNormalized
variable {S T:B→Type}
  [∀ b,Fintype (S b)] [∀ b,Fintype (T b)]
end JointNormalized
omit [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L] in
theorem high_final_ne_col (b:B) (i:Input (lengths (B:=B) (L:=L))) :
    highNode b 4 ≠ colIndex lengths 1 i:= by
  intro he
  rcases i with ⟨g,i⟩
  rcases g with c|l
  · have hi:i.val < 1:= i.isLt
    have hn:4=3*i.val+1 :=
      congrArg (fun q:Nodes B L => q.2.val) he
    omega
  · exact Fin.elim0 (show Fin 0 from i)
end Chart
section FixedRepairOpen
variable [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
abbrev Params (B L:Type):= Nodes B L × (B ⊕ L)
def lowRow (l:L):(Output (lengths (B:=B) (L:=L))):= ⟨.inr l,⟨0,by change 0<1; decide⟩⟩
noncomputable def selectorPoly:Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) (MvPolynomial (Params B L) ℂ) :=
  fun o n => if rowIndex lengths 1 o=n then 1 else 0
noncomputable def insertLow:Matrix (Output (lengths (B:=B) (L:=L))) L (MvPolynomial (Params B L) ℂ) :=
  fun o l => if o=lowRow (B:=B) l then 1 else 0
noncomputable def highTerminal:Matrix B (Nodes B L) (MvPolynomial (Params B L) ℂ) :=
  fun b n => if n=highNode b 4 then 1 else 0
noncomputable def evalPoly (x:(Nodes B L)→ℂ):Matrix (Nodes B L) (Nodes B L) (MvPolynomial (Params B L) ℂ) :=
  fun i j => MvPolynomial.X (i,j.1) *
    MvPolynomial.C ((x i)⁻¹*(x i)^j.2.val)
omit [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L] in
theorem eval_evalPoly (x:(Nodes B L)→ℂ) (a:Params B L→ℂ) :
    (evalPoly x).map (MvPolynomial.eval a)=
      evaluation lengths 1 x (fun i g => a (i,g)):= by
  ext i j
  simp only [Matrix.map_apply,evalPoly,map_mul,MvPolynomial.eval_X,
    MvPolynomial.eval_C,evaluation]
  ring
theorem low_insert_inverse :
    (insertLow (B:=B) (L:=L)).transpose*insertLow (B:=B) (L:=L)=1:= by
  classical
  ext l k:1
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ o:(Output (lengths (B:=B) (L:=L))),(if o=lowRow (B:=B) l then (1:(MvPolynomial (Params B L) ℂ)) else 0)*
      (if o=lowRow (B:=B) k then 1 else 0))=_
  rw [Finset.sum_eq_single (lowRow (B:=B) l)]
  · have h:lowRow (B:=B) l=lowRow (B:=B) k ↔ l=k:= by
      constructor
      · intro he
        exact Sum.inr.inj (congrArg (fun q:(Output (lengths (B:=B) (L:=L))) => q.1) he)
      · rintro rfl
        rfl
    simp [h]
  · intro o _ ho
    simp [ho]
  · simp
theorem support_pole_block
    (x:(Nodes B L)→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (lam:ℂ) (hlam:lam≠0) (hl:∀ n,x n≠lam)
    (V:Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV:V*evaluation lengths 1 x
      (EvaluationChart.supportWeights lengths 1 (Equiv.refl (Nodes B L)))=1) :
    ∃ a:B→ℂ, (∀ b,a b≠0) ∧
      ∀ c b, (V*diagonal (fun n => (x n-lam)⁻¹)*
        (evaluation lengths 1 x
          (EvaluationChart.supportWeights lengths 1 (Equiv.refl (Nodes B L)))).submatrix
          id (fun b:B => highNode b 1)) (highNode c 4) b=
        if c=b then a b else 0:= by
  classical
  let X (b:B) (i:Fin 5):= x (highNode b i)
  let Z (l:L) (i:Fin 2):= x (lowNode l i)
  let beta:B→L→Fin 2→ℂ:= fun _ _ _ => 0
  have hnodes:nodes X Z=x:= by
    funext n
    rcases n with ⟨g,i⟩
    rcases g with g|g <;> rfl
  have hweights:weights beta=
      EvaluationChart.supportWeights lengths 1 (Equiv.refl (Nodes B L)):= by
    funext n g
    rcases n with ⟨h,i⟩
    rcases h with h|h <;> rcases g with g|g <;>
      simp [weights,beta,EvaluationChart.supportWeights,eq_comm]
  have hV':V*chart X Z beta=1:= by
    rw [chart,hnodes,hweights]
    exact hV
  have hX (b:B):Function.Injective (X b):= by
    intro i j he
    exact Fin.ext (congrArg (fun q:(Nodes B L) => q.2.val) (hx he))
  let a (b:B):= -(lam/(Lagrange.nodal Finset.univ (X b)).eval lam)
  have ha (b:B):a b≠0:= by
    apply neg_ne_zero.mpr
    apply div_ne_zero hlam
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact Ne.symm (hl (highNode b i))
  refine ⟨a,ha,?_⟩
  intro c b
  have h:= inverse_pole_high_final X Z beta V hV' hX
    (fun b i => hn (highNode b i)) (fun l i => hn (lowNode l i))
    lam (fun b i => hl (highNode b i)) c b
  change (V.mulVec (fun n => (nodes X Z n-lam)⁻¹*
    chart X Z beta n (highNode b 1))) (highNode c 4)=_ at h
  rw [hnodes,chart,hnodes,hweights] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.submatrix_apply,id_eq]
  simp_rw [mul_assoc]
  exact h
theorem exists_fixed_single_pole_open
    (x:(Nodes B L)→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (lam:ℂ) (hlam:lam≠0) (hl:∀ n,x n≠lam)
    (M:Matrix L B ℂ) :
    ∃ Q:(MvPolynomial (Params B L) ℂ),Q≠0 ∧ ∀ a:Params B L→ℂ,MvPolynomial.eval a Q≠0 →
      ∃ V:Matrix (Nodes B L) (Nodes B L) ℂ, ∃ F:Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ,
        V*evaluation lengths 1 x (fun i g => a (i,g))=1 ∧
        (∀ o n, (∀ l,o≠lowRow (B:=B) l) ∨
          (∀ b,n≠highNode b 4) →
          F o n=if rowIndex lengths 1 o=n then 1 else 0) ∧
        (FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
          2*Fintype.card (Output (lengths (B:=B) (L:=L))) ∧
        ∀ l b, (F*V*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b:B => highNode b 1)) (lowRow (B:=B) l) b=M l b:= by
  classical
  let E:= evalPoly x
  let S:Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) (MvPolynomial (Params B L) ℂ):= selectorPoly
  let J:Matrix (Output (lengths (B:=B) (L:=L))) L (MvPolynomial (Params B L) ℂ):= insertLow
  let T:= J.transpose
  let H:Matrix B (Nodes B L) (MvPolynomial (Params B L) ℂ):= highTerminal
  let D:Matrix (Nodes B L) (Nodes B L) (MvPolynomial (Params B L) ℂ) :=
    diagonal (fun n => MvPolynomial.C ((x n-lam)⁻¹))
  let C:= E.submatrix id (fun b:B => highNode b 1)
  let W:= E.adjugate*D*C
  let Mp:Matrix L B (MvPolynomial (Params B L) ℂ):= M.map MvPolynomial.C
  let K:= H*W
  let Fnum:= LeftRankOpen.repairNumerator S J T H W Mp E.det
  let a₀:Params B L→ℂ:= fun q =>
    EvaluationChart.supportWeights lengths 1 (Equiv.refl (Nodes B L)) q.1 q.2
  obtain ⟨V₀,hV₀⟩:= EvaluationChart.support_left_inverse lengths 1
    (Equiv.refl (Nodes B L)) x hx hn
  have hE₀:V₀*E.map (MvPolynomial.eval a₀)=1:= by
    rw [show E=evalPoly x from rfl,eval_evalPoly]
    exact hV₀
  have hd₀:MvPolynomial.eval a₀ E.det≠0:= by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact Matrix.det_ne_zero_of_left_inverse hE₀
  have hW (a:Params B L→ℂ) (V:Matrix (Nodes B L) (Nodes B L) ℂ)
      (hV:V*E.map (MvPolynomial.eval a)=1) :
      W.map (MvPolynomial.eval a)=MvPolynomial.eval a E.det •
        (V*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b:B => highNode b 1)):= by
    have hadj:E.adjugate.map (MvPolynomial.eval a)=
        MvPolynomial.eval a E.det • V:= by
      have hEV:E.map (MvPolynomial.eval a)*V=1:= mul_eq_one_comm.mp hV
      have hm:= (MvPolynomial.eval a).map_adjugate E
      simp only [RingHom.mapMatrix_apply] at hm
      rw [hm]
      have hd:MvPolynomial.eval a E.det=(E.map (MvPolynomial.eval a)).det:= by
        rw [RingHom.map_det,RingHom.mapMatrix_apply]
      rw [hd]
      calc
        _ = (E.map (MvPolynomial.eval a)).adjugate*
            (E.map (MvPolynomial.eval a)*V):= by rw [hEV,Matrix.mul_one]
        _ = _:= by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,
            Matrix.smul_mul,Matrix.one_mul]
    have hD:D.map (MvPolynomial.eval a)=diagonal (fun n => (x n-lam)⁻¹):= by
      ext i j
      by_cases he:i=j <;> simp [D,he]
    have hC:C.map (MvPolynomial.eval a)=
        (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b:B => highNode b 1):= by
      ext i b
      exact congrArg (fun A:Matrix (Nodes B L) (Nodes B L) ℂ => A i (highNode b 1)) (eval_evalPoly x a)
    rw [show W=E.adjugate*D*C from rfl,Matrix.map_mul,Matrix.map_mul,
      hadj,hD,hC,Matrix.smul_mul,Matrix.smul_mul]
  obtain ⟨v,hv,hblock⟩:= support_pole_block x hx hn lam hlam hl V₀ hV₀
  have hkmap:K.map (MvPolynomial.eval a₀)=
      diagonal (fun b => MvPolynomial.eval a₀ E.det*v b):= by
    rw [show K=H*W from rfl,Matrix.map_mul,hW a₀ V₀ hE₀,Matrix.mul_smul]
    ext c b
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    simp only [Matrix.map_apply]
    have hsel:(∑ n:(Nodes B L), MvPolynomial.eval a₀ (H c n)*
        (V₀*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a₀ (i,g))).submatrix
          id (fun b:B => highNode b 1)) n b)=
        (V₀*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a₀ (i,g))).submatrix
          id (fun b:B => highNode b 1)) (highNode c 4) b:= by
      rw [Finset.sum_eq_single (highNode c 4)]
      · simp [H,highTerminal]
      · intro n _ hne
        simp [H,highTerminal,hne]
      · simp
    rw [hsel,hblock]
    by_cases h:c=b <;> simp [h]
  have hk₀:MvPolynomial.eval a₀ K.det≠0:= by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hkmap,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun b _ => mul_ne_zero hd₀ (hv b))
  have hTJ:T*J=1:= low_insert_inverse
  let F₀:Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ:= (MvPolynomial.eval a₀ K.det)⁻¹ •
    Fnum.map (MvPolynomial.eval a₀)
  have hFnum:Fnum.map (MvPolynomial.eval a₀)=MvPolynomial.eval a₀ K.det • F₀:= by
    unfold F₀
    rw [smul_smul,mul_inv_cancel₀ hk₀,one_smul]
  have hfixed (o:(Output (lengths (B:=B) (L:=L)))) (n:(Nodes B L)) (h:(∀ l,o≠lowRow (B:=B) l) ∨
      (∀ b,n≠highNode b 4)) :
      F₀ o n=if rowIndex lengths 1 o=n then 1 else 0:= by
    have hz:(∀ l,J o l=0) ∨ (∀ b,H b n=0):= by
      rcases h with h|h
      · exact Or.inl (fun l => if_neg (h l))
      · exact Or.inr (fun b => if_neg (h b))
    have he:= congrArg (MvPolynomial.eval a₀)
      (LeftRankOpen.repairNumerator_entry S J T H W Mp E.det o n hz)
    change MvPolynomial.eval a₀ (Fnum o n)=_ at he
    rw [map_mul] at he
    have hnum:= congrArg (fun A:Matrix (Output (lengths (B:=B) (L:=L))) (Nodes B L) ℂ => A o n) hFnum
    change MvPolynomial.eval a₀ (Fnum o n)=
      MvPolynomial.eval a₀ K.det*F₀ o n at hnum
    rw [hnum] at he
    have h':= mul_left_cancel₀ hk₀ he
    by_cases hrow:rowIndex lengths 1 o=n <;> simpa [S,selectorPoly,hrow] using h'
  let color:B ⊕ L→Bool:= Sum.elim (fun _ => false) (fun _ => true)
  have htri (o:(Output (lengths (B:=B) (L:=L)))) (n:(Nodes B L)) (h:color o.1=false ∨ color n.1=true) :
      F₀ o n=if rowIndex lengths 1 o=n then 1 else 0:= by
    apply hfixed
    rcases h with h|h
    · left
      intro l he
      rw [he] at h
      exact Bool.noConfusion h
    · right
      intro b he
      rw [he] at h
      exact Bool.noConfusion h
  have hr:= LeftStackedRank.free_left_stack_full_rank lengths x hn V₀ hV₀ color F₀ htri
  have hstack:((LeftRankOpen.prescribedStackPoly E Fnum x).map
      (MvPolynomial.eval a₀))=
      (MvPolynomial.eval a₀ E.det*MvPolynomial.eval a₀ K.det) •
        FiniteDeformation.stack (F₀*V₀) (F₀*V₀*diagonal x):= by
    rw [LeftRankOpen.eval_prescribedStackPoly E Fnum x a₀ V₀ hE₀,
      hFnum]
    have hmul (A B:Matrix (Nodes B L) (Nodes B L) ℂ) :
        ((MvPolynomial.eval a₀ K.det • F₀)*A)*B =
          MvPolynomial.eval a₀ K.det • (F₀*A*B):= by
      rw [Matrix.smul_mul, Matrix.smul_mul]
    rw [hmul V₀ (diagonal x), Matrix.smul_mul]
    have hS:FiniteDeformation.stack
        (MvPolynomial.eval a₀ K.det • (F₀*V₀))
        (MvPolynomial.eval a₀ K.det • (F₀*V₀*diagonal x))=
        MvPolynomial.eval a₀ K.det •
          FiniteDeformation.stack (F₀*V₀) (F₀*V₀*diagonal x):= by
      ext i n
      cases i <;> rfl
    rw [hS,smul_smul]
  have hr₀:((LeftRankOpen.prescribedStackPoly E Fnum x).map
      (MvPolynomial.eval a₀)).rank=2*Fintype.card (Output (lengths (B:=B) (L:=L))):= by
    rw [hstack,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hd₀ hk₀)),hr]
  obtain ⟨Q,hQ,hopen⟩:= LeftRankOpen.exists_prescribed_rank_open
    E S J T H W Mp hTJ x a₀ hd₀ hk₀ hr₀
  refine ⟨Q,hQ,?_⟩
  intro a ha
  obtain ⟨V,F,hV,hm,hfix,hrank⟩:= hopen a ha
  have hvactual:V*evaluation lengths 1 x (fun i g => a (i,g))=1:= by
    rw [← eval_evalPoly x a]
    exact hV
  refine ⟨V,F,hvactual,?_,hrank,?_⟩
  · intro o n h
    have hz:(∀ l,J o l=0) ∨ (∀ b,H b n=0):= by
      rcases h with h|h
      · exact Or.inl (fun l => if_neg (h l))
      · exact Or.inr (fun b => if_neg (h b))
    have h':= hfix o n hz
    by_cases hrow:rowIndex lengths 1 o=n <;> simpa [S,selectorPoly,hrow] using h'
  · have hd:MvPolynomial.eval a E.det≠0:= by
      rw [RingHom.map_det,RingHom.mapMatrix_apply]
      exact Matrix.det_ne_zero_of_left_inverse hV
    rw [hW a V hV,Matrix.mul_smul] at hm
    have hMp:Mp.map (MvPolynomial.eval a)=M:= by
      ext l b
      simp [Mp,Matrix.map_apply]
    rw [hMp] at hm
    intro l b
    have he:= congrArg (fun A:Matrix L B ℂ => A l b) hm
    simp only [Matrix.smul_apply,smul_eq_mul] at he
    have he':= mul_left_cancel₀ hd he
    rw [Matrix.mul_assoc,Matrix.mul_apply] at he'
    have hselect:(∑ o:(Output (lengths (B:=B) (L:=L))),MvPolynomial.eval a (T l o)*
        (F*(V*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b:B => highNode b 1))) o b)=
        (F*(V*diagonal (fun n => (x n-lam)⁻¹)*
          (evaluation lengths 1 x (fun i g => a (i,g))).submatrix
          id (fun b:B => highNode b 1))) (lowRow (B:=B) l) b:= by
      rw [Finset.sum_eq_single (lowRow (B:=B) l)]
      · simp [T,J,insertLow]
      · intro o _ hne
        simp [T,J,insertLow,hne]
      · simp
    change _=M l b at he'
    simp only [Matrix.map_apply] at he'
    rw [hselect] at he'
    simpa only [Matrix.mul_assoc] using he'
end FixedRepairOpen
end ResearchVerification.Friedland.RectH2.TriangularLeftChart
end
section
namespace ResearchVerification.Friedland.RectH2.MatrixPencilLift
open Matrix
def flatten (I J:Type):Matrix I J ℂ ≃ₗ[ℂ] (I × J→ℂ) where
  toFun M ij:= M ij.1 ij.2
  invFun f i j:= f (i,j)
  left_inv M:= rfl
  right_inv f:= by
    funext ij
    rcases ij with ⟨i,j⟩
    rfl
  map_add' M N:= rfl
  map_smul' c M:= rfl
section Functions
variable {I J K L:Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]
theorem projected_linear_pencil
    (A B:(J→ℂ) →ₗ[ℂ] (I→ℂ))
    (C₀:(I→ℂ) →ₗ[ℂ] (K→ℂ))
    (D:(J→ℂ) →ₗ[ℂ] (L→ℂ))
    (hCA:C₀.comp A=0)
    (hbase:∀ v:J→ℂ, A v=0→C₀ (B v)=0→D v=0→v=0) :
    ∃ t:ℂ,t≠0 ∧
      ∀ v:J→ℂ,A v+t • B v=0→D v=0→v=0:= by
  classical
  let Am:= LinearMap.toMatrix' A
  let Bm:= LinearMap.toMatrix' B
  let Cm:= LinearMap.toMatrix' C₀
  let Dm:= LinearMap.toMatrix' D
  have hprod:Cm*Am=0:= by
    change LinearMap.toMatrix' C₀*LinearMap.toMatrix' A=0
    rw [← LinearMap.toMatrix'_comp,hCA,map_zero]
  have hbase':∀ v:J→ℂ,Am.mulVec v=0 →
      (Cm*Bm).mulVec v=0→Dm.mulVec v=0→v=0:= by
    intro v ha hc hd
    apply hbase v
    · simpa only [Am,LinearMap.toMatrix'_mulVec] using ha
    · change (LinearMap.toMatrix' C₀*LinearMap.toMatrix' B).mulVec v=0 at hc
      rw [← LinearMap.toMatrix'_comp,LinearMap.toMatrix'_mulVec,
        LinearMap.comp_apply] at hc
      exact hc
    · simpa only [Dm,LinearMap.toMatrix'_mulVec] using hd
  obtain ⟨t,ht,hi⟩:= FiniteDeformation.projected_pencil_lift
    Am Bm Cm Dm hprod hbase'
  refine ⟨t,ht,?_⟩
  intro v hv hd
  have ha:(Am+t • Bm).mulVec v=0:= by
    rw [Matrix.add_mulVec,Matrix.smul_mulVec]
    simpa only [Am,Bm,LinearMap.toMatrix'_mulVec] using hv
  have hd':Dm.mulVec v=0:= by
    simpa only [Dm,LinearMap.toMatrix'_mulVec] using hd
  have hz:(FiniteDeformation.stack (Am+t • Bm) Dm).mulVec v=0 :=
    (FiniteDeformation.stack_zero _ _ v).mpr ⟨ha,hd'⟩
  exact hi (hz.trans (Matrix.mulVec_zero _).symm)
end Functions
section Matrices
variable {I J U V K L:Type}
  [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype K] [Fintype L]
theorem projected_matrix_pencil
    (T₀ T₁:Matrix U V ℂ →ₗ[ℂ] Matrix I J ℂ)
    (C₀:Matrix I J ℂ →ₗ[ℂ] (K→ℂ))
    (D:Matrix U V ℂ →ₗ[ℂ] (L→ℂ))
    (hCA:∀ X:Matrix U V ℂ,C₀ (T₀ X)=0)
    (hbase:∀ X:Matrix U V ℂ,T₀ X=0 →
      C₀ (T₁ X)=0→D X=0→X=0) :
    ∃ t:ℂ,t≠0 ∧
      ∀ X:Matrix U V ℂ,T₀ X+t • T₁ X=0→D X=0→X=0:= by
  let e:= flatten U V
  let f:= flatten I J
  let A:= f.toLinearMap.comp (T₀.comp e.symm.toLinearMap)
  let B:= f.toLinearMap.comp (T₁.comp e.symm.toLinearMap)
  let C:= C₀.comp f.symm.toLinearMap
  let D':= D.comp e.symm.toLinearMap
  have hcomp:C.comp A=0:= by
    apply LinearMap.ext
    intro v
    change C₀ (f.symm (f (T₀ (e.symm v))))=0
    rw [f.symm_apply_apply]
    exact hCA _
  have hbase' (v:U × V→ℂ) (ha:A v=0)
      (hc:C (B v)=0) (hd:D' v=0):v=0:= by
    change f (T₀ (e.symm v))=0 at ha
    have ha':T₀ (e.symm v)=0:= by
      apply f.injective
      simpa only [map_zero] using ha
    change C₀ (f.symm (f (T₁ (e.symm v))))=0 at hc
    rw [f.symm_apply_apply] at hc
    change D (e.symm v)=0 at hd
    have hz:= hbase (e.symm v) ha' hc hd
    apply e.symm.injective
    simpa only [map_zero] using hz
  obtain ⟨t,ht,hs⟩:= projected_linear_pencil A B C D' hcomp hbase'
  refine ⟨t,ht,?_⟩
  intro X hX hD
  have ha:A (e X)+t • B (e X)=0:= by
    change f (T₀ (e.symm (e X)))+t • f (T₁ (e.symm (e X)))=0
    rw [e.symm_apply_apply,← map_smul,← map_add,hX,map_zero]
  have hd:D' (e X)=0:= by
    change D (e.symm (e X))=0
    rw [e.symm_apply_apply]
    exact hD
  have hz:= hs (e X) ha hd
  apply e.injective
  simpa only [map_zero] using hz
end Matrices
end ResearchVerification.Friedland.RectH2.MatrixPencilLift
end
section
namespace ResearchVerification.Friedland.RectH2.ChartFactorBases
open Matrix WeightedMoments
section Selection
variable {I N A B:Type} [Fintype N] [DecidableEq I]
theorem select_product (E:Matrix N I ℂ) (W:Matrix I N ℂ)
    (h:W*E=1) (f:A→I) (g:B→I) (a:A) (b:B) :
    (W.submatrix f id * E.submatrix id g) a b =
      (if f a=g b then 1 else 0):= by
  change (W*E) (f a) (g b)=_
  rw [h,Matrix.one_apply]
theorem select_same [DecidableEq A] (E:Matrix N I ℂ) (W:Matrix I N ℂ)
    (h:W*E=1) (f:A→I) (hf:Function.Injective f) :
    W.submatrix f id * E.submatrix id f=1:= by
  ext a b
  rw [select_product E W h,Matrix.one_apply]
  by_cases hab:a=b
  · subst b
    simp
  · rw [if_neg (fun he => hab (hf he)),if_neg hab]
theorem select_disjoint (E:Matrix N I ℂ) (W:Matrix I N ℂ)
    (h:W*E=1) (f:A→I) (g:B→I)
    (hd:∀ a b,f a≠g b) :
    W.submatrix f id * E.submatrix id g=0:= by
  ext a b
  rw [select_product E W h,if_neg (hd a b),Matrix.zero_apply]
end Selection
section Index
variable {G:Type}
def leftFree (s:G→ℕ):Output s ⊕ Input s→Index s 1
  | .inl ⟨g,j⟩ => ⟨g,⟨3*j.val+1,by have h:= j.isLt; omega⟩⟩
  | .inr j => oneIndex s 1 j
def rightFree (s:G→ℕ):Output s ⊕ Input s→Index s 0 :=
  Sum.elim (rowIndex s 0) (oneIndex s 0)
theorem leftFree_injective (s:G→ℕ):Function.Injective (leftFree s):= by
  rintro (⟨g,a⟩|⟨g,a⟩) (⟨h,b⟩|⟨h,b⟩) he
  · have hg:g=h:= congrArg Sigma.fst he
    subst h
    have hv:3*a.val+1=3*b.val+1 :=
      congrArg (fun i:Index s 1 => i.2.val) he
    have hab:a=b:= Fin.ext (by omega)
    subst b
    rfl
  · have hv:3*a.val+1=3*b.val+2 :=
      congrArg (fun i:Index s 1 => i.2.val) he
    omega
  · have hv:3*a.val+2=3*b.val+1 :=
      congrArg (fun i:Index s 1 => i.2.val) he
    omega
  · have hg:g=h:= congrArg Sigma.fst he
    subst h
    have hv:3*a.val+2=3*b.val+2 :=
      congrArg (fun i:Index s 1 => i.2.val) he
    have hab:a=b:= Fin.ext (by omega)
    subst b
    rfl
theorem rightFree_injective (s:G→ℕ):Function.Injective (rightFree s):= by
  rintro (⟨g,a⟩|⟨g,a⟩) (⟨h,b⟩|⟨h,b⟩) he
  · have hg:g=h:= congrArg Sigma.fst he
    subst h
    have hv:3*a.val=3*b.val :=
      congrArg (fun i:Index s 0 => i.2.val) he
    have hab:a=b:= Fin.ext (by omega)
    subst b
    rfl
  · have hv:3*a.val=3*b.val+2 :=
      congrArg (fun i:Index s 0 => i.2.val) he
    omega
  · have hv:3*a.val+2=3*b.val :=
      congrArg (fun i:Index s 0 => i.2.val) he
    omega
  · have hg:g=h:= congrArg Sigma.fst he
    subst h
    have hv:3*a.val+2=3*b.val+2 :=
      congrArg (fun i:Index s 0 => i.2.val) he
    have hab:a=b:= Fin.ext (by omega)
    subst b
    rfl
theorem leftFree_disjoint (s:G→ℕ) (a:Output s)
    (b:Output s ⊕ Input s):rowIndex s 1 a≠leftFree s b:= by
  intro he
  rcases b with ⟨g,j⟩|⟨g,j⟩
  · have hv:3*a.2.val=3*j.val+1 :=
      congrArg (fun i:Index s 1 => i.2.val) he
    omega
  · have hv:3*a.2.val=3*j.val+2 :=
      congrArg (fun i:Index s 1 => i.2.val) he
    omega
theorem rightFree_disjoint (s:G→ℕ) (a:Output s ⊕ Input s)
    (b:Input s):rightFree s a≠colIndex s 0 b:= by
  intro he
  rcases a with ⟨g,j⟩|⟨g,j⟩
  · have hv:3*j.val=3*b.2.val+1 :=
      congrArg (fun i:Index s 0 => i.2.val) he
    omega
  · have hv:3*j.val+2=3*b.2.val+1 :=
      congrArg (fun i:Index s 0 => i.2.val) he
    omega
end Index
section Factors
variable {G N:Type} [Fintype N] [DecidableEq G]
theorem left_factors (s:G→ℕ)
    (x:N→ℂ) (a:N→G→ℂ)
    (W:Matrix (Index s 1) N ℂ)
    (hW:W*evaluation s 1 x a=1) :
    ∃ Y:Matrix N (Output s ⊕ Input s) ℂ,
      ∃ L:Matrix (Output s ⊕ Input s) N ℂ,
        projection s 1 W*Y=0 ∧ L*Y=1:= by
  refine ⟨(evaluation s 1 x a).submatrix id (leftFree s),
    W.submatrix (leftFree s) id,?_,?_⟩
  · exact select_disjoint _ _ hW _ _ (leftFree_disjoint s)
  · exact select_same _ _ hW _ (leftFree_injective s)
theorem right_factors (s:G→ℕ)
    (x:N→ℂ) (a:N→G→ℂ)
    (W:Matrix (Index s 0) N ℂ)
    (hW:W*evaluation s 0 x a=1) :
    ∃ Z:Matrix (Output s ⊕ Input s) N ℂ,
      ∃ R:Matrix N (Output s ⊕ Input s) ℂ,
        Z*columns s 0 x a=0 ∧ Z*R=1:= by
  refine ⟨W.submatrix (rightFree s) id,
    (evaluation s 0 x a).submatrix id (rightFree s),?_,?_⟩
  · exact select_disjoint _ _ hW _ _ (rightFree_disjoint s)
  · exact select_same _ _ hW _ (rightFree_injective s)
end Factors
section FreeFactors
variable {G N:Type} [Fintype G] [Fintype N] [DecidableEq G]
theorem free_select_columns {K:Type} (s:G→ℕ)
    (x:N→ℂ) (alpha:N→G→ℂ)
    (V:Matrix (Index s 1) N ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (F:Matrix (Output s) (Index s 1) ℂ) (f:K→Index s 1) :
    (F*V)*(evaluation s 1 x alpha).submatrix id f=F.submatrix id f:= by
  classical
  have h:V*(evaluation s 1 x alpha).submatrix id f=
      ActualPathBlocks.selector f:= by
    ext i j
    change (V*evaluation s 1 x alpha) i (f j)=
      if i=f j then 1 else 0
    rw [hV,Matrix.one_apply]
  rw [Matrix.mul_assoc,h]
  ext i j
  exact ActualPathBlocks.right_select F f i j
end FreeFactors
section Moments
variable {N O U V:Type} [Fintype N] [Fintype O]
  [DecidableEq N] [DecidableEq O]
omit [Fintype O] [DecidableEq N] [DecidableEq O] in
theorem stack_mul_zero (A:Matrix U N ℂ) (B:Matrix V N ℂ)
    (M:Matrix N O ℂ) (ha:A*M=0) (hb:B*M=0) :
    FiniteDeformation.stack A B*M=0:= by
  ext i j
  cases i with
  | inl u =>
    change (A*M) u j=0
    rw [ha,Matrix.zero_apply]
  | inr v =>
    change (B*M) v j=0
    rw [hb,Matrix.zero_apply]
variable {G H:Type} [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]
omit [Fintype H] [DecidableEq H] in
theorem right_stack_eq (t:H→ℕ) (y:O→ℂ) (beta:O→H→ℂ) :
    RightStackedRank.rightStack t y beta =
      FiniteDeformation.stack (columns t 0 y beta).transpose
        ((columns t 0 y beta).transpose*diagonal y):= by
  ext i j
  cases i with
  | inl a => exact RightStackedRank.stack_first t y beta a j
  | inr a =>
    rw [RightStackedRank.stack_second]
    change columns t 0 y beta j a*y j =
      ((columns t 0 y beta).transpose*diagonal y) a j
    rw [Matrix.mul_diagonal]
    rfl
omit [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] in
theorem moment_to_stacks (s:G→ℕ) (t:H→ℕ)
    (x:N→ℂ) (y:O→ℂ) (beta:O→H→ℂ)
    (W:Matrix (Index s 1) N ℂ) (M:Matrix N O ℂ)
    (hL0:projection s 1 W*M=0)
    (hL1:projection s 1 W*diagonal x*M=0)
    (hR0:M*columns t 0 y beta=0)
    (hR1:M*diagonal y*columns t 0 y beta=0) :
    LeftStackedRank.leftStack s x W*M=0 ∧
      RightStackedRank.rightStack t y beta*M.transpose=0:= by
  constructor
  · exact stack_mul_zero _ _ _ hL0 hL1
  · rw [right_stack_eq]
    apply stack_mul_zero
    · simpa only [Matrix.transpose_mul,Matrix.transpose_zero] using
        congrArg (fun A:Matrix N (Input t) ℂ => A.transpose) hR0
    · simpa only [Matrix.transpose_mul,Matrix.diagonal_transpose,
        Matrix.transpose_zero,← Matrix.mul_assoc] using
        congrArg (fun A:Matrix N (Input t) ℂ => A.transpose) hR1
end Moments
section FullStackFactors
open Module
variable {G:Type} [Fintype G] [DecidableEq G]
theorem full_stack_left_factors (s:G→ℕ)
    (x:Index s 1→ℂ)
    (P:Matrix (Output s) (Index s 1) ℂ)
    (hr:(FiniteDeformation.stack P (P*diagonal x)).rank=
      2*Fintype.card (Output s)) :
    ∃ Y:Matrix (Index s 1) (Output s ⊕ Input s) ℂ,
      ∃ L:Matrix (Output s ⊕ Input s) (Index s 1) ℂ,
        P*Y=0 ∧ L*Y=1:= by
  classical
  let S:= FiniteDeformation.stack P (P*diagonal x)
  have hS:Function.Surjective S.mulVec:= by
    change Function.Surjective S.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change S.rank=finrank ℂ (Output s ⊕ Output s→ℂ)
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
    exact hr.trans (two_mul _)
  have hP:Function.Surjective P.mulVec:= by
    intro v
    obtain ⟨w,hw⟩:= hS (Sum.elim v (fun _:Output s => 0))
    refine ⟨w,?_⟩
    funext i
    exact congrFun hw (.inl i)
  let K:= LinearMap.ker P.mulVecLin
  have hdim:= P.mulVecLin.finrank_range_add_finrank_ker
  have htop:LinearMap.range P.mulVecLin=⊤:= LinearMap.range_eq_top.mpr hP
  rw [htop,finrank_top,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,LeftKernel.left_cardinality] at hdim
  have hk:finrank ℂ K=Fintype.card (Output s ⊕ Input s):= by
    change finrank ℂ (LinearMap.ker P.mulVecLin)=_
    rw [Fintype.card_sum]
    omega
  let e:Fin (finrank ℂ K) ≃ (Output s ⊕ Input s) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hk])
  let b:Basis (Output s ⊕ Input s) ℂ K:= (Module.finBasis ℂ K).reindex e
  let f:(Output s ⊕ Input s→ℂ) →ₗ[ℂ] (Index s 1→ℂ) :=
    K.subtype.comp b.equivFun.symm.toLinearMap
  let Y:= LinearMap.toMatrix' f
  have hY:Function.Injective Y.mulVec:= by
    intro v w hw
    rw [show Y=LinearMap.toMatrix' f from rfl,LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec] at hw
    apply b.equivFun.symm.injective
    apply Subtype.ext
    exact hw
  have hzero:P.mulVecLin.comp f=0:= by
    apply LinearMap.ext
    intro v
    change P.mulVecLin (b.equivFun.symm v).val=0
    exact LinearMap.mem_ker.mp (b.equivFun.symm v).property
  have hPY:P*Y=0:= by
    have hPmat:LinearMap.toMatrix' P.mulVecLin=P:= by
      rw [← Matrix.toLin'_apply',LinearMap.toMatrix'_toLin']
    calc
      P*Y = LinearMap.toMatrix' P.mulVecLin*LinearMap.toMatrix' f:= by
        rw [hPmat]
      _ = LinearMap.toMatrix' (P.mulVecLin.comp f) :=
        (LinearMap.toMatrix'_comp _ _).symm
      _ = 0:= by rw [hzero,map_zero]
  obtain ⟨R,hR⟩:= Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (FiniteDeformation.transpose_surjective Y hY)
  refine ⟨Y,R.transpose,hPY,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using
    congrArg (fun M:Matrix (Output s ⊕ Input s) (Output s ⊕ Input s) ℂ =>
      M.transpose) hR
end FullStackFactors
end ResearchVerification.Friedland.RectH2.ChartFactorBases
end
section
namespace ResearchVerification.Friedland.RectH2.ConormalFiniteLift
open Matrix MvPolynomial LoewnerNormal ActualNormalProjection ConormalElimination
open scoped BigOperators
section Linearity
variable {N O J K U V:Type} [Fintype J] [Fintype K]
theorem slice_add (owner:O→N) (y:N→J→ℂ) (z:N→K→ℂ)
    (F G:Fin 3 × J × K→ℂ) (i:Fin 3) :
    slices owner y z (F+G) i=slices owner y z F i+slices owner y z G i:= by
  ext a b
  change (∑ j:J,∑ k:K,(y a j*z (owner b) k)*(F (i,j,k)+G (i,j,k))) =
    (∑ j:J,∑ k:K,(y a j*z (owner b) k)*F (i,j,k))+
    (∑ j:J,∑ k:K,(y a j*z (owner b) k)*G (i,j,k))
  simp only [mul_add,Finset.sum_add_distrib]
theorem slice_smul (owner:O→N) (y:N→J→ℂ) (z:N→K→ℂ)
    (c:ℂ) (F:Fin 3 × J × K→ℂ) (i:Fin 3) :
    slices owner y z (c • F) i=c • slices owner y z F i:= by
  ext a b
  change (∑ j:J,∑ k:K,(y a j*z (owner b) k)*(c*F (i,j,k))) =
    c*(∑ j:J,∑ k:K,(y a j*z (owner b) k)*F (i,j,k))
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem laurent_add (x:N→ℂ) (y:O→ℂ) (A B:Matrix N O ℂ) :
    LaurentProjection.laurentWeight x y (A+B)=
      LaurentProjection.laurentWeight x y A+LaurentProjection.laurentWeight x y B:= by
  ext i j
  simp only [LaurentProjection.laurentWeight,LaurentProjection.weight,Matrix.add_apply]
  ring
theorem laurent_smul (x:N→ℂ) (y:O→ℂ) (c:ℂ) (A:Matrix N O ℂ) :
    LaurentProjection.laurentWeight x y (c • A)=
      c • LaurentProjection.laurentWeight x y A:= by
  ext i j
  simp only [LaurentProjection.laurentWeight,LaurentProjection.weight,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring
variable [Fintype N] [Fintype O]
noncomputable def auxiliaryLin (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (owner:O→N) (x:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) :
    (Fin 3 × J × K→ℂ) →ₗ[ℂ] (U × V→ℂ) where
  toFun F ij:= (P*LaurentProjection.laurentWeight x (x ∘ owner)
    (slices owner y z F 2)*Q) ij.1 ij.2
  map_add' F G:= by
    funext ij
    simp only [slice_add,laurent_add,Matrix.mul_add,Matrix.add_mul,
      Matrix.add_apply,Pi.add_apply]
  map_smul' c F:= by
    funext ij
    simp only [slice_smul,laurent_smul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]
variable [DecidableEq J] [DecidableEq K]
noncomputable def auxiliaryMatrix (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (owner:O→N) (x:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) :
    Matrix (U × V) (Fin 3 × J × K) ℂ :=
  LinearMap.toMatrix' (auxiliaryLin P Q owner x y z)
theorem auxiliary_zero_iff (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (owner:O→N) (x:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) (F:Fin 3 × J × K→ℂ) :
    (auxiliaryMatrix P Q owner x y z).mulVec F=0 ↔
      P*LaurentProjection.laurentWeight x (x ∘ owner)
        (slices owner y z F 2)*Q=0:= by
  rw [auxiliaryMatrix,LinearMap.toMatrix'_mulVec]
  constructor
  · intro h
    ext i j
    exact congrFun h (i,j)
  · intro h
    funext ij
    exact congrArg (fun A:Matrix U V ℂ => A ij.1 ij.2) h
end Linearity
section Polynomial
variable {N J K:Type} [DecidableEq J] [DecidableEq K]
noncomputable def polyFirst (x:N→ℂ) (n:N):Fin 3→MvPolynomial Unit ℂ :=
  ![C 1,C (x n), C (x n^2)+X ()*C (direction x n)]
omit [DecidableEq J] [DecidableEq K] in
theorem eval_polyFirst (x:N→ℂ) (e:ℂ) (n:N) (i:Fin 3) :
    eval (fun _:Unit => e) (polyFirst x n i)=
      conic x (fun n => x n^2+e*direction x n) n i:= by
  fin_cases i <;> simp [polyFirst,conic]
noncomputable def primary (own:N→Bool) (x:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) :
    Matrix (PartialTangent.Col (Fin 3) J K N) (Fin 3 × J × K)
      (MvPolynomial Unit ℂ) :=
  (PartialTangent.matrix own (polyFirst x)
    (fun n j => C (y n j)) (fun n k => C (z n k))).transpose
theorem eval_primary (own:N→Bool) (x:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) (e:ℂ) :
    (primary own x y z).map (eval (fun _:Unit => e)) =
      (PartialTangent.matrix own
        (conic x (fun n => x n^2+e*direction x n)) y z).transpose:= by
  have h:= PartialTangent.eval_matrix own (polyFirst x)
    (fun n j => C (y n j)) (fun n k => C (z n k)) (fun _:Unit => e)
  ext i j
  have h':= congrArg (fun M:Matrix (Fin 3 × J × K) (PartialTangent.Col (Fin 3) J K N) ℂ => M j i) h
  simpa only [primary,Matrix.map_apply,Matrix.transpose_apply,eval_polyFirst,eval_C] using h'
end Polynomial
section Lift
variable {N O J K U V:Type}
  [Fintype N] [Fintype O] [Fintype J] [Fintype K] [Fintype U] [Fintype V]
  [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]
theorem exists_actual_tangent (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (own:N→Bool) (owner:O→N) (hown:∀ o,own (owner o)=true)
    (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (y:N→J→ℂ) (z:N→K→ℂ)
    (hP:P*leftFactors y=0) (hQ:rightFactors owner z*Q=0)
    (L:Matrix J N ℂ) (R:Matrix O K ℂ)
    (hL:L*leftFactors y=1) (hR:rightFactors owner z*R=1)
    (hkill:∀ M:Matrix N O ℂ,
      P*M=0→M*Q=0 →
      P*diagonal x*M=0→M*diagonal (x ∘ owner)*Q=0 →
      P*LaurentProjection.laurentWeight x (x ∘ owner) M*Q=0 →
      (∀ o,M (owner o) o=0)→M=0) :
    ∃ e:ℂ,e≠0 ∧ PartialTangent.At own
      (conic x (fun n => x n^2+e*direction x n)) y z:= by
  classical
  let A:= primary own x y z
  let B:= (auxiliaryMatrix P Q owner x y z).map (C:ℂ →+* MvPolynomial Unit ℂ)
  have hB (e:ℂ):B.map (eval (fun _:Unit => e)) =
      auxiliaryMatrix P Q owner x y z:= by
    ext i j
    exact eval_C _
  have h0:∀ F:Fin 3 × J × K→ℂ,
      (A.map (eval (fun _:Unit => 0))).mulVec F=0 →
      (B.map (eval (fun _:Unit => 0))).mulVec F=0→F=0:= by
    intro F hF hAux
    rw [show A=primary own x y z from rfl,eval_primary] at hF
    simp only [zero_mul,add_zero] at hF
    rw [hB] at hAux
    exact conormal_base_zero P Q own owner hown x hx y z hP hQ L R hL hR
      hkill F hF ((auxiliary_zero_iff P Q owner x y z F).mp hAux)
  have himp:∀ e:ℂ,e≠0→∀ F:Fin 3 × J × K→ℂ,
      (A.map (eval (fun _:Unit => e))).mulVec F=0 →
      (B.map (eval (fun _:Unit => e))).mulVec F=0:= by
    intro e he F hF
    rw [show A=primary own x y z from rfl,eval_primary] at hF
    rw [hB]
    exact (auxiliary_zero_iff P Q owner x y z F).mpr
      (conormal_auxiliary P Q own owner hown x hx hn e he y z hP hQ F hF)
  obtain ⟨e,he,hA⟩:= FiniteDeformation.finite_lift A B h0 himp
  rw [show A=primary own x y z from rfl,eval_primary] at hA
  refine ⟨e,he,(PartialTangent.at_iff_surjective _ _ _ _).mpr ?_⟩
  simpa only [Matrix.transpose_transpose] using
    FiniteDeformation.transpose_surjective _ hA
end Lift
end ResearchVerification.Friedland.RectH2.ConormalFiniteLift
end
section
namespace ResearchVerification.Friedland.RectH2.GeneralDirectionLift
open Matrix MvPolynomial LoewnerNormal ActualNormalProjection
open ConormalElimination (leftFactors rightFactors slice_left_zero slice_right_zero slice_recover)
open ConormalFiniteLift (slice_add slice_smul)
open scoped BigOperators
section Linearity
variable {N O J K U V:Type} [Fintype J] [Fintype K]
theorem divided_add (owner:O→N) (x w:N→ℂ)
    (A B:Matrix N O ℂ) :
    dividedWeight owner x w (A+B)=
      dividedWeight owner x w A+dividedWeight owner x w B:= by
  ext i j
  simp only [dividedWeight,Matrix.add_apply,mul_add]
theorem divided_smul (owner:O→N) (x w:N→ℂ)
    (c:ℂ) (A:Matrix N O ℂ) :
    dividedWeight owner x w (c • A)=
      c • dividedWeight owner x w A:= by
  ext i j
  simp only [dividedWeight,Matrix.smul_apply,smul_eq_mul]
  ring
variable [Fintype N] [Fintype O]
noncomputable def auxiliaryLin (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (owner:O→N) (x w:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) :
    (Fin 3 × J × K→ℂ) →ₗ[ℂ] (U × V→ℂ) where
  toFun F ij:= (P*dividedWeight owner x w
    (slices owner y z F 2)*Q) ij.1 ij.2
  map_add' F G:= by
    funext ij
    simp only [slice_add,divided_add,Matrix.mul_add,Matrix.add_mul,
      Matrix.add_apply,Pi.add_apply]
  map_smul' c F:= by
    funext ij
    simp only [slice_smul,divided_smul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]
variable [DecidableEq J] [DecidableEq K]
noncomputable def auxiliaryMatrix (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (owner:O→N) (x w:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) :
    Matrix (U × V) (Fin 3 × J × K) ℂ :=
  LinearMap.toMatrix' (auxiliaryLin P Q owner x w y z)
theorem auxiliary_zero_iff (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (owner:O→N) (x w:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) (F:Fin 3 × J × K→ℂ) :
    (auxiliaryMatrix P Q owner x w y z).mulVec F=0 ↔
      P*dividedWeight owner x w
        (slices owner y z F 2)*Q=0:= by
  rw [auxiliaryMatrix,LinearMap.toMatrix'_mulVec]
  constructor
  · intro h
    ext i j
    exact congrFun h (i,j)
  · intro h
    funext ij
    exact congrArg (fun A:Matrix U V ℂ => A ij.1 ij.2) h
end Linearity
section Polynomial
variable {N J K:Type} [DecidableEq J] [DecidableEq K]
noncomputable def polyFirst (x w:N→ℂ) (n:N):Fin 3→MvPolynomial Unit ℂ :=
  ![C 1,C (x n), C (x n^2)+X ()*C (w n)]
omit [DecidableEq J] [DecidableEq K] in
theorem eval_polyFirst (x w:N→ℂ) (e:ℂ) (n:N) (i:Fin 3) :
    eval (fun _:Unit => e) (polyFirst x w n i)=
      conic x (fun n => x n^2+e*w n) n i:= by
  fin_cases i <;> simp [polyFirst,conic]
noncomputable def primary (own:N→Bool) (x w:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) :
    Matrix (PartialTangent.Col (Fin 3) J K N) (Fin 3 × J × K)
      (MvPolynomial Unit ℂ) :=
  (PartialTangent.matrix own (polyFirst x w)
    (fun n j => C (y n j)) (fun n k => C (z n k))).transpose
theorem eval_primary (own:N→Bool) (x w:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) (e:ℂ) :
    (primary own x w y z).map (eval (fun _:Unit => e)) =
      (PartialTangent.matrix own
        (conic x (fun n => x n^2+e*w n)) y z).transpose:= by
  have h:= PartialTangent.eval_matrix own (polyFirst x w)
    (fun n j => C (y n j)) (fun n k => C (z n k)) (fun _:Unit => e)
  ext i j
  have h':= congrArg (fun M:Matrix (Fin 3 × J × K) (PartialTangent.Col (Fin 3) J K N) ℂ => M j i) h
  simpa only [primary,Matrix.map_apply,Matrix.transpose_apply,eval_polyFirst,eval_C] using h'
end Polynomial
section Lift
variable {N O J K U V:Type}
  [Fintype N] [Fintype O] [Fintype J] [Fintype K] [Fintype U] [Fintype V]
  [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]
omit [Fintype U] [Fintype V] in
theorem conormal_base_zero (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (own:N→Bool) (owner:O→N) (hown:∀ o,own (owner o)=true)
    (x w:N→ℂ) (hx:Function.Injective x)
    (y:N→J→ℂ) (z:N→K→ℂ)
    (hP:P*leftFactors y=0) (hQ:rightFactors owner z*Q=0)
    (L:Matrix J N ℂ) (R:Matrix O K ℂ)
    (hL:L*leftFactors y=1) (hR:rightFactors owner z*R=1)
    (hkill:∀ M:Matrix N O ℂ,
      P*M=0→M*Q=0 →
      P*diagonal x*M=0→M*diagonal (x ∘ owner)*Q=0 →
      P*dividedWeight owner x w M*Q=0 →
      (∀ o,M (owner o) o=0)→M=0)
    (F:Fin 3 × J × K→ℂ)
    (hF:(PartialTangent.matrix own
      (conic x (fun n => x n^2)) y z).transpose.mulVec F=0)
    (hAux:P*dividedWeight owner x w
      (slices owner y z F 2)*Q=0):F=0:= by
  have hF':(PartialTangent.matrix own
      (conic x (fun n => x n^2+0*w n)) y z).transpose.mulVec F=0:= by
    simpa only [zero_mul,add_zero] using hF
  have H:= actual_identity own owner hown x w hx 0 y z F hF'
  rw [zero_smul,add_zero] at H
  have hPM:= slice_left_zero P owner y z F 2 hP
  have hMQ:= slice_right_zero Q owner y z F 2 hQ
  have hMom:= base_moments P Q _ _ x (x ∘ owner) hPM hMQ
    (slice_left_zero P owner y z F 1 hP)
    (slice_right_zero Q owner y z F 1 hQ) H
  have hC:= (conormal_iff own (conic x (fun n => x n^2)) y z F).mp hF
  have hdiag (o:O):slices owner y z F 2 (owner o) o=0 :=
    hC.1 (owner o) (hown o) 2
  have h2:= hkill _ hPM hMQ hMom.1 hMom.2 hAux hdiag
  have h1:slices owner y z F 1=0:= by
    simpa only [h2,Matrix.mul_zero,Matrix.zero_mul,add_zero] using H
  have h0:slices owner y z F 0=0:= by
    ext n o
    have hh:= conic_left x (fun n => x n^2) y z F n (owner o) (hC.2.2 n)
    change slices owner y z F 0 n o + x n*slices owner y z F 1 n o +
      x n^2*slices owner y z F 2 n o=0 at hh
    simpa only [h1,h2,Matrix.zero_apply,mul_zero,add_zero] using hh
  funext a
  obtain ⟨i,j,k⟩:= a
  fin_cases i
  · exact slice_recover owner y z L R hL hR F 0 h0 j k
  · exact slice_recover owner y z L R hL hR F 1 h1 j k
  · exact slice_recover owner y z L R hL hR F 2 h2 j k
theorem exists_actual_tangent (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (own:N→Bool) (owner:O→N) (hown:∀ o,own (owner o)=true)
    (x w:N→ℂ) (hx:Function.Injective x)
    (y:N→J→ℂ) (z:N→K→ℂ)
    (hP:P*leftFactors y=0) (hQ:rightFactors owner z*Q=0)
    (L:Matrix J N ℂ) (R:Matrix O K ℂ)
    (hL:L*leftFactors y=1) (hR:rightFactors owner z*R=1)
    (hkill:∀ M:Matrix N O ℂ,
      P*M=0→M*Q=0 →
      P*diagonal x*M=0→M*diagonal (x ∘ owner)*Q=0 →
      P*dividedWeight owner x w M*Q=0 →
      (∀ o,M (owner o) o=0)→M=0) :
    ∃ e:ℂ,e≠0 ∧ PartialTangent.At own
      (conic x (fun n => x n^2+e*w n)) y z:= by
  classical
  let A:= primary own x w y z
  let B:= (auxiliaryMatrix P Q owner x w y z).map (C:ℂ →+* MvPolynomial Unit ℂ)
  have hB (e:ℂ):B.map (eval (fun _:Unit => e)) =
      auxiliaryMatrix P Q owner x w y z:= by
    ext i j
    exact eval_C _
  have h0:∀ F:Fin 3 × J × K→ℂ,
      (A.map (eval (fun _:Unit => 0))).mulVec F=0 →
      (B.map (eval (fun _:Unit => 0))).mulVec F=0→F=0:= by
    intro F hF hAux
    rw [show A=primary own x w y z from rfl,eval_primary] at hF
    simp only [zero_mul,add_zero] at hF
    rw [hB] at hAux
    exact conormal_base_zero P Q own owner hown x w hx y z hP hQ L R hL hR
      hkill F hF ((auxiliary_zero_iff P Q owner x w y z F).mp hAux)
  have himp:∀ e:ℂ,e≠0→∀ F:Fin 3 × J × K→ℂ,
      (A.map (eval (fun _:Unit => e))).mulVec F=0 →
      (B.map (eval (fun _:Unit => e))).mulVec F=0:= by
    intro e he F hF
    rw [show A=primary own x w y z from rfl,eval_primary] at hF
    rw [hB]
    apply (auxiliary_zero_iff P Q owner x w y z F).mpr
    have H:= actual_identity own owner hown x w hx e y z F hF
    exact projected_equation P Q _ _ _ x (x ∘ owner) e he
      (slice_left_zero P owner y z F 2 hP)
      (slice_right_zero Q owner y z F 2 hQ)
      (slice_left_zero P owner y z F 1 hP) H
  obtain ⟨e,he,hA⟩:= FiniteDeformation.finite_lift A B h0 himp
  rw [show A=primary own x w y z from rfl,eval_primary] at hA
  refine ⟨e,he,(PartialTangent.at_iff_surjective _ _ _ _).mpr ?_⟩
  simpa only [Matrix.transpose_transpose] using
    FiniteDeformation.transpose_surjective _ hA
end Lift
end ResearchVerification.Friedland.RectH2.GeneralDirectionLift
end
section
namespace ResearchVerification.Friedland.RectH2.PoleRepairLift
open Matrix WeightedMoments ActualPathBlocks ActualNormalProjection
open scoped BigOperators
section FreeMoments
variable {G H N O:Type}
  [Fintype G] [Fintype H] [Fintype N] [Fintype O]
  [DecidableEq G] [DecidableEq H] [DecidableEq N] [DecidableEq O]
theorem free_projected_paired
    (s:G→ℕ) (t:H→ℕ)
    (x:N→ℂ) (y:O→ℂ) (alpha:N→G→ℂ) (beta:O→H→ℂ)
    (V:Matrix (Index s 1) N ℂ) (W:Matrix (Index t 0) O ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (hW:W*evaluation t 0 y beta=1)
    (hx:∀ n,x n≠0) (hy:∀ o,y o≠0)
    (F:Matrix (Output s) (Index s 1) ℂ)
    (h0:∀ o i,F o (colIndex s 1 i)=0)
    (h1:∀ o i,F o (oneIndex s 1 i)=0)
    (hm:∀ o i,F o (rowIndex s 1 (low s i))=
      (if o=low s i then 1 else 0))
    (h2:∀ o i,F o (rowIndex s 1 (high s i))=
      (if o=high s i then 1 else 0))
    (X:Matrix (Input s) (Output t) ℂ) :
    (F*V)*LaurentProjection.laurentWeight x y
      (columns s 1 x alpha*X*projection t 0 W)*columns t 0 y beta=
      paired s t X:= by
  obtain ⟨hL0,hL1,hLm,hL2⟩ :=
    RationalPoleProjection.free_preserves_moments s x alpha V hV hx F h0 h1 hm h2
  rw [LaurentProjection.two_surviving_terms
    (F*V) (columns s 1 x alpha) X (projection t 0 W)
    (columns t 0 y beta) x y hL0 hL1
    (moment_zero t 0 y beta W hW) (moment_one t 0 y beta W hW)]
  rw [hL2,hLm,moment_two t 0 y beta W hW,moment_inverse t 0 y beta W hW hy]
  change selector (high s)*X*selector (high t)+
    selector (low s)*X*selector (low t)=_
  exact add_comm _ _
end FreeMoments
section Direction
variable {N O:Type}
theorem divided_direction_add (d:O→N) (x w v:N→ℂ)
    (eta:ℂ) (M:Matrix N O ℂ) :
    dividedWeight d x (fun n => w n+eta*v n) M =
      dividedWeight d x w M+eta • dividedWeight d x v M:= by
  ext n o
  simp only [dividedWeight,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    div_eq_mul_inv]
  ring
theorem base_direction_weight (d:O→N) (x:N→ℂ)
    (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (M:Matrix N O ℂ) (hd:∀ o,M (d o) o=0) :
    dividedWeight d x (ConormalElimination.direction x) M =
      LaurentProjection.laurentWeight x (x ∘ d) M:= by
  have he:∀ n o,x n=(x ∘ d) o→M n o=0:= by
    intro n o h
    have hnd:n=d o:= hx h
    rw [hnd]
    exact hd o
  exact LaurentProjection.actual_weight x (x ∘ d) M hn
    (fun o => hn (d o)) he
end Direction
section Linear
variable {N O I J U V:Type}
  [Fintype N] [Fintype O] [Fintype U] [Fintype V]
noncomputable def repairLin (P:Matrix I N ℂ) (Q:Matrix O J ℂ)
    (A:Matrix N U ℂ) (B:Matrix V O ℂ) (d:O→N) (x w:N→ℂ) :
    Matrix U V ℂ →ₗ[ℂ] Matrix I J ℂ where
  toFun X:= P*dividedWeight d x w (A*X*B)*Q
  map_add' X Y:= by
    simp only [Matrix.mul_add,Matrix.add_mul,GeneralDirectionLift.divided_add]
  map_smul' c X:= by
    simp only [Matrix.mul_smul,Matrix.smul_mul,
      GeneralDirectionLift.divided_smul,RingHom.id_apply]
noncomputable def diagonalLin (A:Matrix N U ℂ) (B:Matrix V O ℂ)
    (d:O→N):Matrix U V ℂ →ₗ[ℂ] (O→ℂ) where
  toFun X o:= (A*X*B) (d o) o
  map_add' X Y:= by
    funext o
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Pi.add_apply]
  map_smul' c X:= by
    funext o
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
      Pi.smul_apply,RingHom.id_apply]
end Linear
section Lift
variable {N O I J U V K L R:Type}
  [Fintype N] [Fintype O] [Fintype I] [Fintype J]
  [Fintype U] [Fintype V] [Fintype K] [Fintype L] [Fintype R]
  [DecidableEq N] [DecidableEq O] [DecidableEq L] [DecidableEq R]
theorem exists_tangent_of_projected_repair
    (P:Matrix I N ℂ) (Q:Matrix O J ℂ)
    (A:Matrix N U ℂ) (B:Matrix V O ℂ)
    (own:N→Bool) (d:O→N) (hown:∀ o,own (d o)=true)
    (x w:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (y:N→L→ℂ) (z:N→R→ℂ)
    (hP:P*ConormalElimination.leftFactors y=0)
    (hQ:ConormalElimination.rightFactors d z*Q=0)
    (Y:Matrix L N ℂ) (Z:Matrix O R ℂ)
    (hY:Y*ConormalElimination.leftFactors y=1)
    (hZ:ConormalElimination.rightFactors d z*Z=1)
    (hfactor:∀ M:Matrix N O ℂ,
      P*M=0→M*Q=0→P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0 →
      ∃ X:Matrix U V ℂ,M=A*X*B)
    (T0:Matrix U V ℂ →ₗ[ℂ] Matrix I J ℂ)
    (hT0:∀ X,T0 X=P*LaurentProjection.laurentWeight x (x ∘ d) (A*X*B)*Q)
    (C0:Matrix I J ℂ →ₗ[ℂ] (K→ℂ))
    (hCA:∀ X,C0 (T0 X)=0)
    (hbase:∀ X:Matrix U V ℂ,T0 X=0 →
      C0 (repairLin P Q A B d x w X)=0→diagonalLin A B d X=0→X=0) :
    ∃ eta eps:ℂ,eta≠0 ∧ eps≠0 ∧
      PartialTangent.At own
        (LoewnerNormal.conic x (fun n => x n^2+
          eps*(ConormalElimination.direction x n+eta*w n))) y z:= by
  obtain ⟨eta,hEta,hKill⟩:= MatrixPencilLift.projected_matrix_pencil
    T0 (repairLin P Q A B d x w) C0 (diagonalLin A B d) hCA hbase
  let v:N→ℂ:= fun n => ConormalElimination.direction x n+eta*w n
  have hk:∀ M:Matrix N O ℂ,
      P*M=0→M*Q=0→P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0→P*dividedWeight d x v M*Q=0 →
      (∀ o,M (d o) o=0)→M=0:= by
    intro M h0 h1 h2 h3 h4 hd
    obtain ⟨X,hX⟩:= hfactor M h0 h1 h2 h3
    have hD:diagonalLin A B d X=0:= by
      funext o
      change (A*X*B) (d o) o=0
      rw [← hX]
      exact hd o
    have heq:dividedWeight d x v M =
        LaurentProjection.laurentWeight x (x ∘ d) M+
          eta • dividedWeight d x w M:= by
      change dividedWeight d x
        (fun n => ConormalElimination.direction x n+eta*w n) M=_
      rw [divided_direction_add,base_direction_weight d x hx hn M hd]
    rw [heq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hX] at h4
    have hPencil:T0 X+eta • repairLin P Q A B d x w X=0:= by
      rw [hT0]
      exact h4
    have hz:= hKill X hPencil hD
    rw [hX,hz,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨eps,hEps,hSpan⟩ :=
    GeneralDirectionLift.exists_actual_tangent P Q own d hown x v hx
      y z hP hQ Y Z hY hZ hk
  exact ⟨eta,eps,hEta,hEps,hSpan⟩
end Lift
section ActualChartLift
open Module ChartFactorBases
variable {G H:Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
theorem free_exact_left_kernel (s:G→ℕ)
    (x:Index s 1→ℂ) (alpha:Index s 1→G→ℂ)
    (V:Matrix (Index s 1) (Index s 1) ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (F:Matrix (Output s) (Index s 1) ℂ)
    (h0:∀ o i,F o (colIndex s 1 i)=0)
    (h1:∀ o i,F o (oneIndex s 1 i)=0)
    (hr:(FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s)) :
    LinearMap.ker (FiniteDeformation.stack (F*V) (F*V*diagonal x)).mulVecLin =
      LinearMap.range (columns s 1 x alpha).mulVecLin:= by
  classical
  let A:= (FiniteDeformation.stack (F*V) (F*V*diagonal x)).mulVecLin
  let B:= (columns s 1 x alpha).mulVecLin
  have h0':(F*V)*columns s 1 x alpha=0:= by
    change (F*V)*(evaluation s 1 x alpha).submatrix id (colIndex s 1)=0
    rw [free_select_columns s x alpha V hV F]
    ext o i
    exact h0 o i
  have h1':(F*V)*diagonal x*columns s 1 x alpha=0:= by
    rw [RationalPoleProjection.free_selected_moment s x alpha V hV F x
      (oneIndex s 1) (fun n i => eval_one s 1 x alpha n i)]
    ext o i
    exact h1 o i
  have hAB:FiniteDeformation.stack (F*V) (F*V*diagonal x)*columns s 1 x alpha=0 :=
    stack_mul_zero _ _ _ h0' h1'
  have hsub:LinearMap.range B≤LinearMap.ker A:= by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (FiniteDeformation.stack (F*V) (F*V*diagonal x)).mulVec
      ((columns s 1 x alpha).mulVec v)=0
    rw [Matrix.mulVec_mulVec,hAB,Matrix.zero_mulVec]
  have hA:finrank ℂ (LinearMap.range A)=2*Fintype.card (Output s):= hr
  have hB:finrank ℂ (LinearMap.range B)=Fintype.card (Input s):= by
    rw [LinearMap.finrank_range_of_inj (LeftKernel.columns_injective s 1 x alpha V hV),
      Module.finrank_fintype_fun_eq_card]
  have H:= A.finrank_range_add_finrank_ker
  rw [hA,Module.finrank_fintype_fun_eq_card,LeftKernel.left_cardinality] at H
  exact (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm
theorem spans_of_free_direction_chart (s:G→ℕ) (t:H→ℕ)
    (own:Index s 1→Bool) (d:Index t 0→Index s 1)
    (hown:∀ o,own (d o)=true)
    (x:Index s 1→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (alpha:Index s 1→G→ℂ) (beta:Index t 0→H→ℂ)
    (V:Matrix (Index s 1) (Index s 1) ℂ)
    (W:Matrix (Index t 0) (Index t 0) ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (hW:W*evaluation t 0 (x ∘ d) beta=1)
    (F:Matrix (Output s) (Index s 1) ℂ)
    (h0:∀ o i,F o (colIndex s 1 i)=0)
    (h1:∀ o i,F o (oneIndex s 1 i)=0)
    (hm:∀ o i,F o (rowIndex s 1 (low s i))=if o=low s i then 1 else 0)
    (h2:∀ o i,F o (rowIndex s 1 (high s i))=if o=high s i then 1 else 0)
    (hr:(FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s))
    (w:Index s 1→ℂ)
    {K:Type} [Fintype K]
    (C0:Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (K→ℂ))
    (hCA:∀ X,C0 (paired s t X)=0)
    (hsep:∀ X:Matrix (Input s) (Output t) ℂ,paired s t X=0 →
      C0 (repairLin (F*V) (columns t 0 (x ∘ d) beta)
        (columns s 1 x alpha) (projection t 0 W) d x w X)=0 →
      (∀ o,(columns s 1 x alpha*X*projection t 0 W) (d o) o=0)→X=0)
    (hd:Function.Injective d) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s)
      (K:=Output t ⊕ Input t) own:= by
  classical
  let y:= x ∘ d
  let P:= F*V
  let Q:= columns t 0 y beta
  let A:= columns s 1 x alpha
  let B:= projection t 0 W
  obtain ⟨Y,L,hPY,hLY⟩:= full_stack_left_factors s x P hr
  obtain ⟨Z,R,hZQ,hZR⟩:= right_factors t y beta W hW
  let zfull:Index s 1→(Output t ⊕ Input t)→ℂ :=
    fun n k => if h:∃ o,d o=n then Z k (Classical.choose h) else 0
  have hZ:ConormalElimination.rightFactors d zfull=Z:= by
    ext k o
    change zfull (d o) k=Z k o
    have hex:∃ o',d o'=d o:= ⟨o,rfl⟩
    dsimp only [zfull]
    rw [dif_pos hex]
    exact congrArg (fun j => Z k j) (hd (Classical.choose_spec hex))
  have hP:P*ConormalElimination.leftFactors Y=0:= hPY
  have hQ:ConormalElimination.rightFactors d zfull*Q=0:= by
    rw [hZ]
    exact hZQ
  have hL:L*ConormalElimination.leftFactors Y=1:= hLY
  have hR:ConormalElimination.rightFactors d zfull*R=1:= by
    rw [hZ]
    exact hZR
  have hkerL:= free_exact_left_kernel s x alpha V hV F h0 h1 hr
  have hkerR:= RightStackedRank.exact_right_kernel t y beta W
    (Equiv.refl (Index t 0)) hW
  have hI:= LeftKernel.columns_left_inverse s 1 x alpha V hV
  have H:= RightStackedRank.selected_inverse t y beta W hW
    (rowIndex t 0) (row_injective t 0)
  have hJ:((evaluation t 0 y beta).submatrix id (rowIndex t 0)).transpose *
      B.transpose=1:= by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one,projection,B] using
      congrArg (fun M:Matrix (Output t) (Output t) ℂ => M.transpose) H
  have hfactor:∀ M:Matrix (Index s 1) (Index t 0) ℂ,
      P*M=0→M*Q=0→P*diagonal x*M=0→M*diagonal y*Q=0 →
      ∃ X:Matrix (Input s) (Output t) ℂ,M=A*X*B:= by
    intro M hM0 hM1 hM2 hM3
    have hPM:FiniteDeformation.stack P (P*diagonal x)*M=0 :=
      stack_mul_zero _ _ M hM0 hM2
    have hQM:RightStackedRank.rightStack t y beta*M.transpose=0:= by
      rw [right_stack_eq]
      apply stack_mul_zero
      · simpa only [Matrix.transpose_mul,Matrix.transpose_zero] using
          congrArg (fun M':Matrix (Index s 1) (Input t) ℂ => M'.transpose) hM1
      · simpa only [Matrix.transpose_mul,Matrix.diagonal_transpose,
          Matrix.transpose_zero,← Matrix.mul_assoc] using
          congrArg (fun M':Matrix (Index s 1) (Input t) ℂ => M'.transpose) hM3
    obtain ⟨X,hX⟩:= ResidualFactorization.factor_of_stacked
      (FiniteDeformation.stack P (P*diagonal x))
      (RightStackedRank.rightStack t y beta) A B.transpose
      (V.submatrix (colIndex s 1) id)
      ((evaluation t 0 y beta).submatrix id (rowIndex t 0)).transpose
      M hI hJ hkerL hkerR hPM hQM
    exact ⟨X,by simpa only [Matrix.transpose_transpose] using hX⟩
  let T0:= GroupedPathKernel.pairedLin s t
  have hT0:∀ X,T0 X=P*LaurentProjection.laurentWeight x y (A*X*B)*Q:= by
    intro X
    exact (free_projected_paired s t x y alpha beta V W hV hW hn
      (fun o => hn (d o)) F h0 h1
      hm h2 X).symm
  have hbase:∀ X:Matrix (Input s) (Output t) ℂ,T0 X=0 →
      C0 (repairLin P Q A B d x w X)=0→diagonalLin A B d X=0→X=0:= by
    intro X hX hp hD
    have hdiag (o:Index t 0):(A*X*B) (d o) o=0:= congrFun hD o
    exact hsep X hX hp hdiag
  obtain ⟨eta,eps,_,_,hspan⟩:= exists_tangent_of_projected_repair
    P Q A B own d hown x w hx hn Y zfull hP hQ L R hL hR hfactor
      T0 hT0 C0 hCA hbase
  exact ⟨_,_,_,hspan⟩
theorem spans_of_free_pole_chart (s:G→ℕ) (t:H→ℕ)
    (own:Index s 1→Bool) (d:Index t 0→Index s 1)
    (hown:∀ o,own (d o)=true)
    (x:Index s 1→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (alpha:Index s 1→G→ℂ) (beta:Index t 0→H→ℂ)
    (V:Matrix (Index s 1) (Index s 1) ℂ)
    (W:Matrix (Index t 0) (Index t 0) ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (hW:W*evaluation t 0 (x ∘ d) beta=1)
    (F:Matrix (Output s) (Index s 1) ℂ)
    (hrow:∀ o k,F o (rowIndex s 1 k)=if o=k then 1 else 0)
    (h0:∀ o i,F o (colIndex s 1 i)=0)
    (h1:∀ o i,F o (oneIndex s 1 i)=0)
    (hr:(FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s))
    (lam:ℂ) (hl:∀ n,x n≠lam)
    {K:Type} [Fintype K]
    (C0:Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (K→ℂ))
    (hCA:∀ X,C0 (paired s t X)=0)
    (hsep:∀ X:Matrix (Input s) (Output t) ℂ,paired s t X=0 →
      C0 (((F*V)*diagonal (fun n => (x n-lam)⁻¹)*columns s 1 x alpha)*X*
        (projection t 0 W*diagonal (fun o => (x (d o)-lam)⁻¹)*
          columns t 0 (x ∘ d) beta))=0 →
      (∀ o,(columns s 1 x alpha*X*projection t 0 W) (d o) o=0)→X=0)
    (hd:Function.Injective d) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s)
      (K:=Output t ⊕ Input t) own:= by
  classical
  apply spans_of_free_direction_chart s t own d hown x hx hn alpha beta V W
    hV hW F h0 h1 (fun o i => hrow o (low s i)) (fun o i => hrow o (high s i))
    hr (fun n => (x n-lam)⁻¹) C0 hCA ?_ hd
  intro X hX hp hdiag
  let A:= columns s 1 x alpha
  let B:= projection t 0 W
  let y:= x ∘ d
  have hcoinc (n:Index s 1) (o:Index t 0) (he:x n=y o) :
      (A*X*B) n o=0:= by
    have hno:n=d o:= hx he
    rw [hno]
    exact hdiag o
  have hpole:dividedWeight d x (fun n => (x n-lam)⁻¹) (A*X*B)=
      -RationalPoleProjection.poleWeight x y lam (A*X*B) :=
    RationalPoleProjection.divided_pole_weight x y lam (A*X*B) hl
      (fun o => hl (d o)) hcoinc
  change C0 ((F*V)*dividedWeight d x (fun n => (x n-lam)⁻¹)
    (A*X*B)*columns t 0 y beta)=0 at hp
  rw [hpole,Matrix.mul_neg,Matrix.neg_mul,map_neg,neg_eq_zero] at hp
  rw [RationalPoleProjection.project_pole (F*V) A X B
    (columns t 0 y beta) x y lam] at hp
  exact hsep X hX hp hdiag
end ActualChartLift
end ResearchVerification.Friedland.RectH2.PoleRepairLift
end
section
namespace ResearchVerification.Friedland.RectH2.AlignedSingleProduct
open Matrix Module LocalParameters ActualPathBlocks
open scoped BigOperators
section Selection
variable {I J:Type} [Fintype I] [DecidableEq I] [DecidableEq J]
end Selection
section Bridge
variable {A D G B:Type} [Fintype A] [Fintype D]
variable [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
end Bridge
theorem aligned_budget (b T q p:ℕ)
    (h:NarrowChart b T q p) (ha:Aligned T p) :
    let a:= (A b q).toNat
    let g:= (G b q).toNat
    let r:= (B T p).toNat
    let d:= (D T p).toNat
    g≤a ∧ r≤d ∧ a*d-g*r≤p:= by
  dsimp only
  have hA:0≤A b q:= le_of_lt h.left_pos
  have hG:0≤G b q:= le_of_lt h.positive_G
  have hB:0≤B T p:= le_of_lt ha.1
  have hD:0≤D T p:= hB.trans ha.2.2
  have hAG:= h.positive_a0
  unfold a0 at hAG
  have hga:(G b q).toNat≤(A b q).toNat:= by omega
  have hBD:B T p ≤ D T p:= ha.2.2
  have hbd:(B T p).toNat≤(D T p).toNat:= by omega
  have hmul:(G b q).toNat*(B T p).toNat≤
      (A b q).toNat*(D T p).toNat:= Nat.mul_le_mul hga hbd
  have hbudget:(A b q).toNat*(D T p).toNat≤
      (G b q).toNat*(B T p).toNat+p:= by
    have he:= (signed_identities b T q p).2.2.2.2
    have hz:A b q*D T p≤G b q*B T p+(p:ℤ):= by
      linarith only [he,h.slack_nonneg]
    have hc:(((A b q).toNat*(D T p).toNat:ℕ):ℤ)≤
        (((G b q).toNat*(B T p).toNat+p:ℕ):ℤ):= by
      simpa only [Nat.cast_mul,Nat.cast_add,Int.toNat_of_nonneg hA,
        Int.toNat_of_nonneg hG,Int.toNat_of_nonneg hB,Int.toNat_of_nonneg hD] using hz
    exact_mod_cast hc
  exact ⟨hga,hbd,by omega⟩
section ActualFloorZero
variable {A G B D:Type}
abbrev binaryLength:A ⊕ G→ℕ:= Sum.elim (fun _ => 1) (fun _ => 0)
abbrev highInput (a:A):WeightedMoments.Input (binaryLength (A:=A) (G:=G)) :=
  ⟨.inl a,(0:Fin 1)⟩
abbrev lowOutput (g:G):WeightedMoments.Output (binaryLength (A:=A) (G:=G)) :=
  ⟨.inr g,(0:Fin 1)⟩
variable [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D]
theorem floor_zero_cokernel_entry
    (X:Matrix (WeightedMoments.Input ((binaryLength (A:=A) (G:=G)))) (WeightedMoments.Output ((binaryLength (A:=B) (G:=D)))) ℂ)
    (g:G) (b:B) :
    paired ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) X (lowOutput (A:=A) g) (highInput (G:=D) b)=0:= by
  have hl:∀ i:WeightedMoments.Input ((binaryLength (A:=A) (G:=G))),
      lowOutput (A:=A) g ≠ WeightedMoments.low ((binaryLength (A:=A) (G:=G))) i:= by
    rintro ⟨a,i⟩ he
    rcases a with a|a
    · have hg:(Sum.inr g:A ⊕ G)=Sum.inl a :=
        congrArg (fun q:WeightedMoments.Output ((binaryLength (A:=A) (G:=G))) => q.1) he
      cases hg
    · exact Fin.elim0 i
  have hh:∀ i:WeightedMoments.Input ((binaryLength (A:=A) (G:=G))),
      lowOutput (A:=A) g ≠ WeightedMoments.high ((binaryLength (A:=A) (G:=G))) i:= by
    rintro ⟨a,i⟩ he
    rcases a with a|a
    · have hg:(Sum.inr g:A ⊕ G)=Sum.inl a :=
        congrArg (fun q:WeightedMoments.Output ((binaryLength (A:=A) (G:=G))) => q.1) he
      cases hg
    · exact Fin.elim0 i
  rw [paired,Matrix.add_apply,right_select,right_select,
    left_outside X _ _ hl,left_outside X _ _ hh,add_zero]
end ActualFloorZero
section AlignedActual
open WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart RegularRightChart
variable {A G B D:Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D]
def floorZeroFill (Z:Matrix A D ℂ):Matrix (Input ((binaryLength (A:=A) (G:=G)))) (Output ((binaryLength (A:=B) (G:=D)))) ℂ :=
  fun i j => match i.1,j.1 with
    | .inl a,.inr d => Z a d
    | _,_ => 0
theorem floorZeroFill_paired (Z:Matrix A D ℂ) :
    paired ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) (floorZeroFill (G:=G) (B:=B) Z)=0:= by
  apply (paired_zero_iff ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) _).mpr
  intro g h
  rcases h with b|d
  · have hz:block ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) (floorZeroFill (G:=G) (B:=B) Z) g (.inl b)=0:= by
      funext q
      rcases g with a|g <;> rfl
    rw [hz,Matrix.mulVec_zero]
  · funext q
    exact Fin.elim0 q.1
noncomputable def floorZeroResidual (Z:Matrix A D ℂ):Residual ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) :=
  ⟨floorZeroFill (G:=G) (B:=B) Z,
    LinearMap.mem_ker.mpr (floorZeroFill_paired (G:=G) (B:=B) Z)⟩
theorem floor_zero_residual_dimension :
    finrank ℂ (Residual ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))))=Fintype.card A*Fintype.card D:= by
  rw [GroupedPathKernel.grouped_kernel_dimension]
  simp [binaryLength,Fintype.sum_sum_type,Finset.sum_const]
theorem exists_regular_right_pole (lam:ℂ) (hlam:lam≠0)
    (M:Matrix B D ℂ) :
    ∃ p:Param ((binaryLength (A:=B) (G:=D)))→ℂ,MvPolynomial.eval p (regularPolePoly ((binaryLength (A:=B) (G:=D))) lam)≠0 ∧
      ∀ b d,actualPoleMoment ((binaryLength (A:=B) (G:=D))) p lam (lowOutput (A:=B) d)
        (highInput (G:=D) b)=M b d:= by
  classical
  let T:= TriangularRightChart.lengths (B:=B) (L:=D)
  let N:= TriangularRightChart.Nodes B D
  obtain ⟨u,hu,hun,he⟩:= JointEvaluationChart.extend_nodes (J:=N)
    (fun _:Unit => lam) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hlam)
  let n:N→ℂ:= fun i => u (.inr i)
  have hi:Function.Injective n:= fun i j h => Sum.inr.inj (hu h)
  have hn (i:N):n i≠0:= hun (.inr i)
  have hl (i:N):n i≠lam:= by
    intro h
    have h':u (Sum.inr i)=u (Sum.inl ()):= h.trans (he ()).symm
    have hh:(Sum.inr i:Unit ⊕ N)=Sum.inl ():= hu h'
    cases hh
  let x (b:B) (i:Fin 4):= n (TriangularRightChart.highNode b i)
  let z (d:D):= n (TriangularRightChart.lowNode d)
  have hx (b:B):Function.Injective (x b):= by
    intro i k h
    exact Fin.ext (congrArg (fun q:N => q.2.val) (hi h))
  have hxz (b:B) (i:Fin 4) (d:D):x b i≠z d:= by
    intro h
    have hh:(Sum.inl b:B ⊕ D)=Sum.inr d :=
      congrArg (fun q:N => q.1) (hi h)
    cases hh
  obtain ⟨beta,V,hV,hM⟩:= TriangularRightChart.prescribe_single_pole x z hx
    (fun b i => hn (TriangularRightChart.highNode b i))
    (fun d => hn (TriangularRightChart.lowNode d)) lam hlam
    (fun b i => hl (TriangularRightChart.highNode b i))
    (fun d => hl (TriangularRightChart.lowNode d)) hxz M
  have hnodes:TriangularRightChart.nodes x z=n:= by
    funext q
    rcases q with ⟨g,i⟩
    rcases g with b|d
    · rfl
    · have h:i=0:= Subsingleton.elim (α:= Fin 1) _ _
      subst i
      rfl
  let p:Param ((binaryLength (A:=B) (G:=D)))→ℂ:= Sum.elim (TriangularRightChart.nodes x z)
    (fun q => TriangularRightChart.weights beta q.1 q.2)
  have hV':V*evaluation ((binaryLength (A:=B) (G:=D))) 0 (node ((binaryLength (A:=B) (G:=D))) p) (weight ((binaryLength (A:=B) (G:=D))) p)=1:= hV
  have hnode:node ((binaryLength (A:=B) (G:=D))) p=n:= hnodes
  have hreg:MvPolynomial.eval p (regularPoly ((binaryLength (A:=B) (G:=D))))≠0 :=
    (regular_iff ((binaryLength (A:=B) (G:=D))) p).mpr ⟨by rw [hnode]; exact hn,
      by rw [hnode]; exact hi,Matrix.det_ne_zero_of_left_inverse hV'⟩
  have hp:MvPolynomial.eval p (regularPolePoly ((binaryLength (A:=B) (G:=D))) lam)≠0 :=
    (regularPole_iff ((binaryLength (A:=B) (G:=D))) p lam).mpr ⟨hreg,by rw [hnode]; exact hl⟩
  have hI:V=canonicalInverse ((binaryLength (A:=B) (G:=D))) p:= canonical_unique ((binaryLength (A:=B) (G:=D))) p hreg V hV'
  refine ⟨p,hp,?_⟩
  intro b d
  have he:= hM b d
  rw [hI] at he
  exact he
noncomputable def alignedLeft (f:G→A):Matrix G (Input ((binaryLength (A:=A) (G:=G)))) ℂ :=
  fun g i => if i=highInput (G:=G) (f g) then 1 else 0
theorem restricted_pole {F E:Type} [Fintype F] [Fintype E] (f:G→A) (l:F→G) (r:E→B) (h:E→D)
    (hf:Function.Injective (f ∘ l)) (hr:Function.Injective r)
    (hh:Function.Injective h) (lam:ℂ) (hlam:lam≠0) :
    ∃ p:Param (binaryLength (A:=B) (G:=D))→ℂ,MvPolynomial.eval p (regularPolePoly (binaryLength (A:=B) (G:=D)) lam)≠0 ∧
      finrank ℂ (LinearMap.ker
        (actualPoleRepair (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) (alignedLeft f) lam p)) ≤
      Fintype.card A*Fintype.card D-Fintype.card F*Fintype.card E:= by
  classical
  let M:Matrix B D ℂ:= fun b d => if ∃ i, r i=b ∧ h i=d then 1 else 0
  have hMr (e:E) (d:D):M (r e) d=if d=h e then 1 else 0:= by
    have he:(∃ i, r i=r e ∧ h i=d) ↔ d=h e:= by
      constructor
      · rintro ⟨i,hi,hd⟩
        rw [←hd,hr hi]
      · exact fun hd => ⟨e,rfl,hd.symm⟩
    simp only [M,he]
  obtain ⟨p,hp,hM⟩:= exists_regular_right_pole lam hlam M
  let R:= actualPoleRepair (binaryLength (A:=A) (G:=G)) (binaryLength (A:=B) (G:=D)) (alignedLeft f) lam p
  let P:(G × Input (binaryLength (A:=B) (G:=D))→ℂ) →ₗ[ℂ] (F × E→ℂ) :=
    { toFun:= fun Y q => Y (l q.1,highInput (G:=D) (r q.2))
      map_add':= fun _ _ => rfl
      map_smul':= fun _ _ => rfl }
  have hsurj:Function.Surjective (P.comp R):= by
    intro Y
    let Z (a:A) (d:D):ℂ :=
      if hq:∃ q:F × E,(f (l q.1),h q.2)=(a,d) then Y (Classical.choose hq) else 0
    have hZ (g:F) (b:E):Z (f (l g)) (h b)=Y (g,b):= by
      have hex:∃ q:F × E,(f (l q.1),h q.2)=(f (l g),h b):= ⟨(g,b),rfl⟩
      dsimp only [Z]
      rw [dif_pos hex]
      have he:= Classical.choose_spec hex
      have hq:Classical.choose hex=(g,b) :=
        Prod.ext (hf (congrArg Prod.fst he)) (hh (congrArg Prod.snd he))
      rw [hq]
    let X:= floorZeroResidual (G:=G) (B:=B) Z
    refine ⟨X,?_⟩
    funext q
    rcases q with ⟨g,b⟩
    change (alignedLeft f*X.val*actualPoleMoment (binaryLength (A:=B) (G:=D)) p lam) (l g)
      (highInput (G:=D) (r b))=Y (g,b)
    rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_eq_single (highInput (G:=G) (f (l g)))]
    · rw [show alignedLeft f (l g) (highInput (G:=G) (f (l g)))=1 from if_pos rfl]
      change (1:ℂ)*(X.val*actualPoleMoment (binaryLength (A:=B) (G:=D)) p lam)
        (highInput (G:=G) (f (l g))) (highInput (G:=D) (r b))=_
      rw [one_mul,Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_sum_type]
      change ((∑ c:B,∑ i:Fin 2,(0:ℂ)*
        actualPoleMoment (binaryLength (A:=B) (G:=D)) p lam ⟨.inl c,i⟩ (highInput (G:=D) (r b)))+
        (∑ d:D,∑ i:Fin 1,Z (f (l g)) d*
          actualPoleMoment (binaryLength (A:=B) (G:=D)) p lam ⟨.inr d,i⟩ (highInput (G:=D) (r b))))=_
      simp only [zero_mul,Finset.sum_const_zero,zero_add,Fin.sum_univ_one]
      have he (d:D) :
          actualPoleMoment (binaryLength (A:=B) (G:=D)) p lam (lowOutput (A:=B) d)
            (highInput (G:=D) (r b))=if d=h b then 1 else 0:= (hM (r b) d).trans (hMr b d)
      simp_rw [he]
      rw [Finset.sum_eq_single (h b)]
      · simpa only [ite_true,mul_one] using hZ g b
      · intro d _ hd
        simp [hd]
      · simp
    · intro i _ hi
      simp [alignedLeft,hi]
    · simp
  have hR:= (P.comp R).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,
    Module.finrank_fintype_fun_eq_card,Fintype.card_prod,
    floor_zero_residual_dimension] at hR
  refine ⟨p,hp,?_⟩
  have hle:LinearMap.ker R ≤ LinearMap.ker (P.comp R):= by
    intro X hX
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hX,map_zero]
  exact le_trans (Submodule.finrank_mono hle) (by rw [←hR, Nat.add_sub_cancel_left])
theorem selected_actual_scalar_tests
    {F E:Type} [Fintype F] [Fintype E]
    (f:G→A) (l:F→G) (r:E→B) (h:E→D)
    (hf:Function.Injective (f ∘ l)) (hr:Function.Injective r)
    (hh:Function.Injective h) (lam:ℂ) (hlam:lam≠0)
    (hbudget:Fintype.card A*Fintype.card D-Fintype.card F*Fintype.card E≤
      Fintype.card (Nodes ((binaryLength (A:=B) (G:=D))))) :
    ∃ p:Param ((binaryLength (A:=B) (G:=D)))→ℂ,MvPolynomial.eval p (regularPolePoly ((binaryLength (A:=B) (G:=D))) lam)≠0 ∧
      ∃ ell:Nodes ((binaryLength (A:=B) (G:=D)))→Module.Dual ℂ (A ⊕ G→ℂ),
        ∀ X:Residual ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))),actualPoleRepair ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) (alignedLeft f) lam p X=0 →
          (∀ n,ell n (canonicalColumns ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) p n X)=0)→X=0:= by
  apply exists_actual_pole_scalar_tests ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) (alignedLeft f) lam
  · intro g k
    rcases g with a|g <;> rcases k with b|d <;> simp [binaryLength]
  · obtain ⟨p,hp,hdim⟩:= restricted_pole f l r h hf hr hh lam hlam
    refine ⟨p,hp,?_⟩
    exact hdim.trans hbudget
end AlignedActual
section CommonAlignedChart
open WeightedMoments ActualSupportRank ActualGenericCompletion
  PolynomialRightChart RegularRightChart SharedWeightOpen
variable {A G B D J:Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D] [Fintype J]
theorem extend_aligned_nodes (p:Param ((binaryLength (A:=B) (G:=D)))→ℂ) (lam:ℂ) (hlam:lam≠0)
    (hp:MvPolynomial.eval p (regularPolePoly ((binaryLength (A:=B) (G:=D))) lam)≠0) :
    ∃ z:Nodes ((binaryLength (A:=B) (G:=D))) ⊕ J→ℂ, Function.Injective z ∧
      (∀ i,z i≠0) ∧ (∀ i,z i≠lam) ∧ (∀ i,z (.inl i)=node ((binaryLength (A:=B) (G:=D))) p i):= by
  classical
  obtain ⟨hr,hl⟩:= (regularPole_iff ((binaryLength (A:=B) (G:=D))) p lam).mp hp
  obtain ⟨hn,hi,_⟩:= (regular_iff ((binaryLength (A:=B) (G:=D))) p).mp hr
  let u:Nodes ((binaryLength (A:=B) (G:=D))) ⊕ Unit→ℂ:= Sum.elim (node ((binaryLength (A:=B) (G:=D))) p) (fun _ => lam)
  have hu:Function.Injective u:= by
    intro a b hab
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (hi hab)
    · exact (hl a hab).elim
    · exact (hl b hab.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  have hun (i:Nodes ((binaryLength (A:=B) (G:=D))) ⊕ Unit):u i≠0:= by
    cases i with
    | inl i => exact hn i
    | inr i => exact hlam
  obtain ⟨v,hv,hvn,hve⟩:= JointEvaluationChart.extend_nodes (J:=J) u hu hun
  let emb:Nodes ((binaryLength (A:=B) (G:=D))) ⊕ J→(Nodes ((binaryLength (A:=B) (G:=D))) ⊕ Unit) ⊕ J :=
    Sum.elim (fun i => .inl (.inl i)) Sum.inr
  have he:Function.Injective emb:= by
    intro a b hab
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj hab))
    · cases hab
    · cases hab
    · exact congrArg Sum.inr (Sum.inr.inj hab)
  refine ⟨v ∘ emb,hv.comp he,fun i => hvn (emb i),?_,?_⟩
  · intro i hi'
    have hEq:v (emb i)=v (.inl (.inr ())):= hi'.trans (hve (.inr ())).symm
    have hh:= hv hEq
    rcases i with i|i <;> cases hh
  · intro i
    exact hve (.inl i)
theorem spans_of_selected_chart
    {F E:Type} [Fintype F] [Fintype E]
    (f:G→A) (l:F→G) (r:E→B) (h:E→D)
    (hf:Function.Injective (f ∘ l)) (hr:Function.Injective r)
    (hh:Function.Injective h)
    (e:Nodes ((binaryLength (A:=B) (G:=D))) ⊕ J ≃ Index ((binaryLength (A:=A) (G:=G))) 1)
    (own:Index ((binaryLength (A:=A) (G:=G))) 1→Bool) (hown:∀ o:Nodes ((binaryLength (A:=B) (G:=D))),own (e (.inl o))=true)
    (hbudget:Fintype.card A*Fintype.card D-Fintype.card F*Fintype.card E≤
      Fintype.card (Nodes ((binaryLength (A:=B) (G:=D))))) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output ((binaryLength (A:=A) (G:=G))) ⊕ Input ((binaryLength (A:=A) (G:=G))))
      (K:=Output ((binaryLength (A:=B) (G:=D))) ⊕ Input ((binaryLength (A:=B) (G:=D)))) own:= by
  classical
  let lam:ℂ:= 1
  have hlam:lam≠0:= one_ne_zero
  obtain ⟨p,hp,ell,hell⟩:= selected_actual_scalar_tests f l r h hf hr hh lam hlam hbudget
  obtain ⟨z,hzi,hzn,hzl,hze⟩:= extend_aligned_nodes (J:=J) p lam hlam hp
  let x:Index ((binaryLength (A:=A) (G:=G))) 1→ℂ:= z ∘ e.symm
  let d:Nodes ((binaryLength (A:=B) (G:=D)))→Index ((binaryLength (A:=A) (G:=G))) 1:= fun o => e (.inl o)
  have hx:Function.Injective x:= hzi.comp e.symm.injective
  have hn:∀ n,x n≠0:= fun n => hzn (e.symm n)
  have hl:∀ n,x n≠lam:= fun n => hzl (e.symm n)
  have hxy:x ∘ d=node ((binaryLength (A:=B) (G:=D))) p:= by
    funext o
    simpa only [x,d,Function.comp_apply,Equiv.symm_apply_apply] using hze o
  let M:Matrix G A ℂ:= fun g a => if a=f g then 1 else 0
  obtain ⟨Q,hQ,hopen⟩:= TriangularLeftChart.exists_fixed_single_pole_open
    x hx hn lam hlam hl M
  let K:= LinearMap.ker (actualPoleRepair ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) (alignedLeft f) lam p)
  let C:Nodes ((binaryLength (A:=B) (G:=D)))→K →ₗ[ℂ] (A ⊕ G→ℂ) :=
    fun i => (canonicalColumns ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) p i).comp K.subtype
  have hC:∀ X:K,(∀ i,ell i (C i X)=0)→X=0:= by
    intro X hX
    apply Subtype.ext
    exact hell X.val (LinearMap.mem_ker.mp X.property) hX
  let:Module.Free ℂ K:= Module.Free.of_divisionRing ℂ K
  obtain ⟨a,ha,hsep⟩:= exists_indexed_weights_with_open (E:=↥K) (G:=A ⊕ G) e
    (Module.finBasis ℂ K) C ell hC Q hQ
  obtain ⟨V,F,hV,hfix,hr,hM⟩:= hopen _ ha
  let alpha:= LeftRankOpen.leftAlpha ((binaryLength (A:=A) (G:=G))) e a
  have hV':V*evaluation ((binaryLength (A:=A) (G:=G))) 1 x alpha=1:= hV
  have hrow (o k:Output ((binaryLength (A:=A) (G:=G)))):F o (rowIndex ((binaryLength (A:=A) (G:=G))) 1 k)=if o=k then 1 else 0:= by
    have hf':∀ b:A,rowIndex ((binaryLength (A:=A) (G:=G))) 1 k≠TriangularLeftChart.highNode (L:=G) b 4:= by
      intro b he
      have hh':= congrArg (fun q:Index ((binaryLength (A:=A) (G:=G))) 1 => q.2.val) he
      change 3*k.2.val=4 at hh'
      omega
    rw [hfix o _ (Or.inr hf')]
    simp only [(row_injective ((binaryLength (A:=A) (G:=G))) 1).eq_iff]
  have h0 (o:Output ((binaryLength (A:=A) (G:=G)))) (i:Input ((binaryLength (A:=A) (G:=G)))):F o (colIndex ((binaryLength (A:=A) (G:=G))) 1 i)=0:= by
    rw [hfix o _ (Or.inr (fun b => Ne.symm
      (TriangularLeftChart.high_final_ne_col (L:=G) b i)))]
    exact if_neg (row_ne_col ((binaryLength (A:=A) (G:=G))) 1 o i)
  have h1 (o:Output ((binaryLength (A:=A) (G:=G)))) (i:Input ((binaryLength (A:=A) (G:=G)))):F o (oneIndex ((binaryLength (A:=A) (G:=G))) 1 i)=0:= by
    have hf':∀ b:A,oneIndex ((binaryLength (A:=A) (G:=G))) 1 i≠TriangularLeftChart.highNode (L:=G) b 4:= by
      intro b he
      have hh':= congrArg (fun q:Index ((binaryLength (A:=A) (G:=G))) 1 => q.2.val) he
      change 3*i.2.val+2=4 at hh'
      omega
    rw [hfix o _ (Or.inr hf')]
    exact if_neg (row_ne_one ((binaryLength (A:=A) (G:=G))) 1 o i)
  let P:= (F*V)*diagonal (fun n => (x n-lam)⁻¹)*columns ((binaryLength (A:=A) (G:=G))) 1 x alpha
  have hP (g:G) (i:Input ((binaryLength (A:=A) (G:=G)))) :
      P (lowOutput (A:=A) g) i=alignedLeft f g i:= by
    rcases i with ⟨k,j⟩
    rcases k with k|k
    · have hj:j=(0:Fin 1):= Subsingleton.elim (α:=Fin 1) _ _
      subst j
      have he:= hM g k
      change P (lowOutput (A:=A) g) (highInput (G:=G) k)=M g k at he
      rw [he]
      change (if k=f g then 1 else 0)=
        if highInput (G:=G) k=highInput (G:=G) (f g) then 1 else 0
      have hk:highInput (G:=G) k=highInput (G:=G) (f g) ↔ k=f g:= by
        constructor
        · intro hk'
          exact Sum.inl.inj (congrArg (fun i:Input ((binaryLength (A:=A) (G:=G))) => i.1) hk')
        · rintro rfl
          rfl
      simp only [hk]
    · exact Fin.elim0 j
  let C0:Matrix (Output ((binaryLength (A:=A) (G:=G)))) (Input ((binaryLength (A:=B) (G:=D)))) ℂ →ₗ[ℂ] (G × B→ℂ):= {
    toFun:= fun Y q => Y (lowOutput (A:=A) q.1) (highInput (G:=D) q.2)
    map_add':= by intros; rfl
    map_smul':= by intros; rfl }
  have hCA (X:Matrix (Input ((binaryLength (A:=A) (G:=G)))) (Output ((binaryLength (A:=B) (G:=D)))) ℂ):C0 (paired ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) X)=0:= by
    funext q
    exact floor_zero_cokernel_entry X q.1 q.2
  have hregular:= ((regularPole_iff ((binaryLength (A:=B) (G:=D))) p lam).mp hp).1
  let W:= canonicalInverse ((binaryLength (A:=B) (G:=D))) p
  let beta:= weight ((binaryLength (A:=B) (G:=D))) p
  have hW:W*evaluation ((binaryLength (A:=B) (G:=D))) 0 (x ∘ d) beta=1:= by
    rw [hxy]
    exact canonical_left_inverse ((binaryLength (A:=B) (G:=D))) p hregular
  have hkill (X:Matrix (Input ((binaryLength (A:=A) (G:=G)))) (Output ((binaryLength (A:=B) (G:=D)))) ℂ) (hX:paired ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) X=0)
      (hRepair:C0 (P*X*(projection ((binaryLength (A:=B) (G:=D))) 0 W*diagonal (fun o => (x (d o)-lam)⁻¹)*
        columns ((binaryLength (A:=B) (G:=D))) 0 (x ∘ d) beta))=0)
      (hdiag:∀ o,(columns ((binaryLength (A:=A) (G:=G))) 1 x alpha*X*projection ((binaryLength (A:=B) (G:=D))) 0 W) (d o) o=0):X=0:= by
    let Y:Residual ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))):= ⟨X,LinearMap.mem_ker.mpr hX⟩
    have heq:(fun o:Nodes ((binaryLength (A:=B) (G:=D))) => (x (d o)-lam)⁻¹)=
        (fun o:Nodes ((binaryLength (A:=B) (G:=D))) => (node ((binaryLength (A:=B) (G:=D))) p o-lam)⁻¹):= by
      funext o
      rw [show x (d o)=node ((binaryLength (A:=B) (G:=D))) p o from congrFun hxy o]
    rw [hxy,heq] at hRepair
    change C0 (P*X*actualPoleMoment ((binaryLength (A:=B) (G:=D))) p lam)=0 at hRepair
    have hR:actualPoleRepair ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) (alignedLeft f) lam p Y=0:= by
      funext q
      rcases q with ⟨g,⟨k,j⟩⟩
      rcases k with k|k
      · have hj:j=(0:Fin 1):= Subsingleton.elim (α:=Fin 1) _ _
        subst j
        have H:= congrFun hRepair (g,k)
        change (P*X*actualPoleMoment ((binaryLength (A:=B) (G:=D))) p lam) (lowOutput (A:=A) g)
          (highInput (G:=D) k)=0 at H
        change (alignedLeft f*X*actualPoleMoment ((binaryLength (A:=B) (G:=D))) p lam) g
          (highInput (G:=D) k)=0
        have hprod:(P*X*actualPoleMoment ((binaryLength (A:=B) (G:=D))) p lam) (lowOutput (A:=A) g)
            (highInput (G:=D) k)=
            (alignedLeft f*X*actualPoleMoment ((binaryLength (A:=B) (G:=D))) p lam) g (highInput (G:=D) k):= by
          rw [Matrix.mul_assoc P X,Matrix.mul_assoc (alignedLeft f) X]
          apply Finset.sum_congr rfl
          intro i _
          exact congrArg (fun y:ℂ => y*(X*actualPoleMoment ((binaryLength (A:=B) (G:=D))) p lam) i (highInput (G:=D) k)) (hP g i)
        rwa [← hprod]
      · exact Fin.elim0 j
    let YK:K:= ⟨Y,LinearMap.mem_ker.mpr hR⟩
    have hY:YK=0:= by
      apply hsep YK
      intro o
      change testLin (canonicalColumns ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) p) a Y o=0
      rw [← JointEvaluationChart.shared_diagonal ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) p z hze
        ((regular_iff ((binaryLength (A:=B) (G:=D))) p).mp hregular).1 a Y o]
      rw [← ResidualFactorization.diagonal_reindex ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) e z a W X o]
      exact hdiag o
    have hY0:Y=0:= congrArg Subtype.val hY
    exact congrArg Subtype.val hY0
  exact PoleRepairLift.spans_of_free_pole_chart ((binaryLength (A:=A) (G:=G))) ((binaryLength (A:=B) (G:=D))) own d hown x hx hn
    alpha beta V W hV' hW F hrow h0 h1 hr lam hl C0 hCA hkill
    (fun a b he => Sum.inl.inj (e.injective he))
end CommonAlignedChart
end ResearchVerification.Friedland.RectH2.AlignedSingleProduct
end
section
namespace ResearchVerification.Friedland.RectH2.DenseInverseLift
open Matrix MvPolynomial LoewnerNormal ActualNormalProjection
  ConormalElimination ConormalFiniteLift
open scoped BigOperators
theorem inverse_divided (a b:ℂ) (ha:a≠0) (hb:b≠0) (hne:a≠b) :
    (-a⁻¹-(-b⁻¹))/(a-b)=a⁻¹*b⁻¹:= by
  field_simp [ha,hb,sub_ne_zero.mpr hne]
  ring
section Weight
variable {N O:Type} [Fintype N] [Fintype O]
  [DecidableEq N] [DecidableEq O]
theorem inverse_weight (x:N→ℂ) (owner:O→N)
    (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (M:Matrix N O ℂ) (hd:∀ o,M (owner o) o=0) :
    dividedWeight owner x (fun n => -(x n)⁻¹) M =
      diagonal (fun n => (x n)⁻¹)*M*diagonal (fun o => (x (owner o))⁻¹):= by
  ext n o
  simp only [dividedWeight,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he:x n=x (owner o)
  · have h:n=owner o:= hx he
    subst n
    simp [hd o]
  · rw [inverse_divided _ _ (hn n) (hn (owner o)) he]
    ring
end Weight
section Recover
variable {N O J K:Type} [Fintype N] [Fintype O] [Fintype J] [Fintype K]
  [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]
theorem base_recover (own:N→Bool) (owner:O→N)
    (hown:∀ o,own (owner o)=true)
    (x:N→ℂ) (hx:Function.Injective x)
    (y:N→J→ℂ) (z:N→K→ℂ)
    (L:Matrix J N ℂ) (R:Matrix O K ℂ)
    (hL:L*leftFactors y=1) (hR:rightFactors owner z*R=1)
    (F:Fin 3 × J × K→ℂ)
    (hF:(PartialTangent.matrix own
      (conic x (fun n => x n^2)) y z).transpose.mulVec F=0)
    (h2:slices owner y z F 2=0):F=0:= by
  have hF':(PartialTangent.matrix own
      (conic x (fun n => x n^2+0*(0:ℂ))) y z).transpose.mulVec F=0:= by
    simpa only [zero_mul,add_zero] using hF
  have H:= actual_identity own owner hown x (fun _ => 0) hx 0 y z F hF'
  rw [zero_smul,add_zero] at H
  have h1:slices owner y z F 1=0:= by
    simpa only [h2,Matrix.mul_zero,Matrix.zero_mul,add_zero] using H
  have hC:= (conormal_iff own (conic x (fun n => x n^2)) y z F).mp hF
  have h0:slices owner y z F 0=0:= by
    ext n o
    have hh:= conic_left x (fun n => x n^2) y z F n (owner o) (hC.2.2 n)
    change slices owner y z F 0 n o + x n*slices owner y z F 1 n o +
      x n^2*slices owner y z F 2 n o=0 at hh
    simpa only [h1,h2,Matrix.zero_apply,mul_zero,add_zero] using hh
  funext a
  obtain ⟨i,j,k⟩:= a
  fin_cases i
  · exact slice_recover owner y z L R hL hR F 0 h0 j k
  · exact slice_recover owner y z L R hL hR F 1 h1 j k
  · exact slice_recover owner y z L R hL hR F 2 h2 j k
end Recover
section Auxiliary
variable {N O J K U V:Type} [Fintype N] [Fintype O] [Fintype J] [Fintype K]
noncomputable def projectedSliceLin (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (owner:O→N) (y:N→J→ℂ) (z:N→K→ℂ) :
    (Fin 3 × J × K→ℂ) →ₗ[ℂ] (U × V→ℂ) where
  toFun F ij:= (P*slices owner y z F 2*Q) ij.1 ij.2
  map_add' F G:= by
    funext ij
    simp only [slice_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Pi.add_apply]
  map_smul' c F:= by
    funext ij
    simp only [slice_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
      Pi.smul_apply,RingHom.id_apply]
variable [DecidableEq J] [DecidableEq K]
noncomputable def projectedSliceMatrix (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (owner:O→N) (y:N→J→ℂ) (z:N→K→ℂ) :
    Matrix (U × V) (Fin 3 × J × K) ℂ :=
  LinearMap.toMatrix' (projectedSliceLin P Q owner y z)
theorem projectedSlice_zero (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (owner:O→N) (y:N→J→ℂ) (z:N→K→ℂ)
    (F:Fin 3 × J × K→ℂ) :
    (projectedSliceMatrix P Q owner y z).mulVec F=0 ↔
      P*slices owner y z F 2*Q=0:= by
  rw [projectedSliceMatrix,LinearMap.toMatrix'_mulVec]
  constructor
  · intro h
    ext i j
    exact congrFun h (i,j)
  · intro h
    funext ij
    exact congrArg (fun A:Matrix U V ℂ => A ij.1 ij.2) h
end Auxiliary
noncomputable def inverseFirst {N:Type} (x:N→ℂ) (n:N) :
    Fin 3→MvPolynomial Unit ℂ :=
  ![C 1,C (x n), C (x n^2)+X ()*C (-(x n)⁻¹)]
theorem eval_inverseFirst {N:Type} (x:N→ℂ) (e:ℂ) (n:N) (i:Fin 3) :
    eval (fun _:Unit => e) (inverseFirst x n i)=
      conic x (fun n => x n^2+e*(-(x n)⁻¹)) n i:= by
  fin_cases i <;> simp [inverseFirst,conic]
section Polynomial
variable {N J K:Type} [DecidableEq J] [DecidableEq K]
noncomputable def inversePrimary (own:N→Bool) (x:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) :
    Matrix (PartialTangent.Col (Fin 3) J K N) (Fin 3 × J × K)
      (MvPolynomial Unit ℂ) :=
  (PartialTangent.matrix own (inverseFirst x)
    (fun n j => C (y n j)) (fun n k => C (z n k))).transpose
theorem eval_inversePrimary (own:N→Bool) (x:N→ℂ)
    (y:N→J→ℂ) (z:N→K→ℂ) (e:ℂ) :
    (inversePrimary own x y z).map (eval (fun _:Unit => e)) =
      (PartialTangent.matrix own
        (conic x (fun n => x n^2+e*(-(x n)⁻¹))) y z).transpose:= by
  have h:= PartialTangent.eval_matrix own (inverseFirst x)
    (fun n j => C (y n j)) (fun n k => C (z n k)) (fun _:Unit => e)
  ext i j
  have h':= congrArg (fun M:Matrix (Fin 3 × J × K) (PartialTangent.Col (Fin 3) J K N) ℂ => M j i) h
  simpa only [inversePrimary,Matrix.map_apply,Matrix.transpose_apply,eval_inverseFirst,eval_C] using h'
end Polynomial
section Lift
variable {N O J K U V:Type}
  [Fintype N] [Fintype O] [Fintype J] [Fintype K] [Fintype U] [Fintype V]
  [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]
theorem exists_inverse_tangent (P:Matrix U N ℂ) (Q:Matrix O V ℂ)
    (own:N→Bool) (owner:O→N) (hown:∀ o,own (owner o)=true)
    (x:N→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (y:N→J→ℂ) (z:N→K→ℂ)
    (hP:P*leftFactors y=0) (hQ:rightFactors owner z*Q=0)
    (L:Matrix J N ℂ) (R:Matrix O K ℂ)
    (hL:L*leftFactors y=1) (hR:rightFactors owner z*R=1)
    (hkill:∀ M:Matrix N O ℂ,
      P*M=0→M*Q=0→P*diagonal x*M=0 →
      M*diagonal (x ∘ owner)*Q=0 →
      (P*diagonal (fun n => (x n)⁻¹))*M*
        (diagonal (fun o => (x (owner o))⁻¹)*Q)=0→M=0) :
    ∃ e:ℂ,e≠0 ∧ PartialTangent.At own
      (conic x (fun n => x n^2+e*(-(x n)⁻¹))) y z:= by
  classical
  let P':= P*diagonal (fun n => (x n)⁻¹)
  let Q':= diagonal (fun o => (x (owner o))⁻¹)*Q
  let A:= inversePrimary own x y z
  let B:= (projectedSliceMatrix P' Q' owner y z).map
    (C:ℂ →+* MvPolynomial Unit ℂ)
  have hB (e:ℂ):B.map (eval (fun _:Unit => e)) =
      projectedSliceMatrix P' Q' owner y z:= by
    ext i j
    exact eval_C _
  have h0:∀ F:Fin 3 × J × K→ℂ,
      (A.map (eval (fun _:Unit => 0))).mulVec F=0 →
      (B.map (eval (fun _:Unit => 0))).mulVec F=0→F=0:= by
    intro F hF hAux
    rw [show A=inversePrimary own x y z from rfl,eval_inversePrimary] at hF
    have hF0:(PartialTangent.matrix own
      (conic x (fun n => x n^2)) y z).transpose.mulVec F=0:= by
      simpa only [zero_mul,add_zero] using hF
    have H:= actual_identity own owner hown x (fun n => -(x n)⁻¹) hx 0 y z F hF
    rw [zero_smul,add_zero] at H
    have hPM:= slice_left_zero P owner y z F 2 hP
    have hMQ:= slice_right_zero Q owner y z F 2 hQ
    have hm:= base_moments P Q _ _ x (x ∘ owner) hPM hMQ
      (slice_left_zero P owner y z F 1 hP)
      (slice_right_zero Q owner y z F 1 hQ) H
    rw [hB] at hAux
    have h2:= hkill _ hPM hMQ hm.1 hm.2
      ((projectedSlice_zero P' Q' owner y z F).mp hAux)
    exact base_recover own owner hown x hx y z L R hL hR F hF0 h2
  have himp:∀ e:ℂ,e≠0→∀ F:Fin 3 × J × K→ℂ,
      (A.map (eval (fun _:Unit => e))).mulVec F=0 →
      (B.map (eval (fun _:Unit => e))).mulVec F=0:= by
    intro e he F hF
    rw [show A=inversePrimary own x y z from rfl,eval_inversePrimary] at hF
    have hC:= (conormal_iff own
      (conic x (fun n => x n^2+e*(-(x n)⁻¹))) y z F).mp hF
    have hd (o:O):slices owner y z F 2 (owner o) o=0 :=
      hC.1 (owner o) (hown o) 2
    have H:= actual_identity own owner hown x (fun n => -(x n)⁻¹) hx e y z F hF
    have Hcross:= projected_equation P Q _ _ _ x (x ∘ owner) e he
      (slice_left_zero P owner y z F 2 hP)
      (slice_right_zero Q owner y z F 2 hQ)
      (slice_left_zero P owner y z F 1 hP) H
    rw [inverse_weight x owner hx hn _ hd] at Hcross
    rw [hB]
    apply (projectedSlice_zero P' Q' owner y z F).mpr
    simpa only [P',Q',Matrix.mul_assoc] using Hcross
  obtain ⟨e,he,hA⟩:= FiniteDeformation.finite_lift A B h0 himp
  rw [show A=inversePrimary own x y z from rfl,eval_inversePrimary] at hA
  refine ⟨e,he,(PartialTangent.at_iff_surjective _ _ _ _).mpr ?_⟩
  simpa only [Matrix.transpose_transpose] using
    FiniteDeformation.transpose_surjective _ hA
end Lift
end ResearchVerification.Friedland.RectH2.DenseInverseLift
end
section
namespace ResearchVerification.Friedland.RectH2.DenseSupportMoments
open Matrix WeightedMoments ActualPathBlocks
open scoped BigOperators
section Factors
variable {G:Type} [Fintype G] [DecidableEq G]
def support (a:G→ℕ):Matrix G (Output a) ℂ :=
  fun g n => if n.1=g then 1 else 0
def firstIndex (a:G→ℕ) (i:Input a):Output a:= ⟨i.1,0⟩
noncomputable def factor (a:G→ℕ):Matrix (Output a) (Input a) ℂ :=
  selector (high a)-selector (firstIndex a)
noncomputable def leftInverse (a:G→ℕ):Matrix (Input a) (Output a) ℂ :=
  (selector (high a)).transpose
omit [Fintype G] [DecidableEq G] in
theorem first_ne_high (a:G→ℕ) (i j:Input a) :
    firstIndex a i≠high a j:= by
  intro h
  have he:= congrArg (fun n:Output a => n.2.val) h
  change 0=j.2.val+1 at he
  omega
theorem factor_annihilator (a:G→ℕ) :
    support a*factor a=0:= by
  rw [factor,Matrix.mul_sub]
  ext g i
  rw [Matrix.sub_apply,right_select,right_select]
  change (if i.1=g then (1:ℂ) else 0)-
    (if i.1=g then 1 else 0)=0
  exact sub_self _
theorem factor_left_inverse (a:G→ℕ) :
    leftInverse a*factor a=1:= by
  rw [factor,Matrix.mul_sub]
  ext i j
  rw [Matrix.sub_apply,right_select,right_select,Matrix.one_apply]
  change (if high a j=high a i then (1:ℂ) else 0)-
    (if firstIndex a j=high a i then 1 else 0)=if i=j then 1 else 0
  rw [if_neg (first_ne_high a j i),sub_zero]
  by_cases hij:i=j
  · subst j
    simp
  · have hn:high a j≠high a i:= fun he => hij ((high_injective a he).symm)
    rw [if_neg hn,if_neg hij]
end Factors
section Moments
variable {G:Type} [Fintype G] [DecidableEq G]
theorem weighted_action (a:G→ℕ) (w v:Output a→ℂ) (g:G) :
    ((support a*diagonal w).mulVec v) g=
      ∑ j:Fin (a g+1),w ⟨g,j⟩*v ⟨g,j⟩:= by
  change (∑ n:Output a,(support a*diagonal w) g n*v n)=_
  simp only [Matrix.mul_diagonal,Fintype.sum_sigma,support]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    apply Finset.sum_eq_zero
    intro j _
    simp [hne]
  · simp
theorem plain_action (a:G→ℕ) (v:Output a→ℂ) (g:G) :
    (support a).mulVec v g=∑ j:Fin (a g+1),v ⟨g,j⟩:= by
  have h:= weighted_action a (fun _ => (1:ℂ)) v g
  rw [Matrix.diagonal_one,Matrix.mul_one] at h
  simpa only [one_mul] using h
theorem three_moments_zero (a:G→ℕ) (x:Output a→ℂ)
    (ha:∀ g,a g≤2) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (v:Output a→ℂ)
    (h0:(support a).mulVec v=0)
    (h1:(support a*diagonal x).mulVec v=0)
    (h2:(support a*diagonal (fun n => (x n)⁻¹)).mulVec v=0) :
    v=0:= by
  funext n
  obtain ⟨g,j⟩:= n
  have hA:(∑ i:Fin (a g+1),v ⟨g,i⟩)=0 :=
    (plain_action a v g).symm.trans (congrFun h0 g)
  have hB:(∑ i:Fin (a g+1),x ⟨g,i⟩*v ⟨g,i⟩)=0 :=
    (weighted_action a x v g).symm.trans (congrFun h1 g)
  have hC:(∑ i:Fin (a g+1),(x ⟨g,i⟩)⁻¹*v ⟨g,i⟩)=0 :=
    (weighted_action a (fun n => (x n)⁻¹) v g).symm.trans (congrFun h2 g)
  let f:Fin (a g+1)→ℂ:= fun i => x ⟨g,i⟩
  let w:Fin (a g+1)→ℂ:= fun i => (x ⟨g,i⟩)⁻¹*v ⟨g,i⟩
  have hf:Function.Injective f:= by
    intro i k he
    have he':= hx he
    exact Fin.ext (congrArg (fun n:Output a => n.2.val) he')
  have hp (i:Fin (a g+1)) :
      (∑ k:Fin (a g+1),w k*f k^i.val)=0:= by
    have hi:i.val=0 ∨ i.val=1 ∨ i.val=2:= by
      have hh:= i.isLt
      have hsmall:= ha g
      omega
    rcases hi with hi|hi|hi
    · simpa only [hi,pow_zero,mul_one,w] using hC
    · rw [hi]
      calc
        _ = ∑ k:Fin (a g+1),v ⟨g,k⟩:= by
          apply Finset.sum_congr rfl
          intro k _
          change (x ⟨g,k⟩)⁻¹*v ⟨g,k⟩*x ⟨g,k⟩^1=_
          calc
            _ = ((x ⟨g,k⟩)⁻¹*x ⟨g,k⟩)*v ⟨g,k⟩:= by ring
            _ = _:= by rw [inv_mul_cancel₀ (hn ⟨g,k⟩),one_mul]
        _ = 0:= hA
    · rw [hi]
      calc
        _ = ∑ k:Fin (a g+1),x ⟨g,k⟩*v ⟨g,k⟩:= by
          apply Finset.sum_congr rfl
          intro k _
          change (x ⟨g,k⟩)⁻¹*v ⟨g,k⟩*x ⟨g,k⟩^2=_
          calc
            _ = ((x ⟨g,k⟩)⁻¹*x ⟨g,k⟩)*(x ⟨g,k⟩*v ⟨g,k⟩):= by ring
            _ = _:= by rw [inv_mul_cancel₀ (hn ⟨g,k⟩),one_mul]
        _ = 0:= hB
  have hw:= Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hp
  have hz:= congrFun hw j
  change (x ⟨g,j⟩)⁻¹*v ⟨g,j⟩=0 at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (hn ⟨g,j⟩))
theorem three_moments_columns {W:Type}
    (a:G→ℕ) (x:Output a→ℂ)
    (ha:∀ g,a g≤2) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (M:Matrix (Output a) W ℂ)
    (h0:support a*M=0)
    (h1:support a*diagonal x*M=0)
    (h2:support a*diagonal (fun n => (x n)⁻¹)*M=0):M=0:= by
  ext n j
  let v:Output a→ℂ:= fun i => M i j
  have hv0:(support a).mulVec v=0:= by
    funext g
    exact congrFun (congrFun h0 g) j
  have hv1:(support a*diagonal x).mulVec v=0:= by
    funext g
    exact congrFun (congrFun h1 g) j
  have hv2:(support a*diagonal (fun i => (x i)⁻¹)).mulVec v=0:= by
    funext g
    exact congrFun (congrFun h2 g) j
  exact congrFun (three_moments_zero a x ha hx hn v hv0 hv1 hv2) n
end Moments
section Cross
variable {G H:Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
theorem reciprocal_cross_kill (a:G→ℕ) (b:H→ℕ)
    (x:Output a→ℂ) (y:Output b→ℂ)
    (ha:∀ g,a g≤2) (hb:∀ h,b h≤2)
    (hx:Function.Injective x) (hy:Function.Injective y)
    (hnx:∀ n,x n≠0) (hny:∀ o,y o≠0)
    (M:Matrix (Output a) (Output b) ℂ)
    (hL0:support a*M=0) (hR0:M*(support b).transpose=0)
    (hL1:support a*diagonal x*M=0)
    (hR1:M*diagonal y*(support b).transpose=0)
    (hc:(support a*diagonal (fun n => (x n)⁻¹))*M*
      (diagonal (fun o => (y o)⁻¹)*(support b).transpose)=0):M=0:= by
  let B:= diagonal (fun o => (y o)⁻¹)*(support b).transpose
  have h0:support a*(M*B)=0:= by rw [← Matrix.mul_assoc,hL0,Matrix.zero_mul]
  have h1:support a*diagonal x*(M*B)=0:= by
    rw [← Matrix.mul_assoc,hL1,Matrix.zero_mul]
  have h2:support a*diagonal (fun n => (x n)⁻¹)*(M*B)=0:= by
    rw [← Matrix.mul_assoc]
    exact hc
  have hMB:= three_moments_columns a x ha hx hnx (M*B) h0 h1 h2
  have hMt:M.transpose=0:= by
    apply three_moments_columns b y hb hy hny
    · simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using
        congrArg (fun A:Matrix (Output a) H ℂ => A.transpose) hR0
    · simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose,
        Matrix.transpose_zero,← Matrix.mul_assoc] using
        congrArg (fun A:Matrix (Output a) H ℂ => A.transpose) hR1
    · simpa only [B,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose,
        Matrix.transpose_zero] using
        congrArg (fun A:Matrix (Output a) H ℂ => A.transpose) hMB
  simpa only [Matrix.transpose_transpose,Matrix.transpose_zero] using
    congrArg (fun A:Matrix (Output b) (Output a) ℂ => A.transpose) hMt
end Cross
end ResearchVerification.Friedland.RectH2.DenseSupportMoments
end
section
namespace ResearchVerification.Friedland.RectH2.LocalPathWitness
open Matrix Module WeightedMoments PartialTangent ChartFactorBases
  ConormalElimination ConormalFiniteLift
open scoped BigOperators
section Chart
variable {G H J:Type} [Fintype G] [Fintype H] [Fintype J]
  [DecidableEq G] [DecidableEq H]
theorem spans_of_joint_path_chart (s:G→ℕ) (t:H→ℕ)
    (e:PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (own:Index s 1→Bool)
    (hown:∀ o:PolynomialRightChart.Nodes t,own (e (.inl o))=true)
    (hcap:∀ g h,s g-t h≤3*t h+1)
    (hdim:finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t)) :
    Spans (I:=Fin 3) (J:=Output s ⊕ Input s) (K:=Output t ⊕ Input t) own:= by
  classical
  obtain ⟨p,hp,z,hzi,hzn,hze,a,W,hW,_,hsep⟩ :=
    ResidualFactorization.exists_residual_elimination_chart s t e hcap hdim
  let x:Index s 1→ℂ:= z ∘ e.symm
  let beta:= PolynomialRightChart.weight t p
  let y:= PolynomialRightChart.node t p
  let d:PolynomialRightChart.Nodes t→Index s 1:= fun o => e (.inl o)
  let P:= projection s 1 W
  let Q:= columns t 0 y beta
  have hx:Function.Injective x:= hzi.comp e.symm.injective
  have hn:∀ n,x n≠0:= fun n => hzn (e.symm n)
  have hxy:x ∘ d=y:= by
    funext o
    simpa only [x,d,Function.comp_apply,Equiv.symm_apply_apply,y] using hze o
  obtain ⟨Y,L,hPY,hLY⟩ :=
    left_factors s x (LeftRankOpen.leftAlpha s e a) W hW
  obtain ⟨Z,R,hZQ,hZR⟩:= right_factors t y beta
    (RegularRightChart.canonicalInverse t p)
    (RegularRightChart.canonical_left_inverse t p hp)
  let zfull:Index s 1→(Output t ⊕ Input t)→ℂ :=
    fun n k => (e.symm n).elim (fun o => Z k o) (fun _ => 0)
  have hZ:rightFactors d zfull=Z:= by
    ext k o
    simp only [rightFactors,Matrix.of_apply,zfull,d,Equiv.symm_apply_apply,Sum.elim_inl]
  have hP:P*leftFactors Y=0:= hPY
  have hQ:rightFactors d zfull*Q=0:= by rw [hZ]; exact hZQ
  have hL:L*leftFactors Y=1:= hLY
  have hR:rightFactors d zfull*R=1:= by rw [hZ]; exact hZR
  have hkill:∀ M:Matrix (Index s 1) (PolynomialRightChart.Nodes t) ℂ,
      P*M=0→M*Q=0→P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0 →
      P*LaurentProjection.laurentWeight x (x ∘ d) M*Q=0 →
      (∀ o,M (d o) o=0)→M=0:= by
    intro M h0 h1 h2 h3 h4 h5
    rw [hxy] at h3 h4
    obtain ⟨hLeft,hRight⟩:= moment_to_stacks s t x y beta W M h0 h2 h1 h3
    exact hsep M hLeft hRight h4 h5
  obtain ⟨eps,_,hspan⟩:= exists_actual_tangent P Q own d hown x hx hn
    Y zfull hP hQ L R hL hR hkill
  exact ⟨_,Y,zfull,hspan⟩
end Chart
section Reindex
variable {I J K J' K' N:Type} [Fintype N]
theorem reindex_axes (eJ:J' ≃ J) (eK:K' ≃ K) (own:N→Bool)
    (h:Spans (I:=I) (J:=J) (K:=K) own) :
    Spans (I:=I) (J:=J') (K:=K') own:= by
  obtain ⟨x,y,z,hs⟩:= h
  refine ⟨x,fun n j => y n (eJ j),fun n k => z n (eK k),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩:= hs (fun i j k => T i (eJ.symm j) (eK.symm k))
  refine ⟨u,fun n j => v n (eJ j),fun n k => w n (eK k),?_⟩
  intro i j k
  simpa only [Equiv.symm_apply_apply] using ht i (eJ j) (eK k)
end Reindex
section Local
variable {G H:Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
theorem witness_of_paths (s:G→ℕ) (t:H→ℕ)
    (b T q p:ℕ) (hpq:p≤q)
    (hq:Fintype.card (Index s 1)=q)
    (hp:Fintype.card (Index t 0)=p)
    (hb:Fintype.card (Output s ⊕ Input s)=b)
    (hT:Fintype.card (Output t ⊕ Input t)=T)
    (hcap:∀ g h,s g-t h≤3*t h+1)
    (hbudget:(∑ g:G, ∑ h:H, (s g - t h)) ≤ p) :
    Witness b T q p:= by
  classical
  have hd:finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t):= by
    change finrank ℂ (LinearMap.ker (GroupedPathKernel.pairedLin s t))≤
      Fintype.card (Index t 0)
    rw [GroupedPathKernel.grouped_kernel_dimension,hp]
    exact hbudget
  have hc:Fintype.card (PolynomialRightChart.Nodes t ⊕ Fin (q-p)) =
      Fintype.card (Index s 1):= by
    change Fintype.card (Index t 0 ⊕ Fin (q-p))=Fintype.card (Index s 1)
    rw [Fintype.card_sum,Fintype.card_fin,hp,hq]
    omega
  let e:PolynomialRightChart.Nodes t ⊕ Fin (q-p) ≃ Index s 1 :=
    Fintype.equivOfCardEq hc
  let own:Index s 1→Bool :=
    (leftOwner (R:=PolynomialRightChart.Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hown (o:PolynomialRightChart.Nodes t):own (e (.inl o))=true:= by
    simp [own,leftOwner]
  have hs:= spans_of_joint_path_chart s t e own hown hcap hd
  let ep:Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p) = Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp])
  let eR:Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels:own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)):= by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hr:= reindex_labels eR own hs
  rw [hlabels] at hr
  let eJ:Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb])
  let eK:Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT])
  exact reindex_axes eJ eK _ hr
end Local
end ResearchVerification.Friedland.RectH2.LocalPathWitness
end
section
namespace ResearchVerification.Friedland.RectH2.NarrowStrip
open scoped Nat
open LocalParameters
theorem rank_budget (b c:ℕ) :
    3*b*c ≤ (b+c+1)*expected b c:= by
  rw [expected_eq]
  exact (ceilDiv_le_iff_le_mul (by omega:0 < b+c+1)).mp le_rfl
theorem adjacent_rank_upper (b:ℕ) :
    expected b (b+1) ≤ (3*b+1)/2:= by
  rw [expected_eq]
  apply (ceilDiv_le_iff_le_mul (by omega:0 < b+(b+1)+1)).mpr
  have h:3*b ≤ 2*((3*b+1)/2):= by omega
  calc
    3*b*(b+1) ≤ (2*((3*b+1)/2))*(b+1):= Nat.mul_le_mul_right _ h
    _ = (b+(b+1)+1)*((3*b+1)/2):= by ring
theorem width_gap_le (b c r:ℕ)
    (hs:2 ≤ c-b) (hc:c < 2*(b-1))
    (hr:3*b*c ≤ (b+c+1)*r) :
    c-b ≤ 2*r-3*b:= by
  let s:= c-b
  have hs₂:2 ≤ s:= hs
  have hcs:c=b+s:= by dsimp [s]; omega
  have hbs:s+1 < b:= by omega
  change s ≤ 2*r-3*b
  by_contra! hbad
  have hl:(2:ℤ)*(r:ℤ) ≤ 3*(b:ℤ)+s-1:= by omega
  have hcz:(c:ℤ)=(b:ℤ)+s:= by exact_mod_cast hcs
  have hrz:3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*r:= by exact_mod_cast hr
  have hden:0 ≤ 2*(b:ℤ)+s+1:= by positivity
  have hu:= mul_le_mul_of_nonneg_right hl hden
  have hsp:0 < (s:ℤ)-1:= by omega
  have hbp:0 < (b:ℤ)-s-1:= by omega
  have hgap:= mul_pos hsp hbp
  rw [hcz] at hrz
  nlinarith [hu,hgap]
theorem not_adjacent {b c:ℕ} (hb:5 ≤ b) (hbc:b < c)
    (hl:26*b < 15*expected b c):2 ≤ c-b:= by
  by_contra! h
  have he:c=b+1:= by omega
  rw [he] at hl
  have H:= adjacent_rank_upper b
  omega
theorem split (b c:ℕ) (hb:5 ≤ b) (hbc:b < c)
    (hc:c < 2*(b-1))
    (hl:26*b < 15*expected b c) (hupp:4*expected b c < 7*b) :
    let r:= expected b c
    ∃ T₁ T₂ p₁ p₂:ℕ,
      T₁+T₂=c ∧ p₁+p₂=r ∧
      T₁=b+1 ∧ T₂=c-b-1 ∧ p₁=b+(2*b-r) ∧ p₂=2*r-3*b ∧
      slack b T₁ r p₁=0 ∧
      slack b T₂ r p₂=(r:ℤ)*((b:ℤ)+c+1)-3*(b:ℤ)*c ∧
      NarrowChart b T₁ r p₁ ∧ NarrowChart b T₂ r p₂:= by
  let r:= expected b c
  let s:= c-b
  let u:= 2*b-r
  let K:= 2*r-3*b
  let T₁:= b+1
  let T₂:= s-1
  let p₁:= b+u
  let p₂:= K
  have hl':26*b < 15*r:= hl
  have hu':4*r < 7*b:= hupp
  have hr:3*b*c ≤ (b+c+1)*r:= rank_budget b c
  have hs:2 ≤ s:= not_adjacent hb hbc hl
  have hk:s ≤ K:= width_gap_le b c r hs hc hr
  have hcs:b+s=c:= by dsimp [s]; omega
  have hu:u+r=2*b:= by dsimp [u]; omega
  have hu₂:2 ≤ u:= by dsimp [u]; omega
  have hK:K+3*b=2*r:= by dsimp [K]; omega
  have hT:T₁+T₂=c:= by dsimp [T₁,T₂]; omega
  have hp:p₁+p₂=r:= by dsimp [p₁,p₂]; omega
  have hT1:0 < T₁:= by dsimp [T₁]; omega
  have hT2:0 < T₂:= by dsimp [T₂]; omega
  have hp1:T₁ < p₁:= by dsimp [T₁,p₁]; omega
  have hp2:T₂ < p₂:= by dsimp [T₂,p₂]; omega
  have hzu:(u:ℤ)=2*(b:ℤ)-r:= by omega
  have hslack1:slack b T₁ r p₁=0:= by
    unfold slack
    dsimp [T₁,p₁]
    rw [hzu]
    ring
  have hTz:(T₁:ℤ)+T₂=c:= by exact_mod_cast hT
  have hpz:(p₁:ℤ)+p₂=r:= by exact_mod_cast hp
  have hsum:slack b T₁ r p₁+slack b T₂ r p₂ =
      (r:ℤ)*((b:ℤ)+c+1)-3*(b:ℤ)*c:= by
    unfold slack
    calc
      _ = ((r:ℤ)-3*(b:ℤ))*((T₁:ℤ)+T₂)+
          ((p₁:ℤ)+p₂)*((b:ℤ)+1):= by ring
      _ = _:= by rw [hTz,hpz]; ring
  have hslack2:slack b T₂ r p₂ =
      (r:ℤ)*((b:ℤ)+c+1)-3*(b:ℤ)*c:= by
    rw [hslack1,zero_add] at hsum
    exact hsum
  have hrz:3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*r:= by exact_mod_cast hr
  have hS2:0 ≤ slack b T₂ r p₂:= by
    rw [hslack2]
    nlinarith only [hrz]
  have hchart (T p:ℕ) (ht:0 < T) (hpgt:T < p) (hple:p ≤ r)
      (hS:0 ≤ slack b T r p)
      (hfree:7*b-4*r ≤ r-p):NarrowChart b T r p:= by
    refine ⟨ht,hpgt,hple,hS,?_,?_,?_,?_,?_,?_,?_⟩
    · change 0 < 2*(b:ℤ)-(r:ℤ)
      omega
    · change 2*(b:ℤ)-(r:ℤ) < (r:ℤ)-b
      omega
    · change 2*(b:ℤ)-(r:ℤ) < ((r:ℤ)-b)-(2*(b:ℤ)-r)
      omega
    · change 0 < (((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r)
      omega
    · change 0 < (2*(b:ℤ)-r)-((((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r))
      omega
    · change 3*((2*(b:ℤ)-r)-((((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r))) ≤
        (((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r)
      omega
    · change (2*(b:ℤ)-r)-((((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r)) ≤ (r:ℤ)-p
      omega
  have hf1:7*b-4*r ≤ r-p₁:= by dsimp [p₁]; omega
  have hf2:7*b-4*r ≤ r-p₂:= by dsimp [p₂]; omega
  refine ⟨T₁,T₂,p₁,p₂,hT,hp,rfl,rfl,rfl,rfl,hslack1,hslack2,?_,?_⟩
  · exact hchart T₁ p₁ hT1 hp1 (by omega) (by simp only [hslack1, le_refl]) hf1
  · exact hchart T₂ p₂ hT2 hp2 (by omega) hS2 hf2
end ResearchVerification.Friedland.RectH2.NarrowStrip
end
section
namespace ResearchVerification.Friedland.RectH2.SupportedGluing
open scoped BigOperators
open MvPolynomial PartialTangent
variable {I J C D R S:Type}
section Common
variable [Fintype I] [Fintype J] [Fintype C] [Fintype D] [Fintype R] [Fintype S]
theorem common_factors
    (hl:Spans (I:=I) (J:=J) (K:=C) (leftOwner (R:=R) (S:=S)))
    (hr:Spans (I:=I) (J:=J) (K:=D) (rightOwner (R:=R) (S:=S))) :
    ∃ x:(R ⊕ S)→I→ℂ, ∃ y:(R ⊕ S)→J→ℂ,
      ∃ z₁:(R ⊕ S)→C→ℂ, ∃ z₂:(R ⊕ S)→D→ℂ,
        At leftOwner x y z₁ ∧ At rightOwner x y z₂:= by
  classical
  let P:= Col I J (C ⊕ D) (R ⊕ S)
  let xp (t:R ⊕ S) (i:I):MvPolynomial P ℂ:= X (t,.inl i)
  let yp (t:R ⊕ S) (j:J):MvPolynomial P ℂ:= X (t,.inr (.inl j))
  let zp₁ (t:R ⊕ S) (k:C):MvPolynomial P ℂ :=
    X (t,.inr (.inr (.inl k)))
  let zp₂ (t:R ⊕ S) (k:D):MvPolynomial P ℂ :=
    X (t,.inr (.inr (.inr k)))
  let M₁:= matrix leftOwner xp yp zp₁
  let M₂:= matrix rightOwner xp yp zp₂
  have h₁:∃ p:P→ℂ, Function.Surjective (M₁.map (eval p)).mulVec:= by
    obtain ⟨x,y,z,h⟩:= hl
    let p:P→ℂ:= pack x y (fun t => Sum.elim (z t) (fun _ => 0))
    have hx:(fun t i => eval p (xp t i))=x:= by
      funext t i
      simp [xp,p,pack]
    have hy:(fun t j => eval p (yp t j))=y:= by
      funext t j
      simp [yp,p,pack]
    have hz:(fun t k => eval p (zp₁ t k))=z:= by
      funext t k
      simp [zp₁,p,pack]
    refine ⟨p,?_⟩
    change Function.Surjective ((matrix leftOwner xp yp zp₁).map (eval p)).mulVec
    rw [eval_matrix,hx,hy,hz]
    exact (at_iff_surjective leftOwner x y z).mp h
  have h₂:∃ p:P→ℂ, Function.Surjective (M₂.map (eval p)).mulVec:= by
    obtain ⟨x,y,z,h⟩:= hr
    let p:P→ℂ:= pack x y (fun t => Sum.elim (fun _ => 0) (z t))
    have hx:(fun t i => eval p (xp t i))=x:= by
      funext t i
      simp [xp,p,pack]
    have hy:(fun t j => eval p (yp t j))=y:= by
      funext t j
      simp [yp,p,pack]
    have hz:(fun t k => eval p (zp₂ t k))=z:= by
      funext t k
      simp [zp₂,p,pack]
    refine ⟨p,?_⟩
    change Function.Surjective ((matrix rightOwner xp yp zp₂).map (eval p)).mulVec
    rw [eval_matrix,hx,hy,hz]
    exact (at_iff_surjective rightOwner x y z).mp h
  obtain ⟨p,hleft,hright⟩:= CommonBorderGlue.common_specialization M₁ M₂ h₁ h₂
  change Function.Surjective ((matrix leftOwner xp yp zp₁).map (eval p)).mulVec at hleft
  change Function.Surjective ((matrix rightOwner xp yp zp₂).map (eval p)).mulVec at hright
  rw [eval_matrix] at hleft hright
  exact ⟨fun t i => eval p (xp t i),fun t j => eval p (yp t j),
    fun t k => eval p (zp₁ t k),fun t k => eval p (zp₂ t k),
    (at_iff_surjective _ _ _ _).mpr hleft,(at_iff_surjective _ _ _ _).mpr hright⟩
end Common
section Linear
variable [Fintype R] [Fintype S]
theorem glue_at (x:(R ⊕ S)→I→ℂ) (y:(R ⊕ S)→J→ℂ)
    (z₁:(R ⊕ S)→C→ℂ) (z₂:(R ⊕ S)→D→ℂ)
    (hl:At leftOwner x y z₁) (hr:At rightOwner x y z₂) :
    ActualSpan I J (C ⊕ D) (R ⊕ S):= by
  let z (t:R ⊕ S) (k:C ⊕ D):ℂ :=
    match t,k with
    | .inl s,.inl l => z₁ (.inl s) l
    | .inr s,.inr l => z₂ (.inr s) l
    | _,_ => 0
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨u₁,v₁,w₁,h₁⟩:= hl (fun i j k => T i j (.inl k))
  obtain ⟨u₂,v₂,w₂,h₂⟩:= hr (fun i j k => T i j (.inr k))
  let u:(R ⊕ S)→I→ℂ:= Sum.elim (fun t => u₁ (.inl t)) (fun t => u₂ (.inr t))
  let v:(R ⊕ S)→J→ℂ:= Sum.elim (fun t => v₁ (.inl t)) (fun t => v₂ (.inr t))
  let w (t:R ⊕ S):C ⊕ D→ℂ:= Sum.elim (w₁ t) (w₂ t)
  refine ⟨u,v,w,?_⟩
  intro i j k
  rcases k with k | k
  · simpa [Fintype.sum_sum_type,leftOwner,u,v,w,z] using h₁ i j k
  · simpa [Fintype.sum_sum_type,rightOwner,u,v,w,z] using h₂ i j k
end Linear
theorem two_blocks {b T₁ T₂ p₁ p₂:ℕ}
    (hl:Witness b T₁ (p₁+p₂) p₁)
    (hr:Witness b T₂ (p₁+p₂) p₂) :
    ComplexWitness b (T₁+T₂) (p₁+p₂):= by
  have hsub₁:p₁+p₂-p₁=p₂:= by omega
  have hsub₂:p₁+p₂-p₂=p₁:= by omega
  unfold Witness at hl hr
  rw [hsub₁] at hl
  rw [hsub₂] at hr
  have hright:= reindex_labels (Equiv.sumComm (Fin p₁) (Fin p₂))
    (leftOwner (R:=Fin p₂) (S:=Fin p₁)) hr
  have he:(leftOwner (R:=Fin p₂) (S:=Fin p₁)) ∘
      Equiv.sumComm (Fin p₁) (Fin p₂)=rightOwner:= by
    funext t
    rcases t with t | t <;> rfl
  rw [he] at hright
  obtain ⟨x,y,z₁,z₂,h₁,h₂⟩:= common_factors hl hright
  obtain ⟨X,Y,Z,h⟩:= glue_at x y z₁ z₂ h₁ h₂
  let eR:Fin (p₁+p₂) ≃ Fin p₁ ⊕ Fin p₂:= finSumFinEquiv.symm
  let eK:Fin (T₁+T₂) ≃ Fin T₁ ⊕ Fin T₂:= finSumFinEquiv.symm
  refine ⟨X ∘ eR,Y ∘ eR,fun t k => Z (eR t) (eK k),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩:= h (fun i j k => T i j (eK.symm k))
  refine ⟨u ∘ eR,v ∘ eR,fun t k => w (eR t) (eK k),?_⟩
  intro i j k
  have H:= ht i j (eK k)
  simp only [Equiv.symm_apply_apply] at H
  exact H.trans (eR.sum_comp (fun t => u t i*(Y t j*Z t (eK k))+
    X t i*(v t j*Z t (eK k))+X t i*(Y t j*w t (eK k)))).symm
end ResearchVerification.Friedland.RectH2.SupportedGluing
end
section
namespace ResearchVerification.Friedland.RectH2.AdjacentPlane
open scoped BigOperators Nat
theorem adjacent_rank (b:ℕ) :
    expected b (b+1) = (3*b+1)/2:= by
  apply le_antisymm (NarrowStrip.adjacent_rank_upper b)
  have hr:= NarrowStrip.rank_budget b (b+1)
  have hr':(3*b)*(b+1) ≤ (2*expected b (b+1))*(b+1):= by
    calc
      _ ≤ (b+(b+1)+1)*expected b (b+1):= hr
      _ = _:= by ring
  have h:3*b ≤ 2*expected b (b+1):= by
    by_contra! hbad
    have hs:= mul_lt_mul_of_pos_right hbad (by omega:0 < b+1)
    exact (not_le_of_gt hs) hr'
  omega
theorem plane_diagonal (a:ℕ) :
    ActualSpan (Fin a) (Fin 2) (Fin a) (Fin a):= by
  classical
  let X:Fin a→Fin a→ℂ:= fun t i => if t=i then 1 else 0
  let Y:Fin a→Fin 2→ℂ:= fun t j =>
    if j=0 then 1 else (t.val:ℂ)
  refine ⟨X,Y,X,?_⟩
  intro T
  let u:Fin a→Fin a→ℂ:= fun t i =>
    if t=i then 0 else
      (T i 1 t-(i.val:ℂ)*T i 0 t)/((t.val:ℂ)-(i.val:ℂ))
  let v:Fin a→Fin 2→ℂ:= fun t j => T t j t
  let w:Fin a→Fin a→ℂ:= fun t k =>
    if t=k then 0 else T t 0 k-u k t
  refine ⟨u,v,w,?_⟩
  intro i j k
  have hfirst:(∑ t:Fin a,u t i*(Y t j*X t k)) =
      u k i*Y k j:= by
    rw [Finset.sum_eq_single k]
    · simp [X]
    · intro t _ ht
      simp [X,ht]
    · simp
  have hsecond:(∑ t:Fin a,X t i*(v t j*X t k)) =
      v i j*X i k:= by
    rw [Finset.sum_eq_single i]
    · simp [X]
    · intro t _ ht
      simp [X,ht]
    · simp
  have hthird:(∑ t:Fin a,X t i*(Y t j*w t k)) =
      Y i j*w i k:= by
    rw [Finset.sum_eq_single i]
    · simp [X]
    · intro t _ ht
      simp [X,ht]
    · simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hfirst,hsecond,hthird]
  by_cases hik:i=k
  · subst k
    simp [u,v,w,X]
  · have hki:k≠i:= Ne.symm hik
    have hst:(k.val:ℂ)≠(i.val:ℂ):= by
      intro he
      have hn:k.val=i.val:= by exact_mod_cast he
      exact hki (Fin.ext hn)
    have hc:((k.val:ℂ)-(i.val:ℂ))*u k i =
        T i 1 k-(i.val:ℂ)*T i 0 k:= by
      dsimp only [u]
      rw [if_neg hki]
      field_simp [sub_ne_zero.mpr hst]
    have hX:X i k=0:= if_neg hik
    have hw:w i k=T i 0 k-u k i:= if_neg hik
    rw [hX,mul_zero,add_zero,hw]
    fin_cases j
    · change T i 0 k=u k i*1+1*(T i 0 k-u k i)
      ring
    · change T i 1 k=u k i*(k.val:ℂ)+(i.val:ℂ)*(T i 0 k-u k i)
      calc
        T i 1 k=(T i 1 k-(i.val:ℂ)*T i 0 k)+(i.val:ℂ)*T i 0 k:= by ring
        _ = _:= by
          rw [← hc]
          ring
end ResearchVerification.Friedland.RectH2.AdjacentPlane
end
section
namespace ResearchVerification.Friedland.RectH2.AdjacentCross
open scoped BigOperators
open Matrix MvPolynomial
abbrev CrossCol (J K R S:Type):= (R × K) ⊕ (S × J)
def crossMatrix {A:Type} [CommRing A] {I J K R S:Type}
    [DecidableEq J] [DecidableEq K]
    (x:R→I→A) (y:R→J→A)
    (x':S→I→A) (z:S→K→A) :
    Matrix (I × J × K) (CrossCol J K R S) A :=
  fun q c => match c with
    | .inl (t,k) => if k=q.2.2 then x t q.1*y t q.2.1 else 0
    | .inr (t,j) => if j=q.2.1 then x' t q.1*z t q.2.2 else 0
def CrossSpan (I J K R S:Type) [Fintype R] [Fintype S]
    [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]:Prop :=
  ∃ x:R→I→ℂ, ∃ y:R→J→ℂ,
    ∃ x':S→I→ℂ, ∃ z:S→K→ℂ,
      Function.Surjective (crossMatrix x y x' z).mulVec
theorem eval_cross {I J K R S P:Type}
    [DecidableEq J] [DecidableEq K]
    (x:R→I→MvPolynomial P ℂ) (y:R→J→MvPolynomial P ℂ)
    (x':S→I→MvPolynomial P ℂ) (z:S→K→MvPolynomial P ℂ)
    (p:P→ℂ) :
    (crossMatrix x y x' z).map (eval p)=
      crossMatrix (fun t i => eval p (x t i)) (fun t j => eval p (y t j))
        (fun t i => eval p (x' t i)) (fun t k => eval p (z t k)):= by
  ext q c
  rcases c with ⟨t,k⟩|⟨t,j⟩
  · by_cases hk:k=q.2.2 <;> simp [crossMatrix,hk]
  · by_cases hj:j=q.2.1 <;> simp [crossMatrix,hj]
theorem plane_cross_three :
    CrossSpan (Fin 3) (Fin 2) (Fin 2) (Fin 3) (Fin 3):= by
  classical
  let x:Fin 3→Fin 3→ℂ:= fun t i => if t=i then 1 else 0
  let y:Fin 3→Fin 2→ℂ:= fun t j => if j=0 then 1 else (t.val:ℂ)
  let x':Fin 3→Fin 3→ℂ :=
    ![![1,1,0],![0,1,1],![1,0,1]]
  refine ⟨x,y,x',y,?_⟩
  have hi:Function.Injective (crossMatrix x y x' y).transpose.mulVec:= by
    apply FiniteDeformation.injective_of_zero
    intro F hf
    have hl (t:Fin 3) (k:Fin 2) :=
      congrFun hf (.inl (t,k):CrossCol (Fin 2) (Fin 2) (Fin 3) (Fin 3))
    have hr (t:Fin 3) (j:Fin 2) :=
      congrFun hf (.inr (t,j):CrossCol (Fin 2) (Fin 2) (Fin 3) (Fin 3))
    have h0:= hl 0 0
    have h1:= hl 0 1
    have h2:= hl 1 0
    have h3:= hl 1 1
    have h4:= hl 2 0
    have h5:= hl 2 1
    have h6:= hr 0 0
    have h7:= hr 0 1
    have h8:= hr 1 0
    have h9:= hr 1 1
    have h10:= hr 2 0
    have h11:= hr 2 1
    norm_num [Matrix.mulVec,dotProduct,Matrix.transpose_apply,crossMatrix,
      Fintype.sum_prod_type,Fin.sum_univ_succ,x,y,x'] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have hn12:(1:Fin 3)≠2:= by decide
    have hn20:(2:Fin 3)≠0:= by decide
    have hn21:(2:Fin 3)≠1:= by decide
    simp only [hn12,hn20,hn21,if_false,zero_add,add_zero] at h2 h3 h4 h5
    have v101:vecCons (1:ℂ) (vecCons 0 (fun _:Fin 1 => 1)) (2:Fin 3)=1:= by rfl
    have v110:vecCons (1:ℂ) (vecCons 1 (fun _:Fin 1 => 0)) (2:Fin 3)=0:= by rfl
    have v011:vecCons (0:ℂ) (vecCons 1 (fun _:Fin 1 => 1)) (2:Fin 3)=1:= by rfl
    simp only [v101,v110,v011,one_mul,zero_mul,zero_add,add_zero] at h10 h11
    have z000:F (0,0,0)=0:= by linear_combination h0
    have z001:F (0,0,1)=0:= by linear_combination h1
    have z010:F (0,1,0)=0:= by linear_combination -h0-h2+h6+h7
    have z011:F (0,1,1)=0:= by
      linear_combination (1/4:ℂ)*h0-(1/2:ℂ)*h1+(1/2:ℂ)*h2-
        (1/4:ℂ)*h4-(1/2:ℂ)*h5-(1/2:ℂ)*h6-(1/2:ℂ)*h7+
        (1/4:ℂ)*h10+(1/2:ℂ)*h11
    have z100:F (1,0,0)=0:= by linear_combination -h0+h6
    have z101:F (1,0,1)=0:= by
      linear_combination h0+2*h2+2*h3+h4+h5-h6-h8-2*h9
    have z110:F (1,1,0)=0:= by linear_combination h0+h2-h6
    have z111:F (1,1,1)=0:= by
      linear_combination -h0-2*h2-h3-h4-h5+h6+h8+2*h9
    have z200:F (2,0,0)=0:= by
      linear_combination h0+2*h1-4*h2-4*h3-2*h4-2*h5+4*h8+4*h9-h10
    have z201:F (2,0,1)=0:= by
      linear_combination -h0-2*h1+2*h2+2*h3+h4+h5-2*h8-2*h9+h10
    have z210:F (2,1,0)=0:= by
      linear_combination -(1/2:ℂ)*h0-h1+2*h2+2*h3+(3/2:ℂ)*h4+
        h5-2*h8-2*h9+(1/2:ℂ)*h10
    have z211:F (2,1,1)=0:= by
      linear_combination (1/2:ℂ)*h0+h1-h2-h3-(1/2:ℂ)*h4+
        h8+h9-(1/2:ℂ)*h10
    funext q
    rcases q with ⟨i,j,k⟩
    change F (i,j,k)=0
    fin_cases i <;> fin_cases j <;> fin_cases k <;> assumption
  simpa only [Matrix.transpose_transpose] using
    FiniteDeformation.transpose_surjective _ hi
end ResearchVerification.Friedland.RectH2.AdjacentCross
end
section
namespace ResearchVerification.Friedland.RectH2.SharedColumnGluing
open scoped BigOperators
open Matrix PartialTangent AdjacentCross
section Support
variable {G:Type} [DecidableEq G] {B:G→Type} {S:Type}
def fiber (g:G) (v:B g→ℂ) (j:Sigma B):ℂ :=
  if h:j.1=g then v (cast (congrArg B h) j.2) else 0
theorem fiber_same (g:G) (v:B g→ℂ) (j:B g) :
    fiber g v ⟨g,j⟩=v j:= by
  simp [fiber]
theorem fiber_other (g h:G) (v:B g→ℂ) (j:B h) (hne:h≠g) :
    fiber g v ⟨h,j⟩=0:= by
  simp [fiber,hne]
def shared (g:G) (v:B g ⊕ S→ℂ):Sigma B ⊕ S→ℂ
  | .inl j => fiber g (fun k => v (.inl k)) j
  | .inr s => v (.inr s)
variable [Fintype G] [∀ g, Fintype (B g)]
theorem sum_fiber_mul (g:G) (v:B g→ℂ) (f:Sigma B→ℂ) :
    (∑ j:Sigma B, fiber g v j*f j)=∑ j:B g,v j*f ⟨g,j⟩:= by
  classical
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · simp only [fiber_same]
  · intro h _ hne
    simp [fiber_other g h v _ hne]
  · simp
theorem sum_shared_mul [Fintype S] (g:G) (v:B g ⊕ S→ℂ)
    (f:Sigma B ⊕ S→ℂ) :
    (∑ k:Sigma B ⊕ S,shared g v k*f k)=
      ∑ k:B g ⊕ S,v k*f (k.elim (fun j => .inl ⟨g,j⟩) Sum.inr):= by
  simp only [Fintype.sum_sum_type,shared,sum_fiber_mul,Sum.elim_inl,Sum.elim_inr]
end Support
section CrossAction
variable {I J K R S:Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq J] [DecidableEq K]
theorem cross_left_action (x:R→I→ℂ) (y:R→J→ℂ)
    (x':S→I→ℂ) (z:S→K→ℂ) (F:I × J × K→ℂ)
    (t:R) (k:K) :
    (crossMatrix x y x' z).transpose.mulVec F (.inl (t,k)) =
      LoewnerNormal.third x y F t k:= by
  classical
  change (∑ q:I × J × K,crossMatrix x y x' z q (.inl (t,k))*F q)=_
  simp only [Fintype.sum_prod_type,LoewnerNormal.third]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single k]
  · simp [crossMatrix]
  · intro k' _ hne
    simp [crossMatrix,Ne.symm hne]
  · simp
theorem cross_right_action (x:R→I→ℂ) (y:R→J→ℂ)
    (x':S→I→ℂ) (z:S→K→ℂ) (F:I × J × K→ℂ)
    (t:S) (j:J) :
    (crossMatrix x y x' z).transpose.mulVec F (.inr (t,j)) =
      LoewnerNormal.second x' z F t j:= by
  classical
  change (∑ q:I × J × K,crossMatrix x y x' z q (.inr (t,j))*F q)=_
  simp only [Fintype.sum_prod_type,LoewnerNormal.second]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp [crossMatrix]
  · intro j' _ hne
    simp [crossMatrix,Ne.symm hne]
  · simp
end CrossAction
section Gluing
variable {G I S:Type} {B C R:G→Type}
  [Fintype G] [DecidableEq G] [Fintype I] [Fintype S]
  [∀ g, Fintype (B g)] [∀ g, Fintype (C g)] [∀ g, Fintype (R g)]
  [∀ g, DecidableEq (B g)] [∀ g, DecidableEq (C g)]
theorem glue_at
    (x:∀ g, R g→I→ℂ) (y:∀ g, R g→B g→ℂ)
    (z:∀ g, R g→C g ⊕ S→ℂ)
    (hd:∀ g, At (fun _:R g => true) (x g) (y g) (z g))
    (hc:∀ g h, g≠h→Function.Surjective
      (crossMatrix (x g) (y g) (x h) (fun t k => z h t (.inl k))).mulVec) :
    ActualSpan I (Sigma B) (Sigma C ⊕ S) (Sigma R):= by
  classical
  let X:Sigma R→I→ℂ:= fun t i => x t.1 t.2 i
  let Y:Sigma R→Sigma B→ℂ:= fun t => fiber t.1 (y t.1 t.2)
  let Z:Sigma R→Sigma C ⊕ S→ℂ:= fun t => shared t.1 (z t.1 t.2)
  let M:= matrix (fun _:Sigma R => true) X Y Z
  have hinj:Function.Injective M.transpose.mulVec:= by
    apply FiniteDeformation.injective_of_zero
    intro F hF
    obtain ⟨hf,hs,ht⟩ :=
      (LoewnerNormal.conormal_iff (fun _:Sigma R => true) X Y Z F).mp hF
    let Fd (g:G):I × B g × (C g ⊕ S)→ℂ :=
      fun q => F (q.1,⟨g,q.2.1⟩,
        q.2.2.elim (fun k => .inl ⟨g,k⟩) Sum.inr)
    have hD (g:G):Fd g=0:= by
      let D:= matrix (fun _:R g => true) (x g) (y g) (z g)
      have hsur:= (at_iff_surjective (fun _:R g => true) (x g) (y g) (z g)).mp (hd g)
      have hzero:D.transpose.mulVec (Fd g)=0:= by
        apply (LoewnerNormal.conormal_iff (fun _:R g => true)
          (x g) (y g) (z g) (Fd g)).mpr
        refine ⟨?_,?_,?_⟩
        · intro t _ i
          have H:= hf ⟨g,t⟩ rfl i
          change (∑ j:Sigma B, ∑ k:Sigma C ⊕ S,
            (fiber g (y g t) j*shared g (z g t) k)*F (i,j,k))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_shared_mul,sum_fiber_mul] at H
          simpa only [LoewnerNormal.first,Fd,mul_assoc,← Finset.mul_sum] using H
        · intro t _ j
          have H:= hs ⟨g,t⟩ rfl ⟨g,j⟩
          change (∑ i:I, ∑ k:Sigma C ⊕ S,
            (x g t i*shared g (z g t) k)*F (i,⟨g,j⟩,k))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_shared_mul] at H
          simpa only [LoewnerNormal.second,Fd,mul_assoc,← Finset.mul_sum] using H
        · intro t k
          let K₀:Sigma C ⊕ S :=
            k.elim (fun k' => .inl ⟨g,k'⟩) Sum.inr
          have H:= ht ⟨g,t⟩ K₀
          change (∑ i:I, ∑ j:Sigma B,
            (x g t i*fiber g (y g t) j)*F (i,j,K₀))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_fiber_mul] at H
          simpa only [LoewnerNormal.third,Fd,K₀,mul_assoc,← Finset.mul_sum] using H
      have hi:Function.Injective D.transpose.mulVec :=
        FiniteDeformation.injective_of_transpose_surjective D.transpose
          (by simpa only [Matrix.transpose_transpose] using hsur)
      exact hi (hzero.trans (Matrix.mulVec_zero _).symm)
    let Fc (g h:G):I × B g × C h→ℂ :=
      fun q => F (q.1,⟨g,q.2.1⟩,.inl ⟨h,q.2.2⟩)
    have hC (g h:G) (hne:g≠h):Fc g h=0:= by
      let N:= crossMatrix (x g) (y g) (x h) (fun t k => z h t (.inl k))
      have hzero:N.transpose.mulVec (Fc g h)=0:= by
        funext c
        rcases c with ⟨t,k⟩|⟨t,j⟩
        · change N.transpose.mulVec (Fc g h) (.inl (t,k))=0
          rw [show N = _ from rfl,cross_left_action]
          have H:= ht ⟨g,t⟩ (.inl ⟨h,k⟩)
          change (∑ i:I, ∑ j:Sigma B,
            (x g t i*fiber g (y g t) j)*F (i,j,.inl ⟨h,k⟩))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_fiber_mul] at H
          simpa only [LoewnerNormal.third,Fc,mul_assoc,← Finset.mul_sum] using H
        · change N.transpose.mulVec (Fc g h) (.inr (t,j))=0
          rw [show N = _ from rfl,cross_right_action]
          have H:= hs ⟨h,t⟩ rfl ⟨g,j⟩
          change (∑ i:I, ∑ k:Sigma C ⊕ S,
            (x h t i*shared h (z h t) k)*F (i,⟨g,j⟩,k))=0 at H
          simp only [mul_assoc,← Finset.mul_sum,sum_shared_mul] at H
          have hz (i:I) (s:S):F (i,⟨g,j⟩,.inr s)=0 :=
            congrFun (hD g) (i,j,.inr s)
          simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hz,
            mul_zero,Finset.sum_const_zero,add_zero] at H
          simpa only [LoewnerNormal.second,Fc,mul_assoc,← Finset.mul_sum] using H
      have hi:Function.Injective N.transpose.mulVec :=
        FiniteDeformation.injective_of_transpose_surjective N.transpose
          (by simpa only [Matrix.transpose_transpose] using hc g h hne)
      exact hi (hzero.trans (Matrix.mulVec_zero _).symm)
    funext q
    rcases q with ⟨i,⟨g,j⟩,k⟩
    rcases k with ⟨h,k⟩|s
    · by_cases he:g=h
      · subst h
        exact congrFun (hD g) (i,j,.inl k)
      · exact congrFun (hC g h he) (i,j,k)
    · exact congrFun (hD g) (i,j,.inr s)
  have hsur:Function.Surjective M.mulVec:= by
    simpa only [Matrix.transpose_transpose] using
      FiniteDeformation.transpose_surjective _ hinj
  have hspan:= (at_iff_surjective (fun _:Sigma R => true) X Y Z).mpr hsur
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨u,v,w,h⟩:= hspan T
  refine ⟨u,v,w,?_⟩
  intro i j k
  simpa only [if_true] using h i j k
end Gluing
end ResearchVerification.Friedland.RectH2.SharedColumnGluing
end
section
namespace ResearchVerification.Friedland.RectH2.SharedColumnOpen
open scoped BigOperators
open Matrix MvPolynomial PartialTangent AdjacentCross SharedColumnGluing
abbrev Param (G I S:Type) (B C R:G→Type) :=
  Sigma fun g => Col I (B g) (C g ⊕ S) (R g)
section Coordinates
variable {G I S:Type} {B C R:G→Type}
def px (p:Param G I S B C R→ℂ) (g:G) (t:R g) (i:I):ℂ :=
  p ⟨g,(t,.inl i)⟩
def py (p:Param G I S B C R→ℂ) (g:G) (t:R g) (j:B g):ℂ :=
  p ⟨g,(t,.inr (.inl j))⟩
def pz (p:Param G I S B C R→ℂ) (g:G) (t:R g) (k:C g ⊕ S):ℂ :=
  p ⟨g,(t,.inr (.inr k))⟩
end Coordinates
section Witnesses
variable {G I S:Type} {B C R:G→Type}
  [Fintype I] [Fintype S] [DecidableEq G]
  [∀ g, Fintype (B g)] [∀ g, Fintype (C g)] [∀ g, Fintype (R g)]
  [∀ g, DecidableEq (B g)] [∀ g, DecidableEq (C g)]
theorem diagonal_certificate (g:G)
    (hd:ActualSpan I (B g) (C g ⊕ S) (R g)) :
    ∃ Q:MvPolynomial (Param G I S B C R) ℂ,Q≠0 ∧
      ∀ p, eval p Q≠0→At (fun _:R g => true)
        (px p g) (py p g) (pz p g):= by
  classical
  let P:= Param G I S B C R
  let xp (t:R g) (i:I):MvPolynomial P ℂ:= X ⟨g,(t,.inl i)⟩
  let yp (t:R g) (j:B g):MvPolynomial P ℂ:= X ⟨g,(t,.inr (.inl j))⟩
  let zp (t:R g) (k:C g ⊕ S):MvPolynomial P ℂ:= X ⟨g,(t,.inr (.inr k))⟩
  let D:= matrix (fun _:R g => true) xp yp zp
  obtain ⟨x,y,z,hs⟩:= hd
  have hat:At (fun _:R g => true) x y z:= by
    intro T
    obtain ⟨u,v,w,h⟩:= hs T
    refine ⟨u,v,w,?_⟩
    intro i j k
    simpa only [if_true] using h i j k
  let p:P→ℂ:= fiber g (pack x y z)
  have hx:(fun t i => eval p (xp t i))=x:= by
    funext t i
    simp [xp,p,fiber_same,pack]
  have hy:(fun t j => eval p (yp t j))=y:= by
    funext t j
    simp [yp,p,fiber_same,pack]
  have hz:(fun t k => eval p (zp t k))=z:= by
    funext t k
    simp [zp,p,fiber_same,pack]
  have hsur:Function.Surjective (D.map (eval p)).mulVec:= by
    change Function.Surjective ((matrix (fun _:R g => true) xp yp zp).map
      (eval p)).mulVec
    rw [eval_matrix,hx,hy,hz]
    exact (at_iff_surjective _ _ _ _).mp hat
  obtain ⟨Q,hQ,hcert⟩:= CommonBorderGlue.surjectivity_polynomial D p hsur
  refine ⟨Q,hQ,?_⟩
  intro p' hp'
  apply (at_iff_surjective _ _ _ _).mpr
  have H:= hcert p' hp'
  change Function.Surjective ((matrix (fun _:R g => true) xp yp zp).map
    (eval p')).mulVec at H
  rw [eval_matrix] at H
  change Function.Surjective
    (matrix (fun _:R g => true)
      (fun t i => p' ⟨g,(t,.inl i)⟩)
      (fun t j => p' ⟨g,(t,.inr (.inl j))⟩)
      (fun t k => p' ⟨g,(t,.inr (.inr k))⟩)).mulVec
  simpa only [xp,yp,zp,eval_X] using H
omit [Fintype S] in
theorem cross_certificate (g h:G) (hne:g≠h)
    (hc:CrossSpan I (B g) (C h) (R g) (R h)) :
    ∃ Q:MvPolynomial (Param G I S B C R) ℂ,Q≠0 ∧
      ∀ p, eval p Q≠0→Function.Surjective
        (crossMatrix (px p g) (py p g) (px p h)
          (fun t k => pz p h t (.inl k))).mulVec:= by
  classical
  let P:= Param G I S B C R
  let xp (t:R g) (i:I):MvPolynomial P ℂ:= X ⟨g,(t,.inl i)⟩
  let yp (t:R g) (j:B g):MvPolynomial P ℂ:= X ⟨g,(t,.inr (.inl j))⟩
  let xp' (t:R h) (i:I):MvPolynomial P ℂ:= X ⟨h,(t,.inl i)⟩
  let zp (t:R h) (k:C h):MvPolynomial P ℂ :=
    X ⟨h,(t,.inr (.inr (.inl k)))⟩
  let N:= crossMatrix xp yp xp' zp
  obtain ⟨x,y,x',z,hs⟩:= hc
  let a:Col I (B g) (C g ⊕ S) (R g)→ℂ :=
    pack x y (fun _ _ => 0)
  let b:Col I (B h) (C h ⊕ S) (R h)→ℂ :=
    pack x' (fun _ _ => 0) (fun t => Sum.elim (z t) (fun _ => 0))
  let p:P→ℂ:= fun q => fiber g a q+fiber h b q
  have hx:(fun t i => eval p (xp t i))=x:= by
    funext t i
    simp [xp,p,a,fiber_same,fiber_other,hne,pack]
  have hy:(fun t j => eval p (yp t j))=y:= by
    funext t j
    simp [yp,p,a,fiber_same,fiber_other,hne,pack]
  have hx':(fun t i => eval p (xp' t i))=x':= by
    funext t i
    simp [xp',p,b,fiber_same,fiber_other,Ne.symm hne,pack]
  have hz:(fun t k => eval p (zp t k))=z:= by
    funext t k
    simp [zp,p,b,fiber_same,fiber_other,Ne.symm hne,pack]
  have hsur:Function.Surjective (N.map (eval p)).mulVec:= by
    change Function.Surjective ((crossMatrix xp yp xp' zp).map (eval p)).mulVec
    rw [eval_cross,hx,hy,hx',hz]
    exact hs
  obtain ⟨Q,hQ,hcert⟩:= CommonBorderGlue.surjectivity_polynomial N p hsur
  refine ⟨Q,hQ,?_⟩
  intro p' hp'
  have H:= hcert p' hp'
  change Function.Surjective ((crossMatrix xp yp xp' zp).map (eval p')).mulVec at H
  rw [eval_cross] at H
  change Function.Surjective
    (crossMatrix (fun t i => p' ⟨g,(t,.inl i)⟩)
      (fun t j => p' ⟨g,(t,.inr (.inl j))⟩)
      (fun t i => p' ⟨h,(t,.inl i)⟩)
      (fun t k => p' ⟨h,(t,.inr (.inr (.inl k)))⟩)).mulVec
  simpa only [xp,yp,xp',zp,eval_X] using H
end Witnesses
section Assembly
variable {G I S:Type} {B C R:G→Type}
  [Fintype G] [Fintype I] [Fintype S] [DecidableEq G]
  [∀ g, Fintype (B g)] [∀ g, Fintype (C g)] [∀ g, Fintype (R g)]
  [∀ g, DecidableEq (B g)] [∀ g, DecidableEq (C g)]
theorem common_tuple
    (hd:∀ g,ActualSpan I (B g) (C g ⊕ S) (R g))
    (hc:∀ g h,g≠h→CrossSpan I (B g) (C h) (R g) (R h)) :
    ∃ p:Param G I S B C R→ℂ,
      (∀ g,At (fun _:R g => true) (px p g) (py p g) (pz p g)) ∧
      (∀ g h,g≠h→Function.Surjective
        (crossMatrix (px p g) (py p g) (px p h)
          (fun t k => pz p h t (.inl k))).mulVec):= by
  classical
  let P:= Param G I S B C R
  have hD (g:G):∃ Q:MvPolynomial P ℂ,Q≠0 ∧
      ∀ p,eval p Q≠0→At (fun _:R g => true) (px p g) (py p g) (pz p g) :=
    diagonal_certificate g (hd g)
  have hC (g h:G):∃ Q:MvPolynomial P ℂ,Q≠0 ∧
      ∀ p,eval p Q≠0→ g≠h→Function.Surjective
        (crossMatrix (px p g) (py p g) (px p h)
          (fun t k => pz p h t (.inl k))).mulVec:= by
    by_cases he:g=h
    · exact ⟨1,one_ne_zero,fun _ _ hn => (hn he).elim⟩
    · obtain ⟨Q,hQ,hcert⟩:= cross_certificate (S:=S) g h he (hc g h he)
      exact ⟨Q,hQ,fun p hp _ => hcert p hp⟩
  choose Q hQ hdiag using hD
  choose W hW hcross using hC
  let L:= (∏ g:G,Q g)*(∏ g:G,∏ h:G,W g h)
  have hL:L≠0:= by
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr (fun g _ => hQ g)
    · apply Finset.prod_ne_zero_iff.mpr
      intro g _
      exact Finset.prod_ne_zero_iff.mpr (fun h _ => hW g h)
  have hex:∃ p:P→ℂ,eval p L≠0:= by
    by_contra! h
    apply hL
    apply MvPolynomial.funext
    intro p
    rw [h p,map_zero]
  obtain ⟨p,hp⟩:= hex
  change eval p ((∏ g:G,Q g)*(∏ g:G,∏ h:G,W g h))≠0 at hp
  simp only [map_mul,map_prod] at hp
  obtain ⟨hqd,hwd⟩:= mul_ne_zero_iff.mp hp
  refine ⟨p,?_,?_⟩
  · intro g
    exact hdiag g p ((Finset.prod_ne_zero_iff.mp hqd) g (Finset.mem_univ g))
  · intro g h hne
    have hg:= (Finset.prod_ne_zero_iff.mp hwd) g (Finset.mem_univ g)
    exact hcross g h p ((Finset.prod_ne_zero_iff.mp hg) h (Finset.mem_univ h)) hne
theorem amplify
    (hd:∀ g,ActualSpan I (B g) (C g ⊕ S) (R g))
    (hc:∀ g h,g≠h→CrossSpan I (B g) (C h) (R g) (R h)) :
    ActualSpan I (Sigma B) (Sigma C ⊕ S) (Sigma R):= by
  obtain ⟨p,hD,hC⟩:= common_tuple hd hc
  exact glue_at (px p) (py p) (pz p) hD hC
end Assembly
end ResearchVerification.Friedland.RectH2.SharedColumnOpen
end
section
namespace ResearchVerification.Friedland.TensorBorderGlue
open MvPolynomial
open scoped BigOperators
section Matrix
variable {Q D A B U:Type} [Fintype D] [Fintype U]
  {K:Type*} [Field K] [DecidableEq D]
theorem mulVec_column_extension (M:Matrix Q D K) (c:U→D) (v:U→K) (q:Q) :
    M.mulVec (fun d => ∑ u:U, if c u=d then v u else 0) q =
      ∑ u:U, M q (c u)*v u:= by
  classical
  unfold Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [mul_ite]
end Matrix
variable {A B H R S:Type}
  [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]
end ResearchVerification.Friedland.TensorBorderGlue
end
section
namespace ResearchVerification.Friedland.RectH2.AdjacentSeeds
open Matrix AdjacentCross
open scoped BigOperators
private def unpack {n:ℕ} (code:ℕ) (i j:Fin n):ℤ :=
  ((code / 128^(n*i.val+j.val) % 128:ℕ):ℤ)
private def checkRow {n:ℕ} (A:Matrix (Fin n) (Fin n) ℤ) (code:ℕ)
    (i:Fin n):Bool :=
  (List.finRange n).all fun j =>
    decide ((List.ofFn (fun k:Fin n => A i k * unpack code k j)).sum % 101 =
      if i=j then (1:ℤ) else 0)
private theorem unpack_correct {n:ℕ} (A:Matrix (Fin n) (Fin n) ℤ)
    (code:ℕ) (h:∀ i, checkRow A code i=true) :
    A.map (Int.castRingHom (ZMod 101)) *
      (Matrix.of (unpack (n:=n) code)).map (Int.castRingHom (ZMod 101)) = 1:= by
  ext i j
  have he:= of_decide_eq_true (List.all_eq_true.mp (h i) j (List.mem_finRange j))
  rw [List.sum_ofFn] at he
  have he':= congrArg (fun z:ℤ => (z:ZMod 101)) he
  have hm (x:ℤ):((x % 101:ℤ):ZMod 101) = (x:ZMod 101):= ZMod.intCast_mod x 101
  simp only [hm, Int.cast_sum, Int.cast_mul, apply_ite,
    Int.cast_one, Int.cast_zero] at he'
  simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,
    Matrix.one_apply]
  by_cases h:i=j <;> simpa [h] using he'
private theorem packed_surjective {n:ℕ} {U:Type} [Fintype U] [DecidableEq U]
    (A:Matrix (Fin n) U ℤ) (c:Fin n→U) (code:ℕ)
    (h:∀ i, checkRow (A.submatrix id c) code i=true) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec:= by
  let:Fact (Nat.Prime 101):= ⟨by decide⟩
  let B:= A.submatrix id c
  have hu:IsUnit (B.map (Int.castRingHom (ZMod 101))) :=
    Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,unpack_correct B code h⟩)
  have hd:(B.map (Int.castRingHom (ZMod 101))).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hb:B.det ≠ 0:= by
    intro hz
    apply hd
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,hz,map_zero]
  have hc:IsUnit (B.map (Int.castRingHom ℂ)):= by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hb
  intro T
  obtain ⟨v,hv⟩:= Matrix.mulVec_surjective_iff_isUnit.mpr hc T
  refine ⟨fun u => ∑ j:Fin n,if c j=u then v j else 0,?_⟩
  funext i
  rw [TensorBorderGlue.mulVec_column_extension]
  exact congrFun hv i
private def rowD (i:Fin 36):Fin 3 × Fin 3 × Fin 4 :=
  (⟨i.val/12,by have hi:= i.isLt; omega⟩,
    ⟨i.val/4%3,by omega⟩,⟨i.val%4,by omega⟩)
private theorem rowD_surjective:Function.Surjective rowD:= by
  rintro ⟨i,j,k⟩
  have hi:= i.isLt
  have hj:= j.isLt
  have hk:= k.isLt
  refine ⟨⟨12*i.val+4*j.val+k.val,by omega⟩,?_⟩
  apply Prod.ext
  · apply Fin.ext
    change (12*i.val+4*j.val+k.val)/12=i.val
    omega
  · apply Prod.ext
    · apply Fin.ext
      change (12*i.val+4*j.val+k.val)/4%3=j.val
      omega
    · apply Fin.ext
      change (12*i.val+4*j.val+k.val)%4=k.val
      omega
private def rowX (i:Fin 18):Fin 3 × Fin 3 × Fin 2 :=
  (⟨i.val/6,by have hi:= i.isLt; omega⟩,
    ⟨i.val/2%3,by omega⟩,⟨i.val%2,by omega⟩)
private theorem rowX_surjective:Function.Surjective rowX:= by
  rintro ⟨i,j,k⟩
  have hi:= i.isLt
  have hj:= j.isLt
  have hk:= k.isLt
  refine ⟨⟨6*i.val+2*j.val+k.val,by omega⟩,?_⟩
  apply Prod.ext
  · apply Fin.ext
    change (6*i.val+2*j.val+k.val)/6=i.val
    omega
  · apply Prod.ext
    · apply Fin.ext
      change (6*i.val+2*j.val+k.val)/2%3=j.val
      omega
    · apply Fin.ext
      change (6*i.val+2*j.val+k.val)%2=k.val
      omega
private theorem surjective_of_rows {Q U:Type} [Fintype U] {n:ℕ}
    (row:Fin n→Q) (hr:Function.Surjective row)
    (A:Matrix Q U ℤ)
    (hs:Function.Surjective
      ((A.submatrix row id).map (Int.castRingHom ℂ)).mulVec) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec:= by
  intro T
  obtain ⟨v,hv⟩:= hs (T ∘ row)
  refine ⟨v,?_⟩
  funext q
  obtain ⟨i,rfl⟩:= hr q
  exact congrFun hv i
private theorem cast_tangent {I J K R:Type}
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (own:R→Bool) (x:R→I→ℤ) (y:R→J→ℤ)
    (z:R→K→ℤ) :
    (PartialTangent.matrix own x y z).map (Int.castRingHom ℂ) =
      PartialTangent.matrix own (fun t i => (x t i:ℂ))
        (fun t j => (y t j:ℂ)) (fun t k => (z t k:ℂ)):= by
  ext q c
  rcases c with ⟨t,i|j|k⟩ <;>
    simp only [Matrix.map_apply,PartialTangent.matrix] <;> split <;> simp
private theorem cast_cross {I J K R S:Type}
    [DecidableEq J] [DecidableEq K]
    (x:R→I→ℤ) (y:R→J→ℤ) (x':S→I→ℤ)
    (z:S→K→ℤ) :
    (crossMatrix x y x' z).map (Int.castRingHom ℂ) =
      crossMatrix (fun t i => (x t i:ℂ)) (fun t j => (y t j:ℂ))
        (fun t i => (x' t i:ℂ)) (fun t k => (z t k:ℂ)):= by
  ext q c
  rcases c with ⟨t,k⟩|⟨t,j⟩
  · by_cases hk:k=q.2.2 <;> simp [crossMatrix,hk]
  · by_cases hj:j=q.2.1 <;> simp [crossMatrix,hj]
private def dX:Fin 5→Fin 3→ℤ :=
  ![![5,5,5],![1,2,6],![4,9,6],![2,4,9],![7,0,10]]
private def dY:Fin 5→Fin 3→ℤ :=
  ![![2,3,4],![6,1,0],![6,1,0],![5,5,0],![4,10,5]]
private def dZ:Fin 5→Fin 4→ℤ :=
  ![![1,0,10,6],![4,10,3,6],![4,6,5,7],![10,0,10,3],![2,4,5,8]]
private def dA :=
  PartialTangent.matrix (fun _:Fin 5 => true) dX dY dZ
private def dcol:Fin 36 →
    PartialTangent.Col (Fin 3) (Fin 3) (Fin 4) (Fin 5) :=
  ![(0,.inl 0),(0,.inl 1),(0,.inl 2),(0,.inr (.inl 0)),
    (0,.inr (.inl 1)),(0,.inr (.inr 0)),(0,.inr (.inr 1)),(0,.inr (.inr 2)),
    (1,.inl 0),(1,.inl 1),(1,.inl 2),(1,.inr (.inl 0)),
    (1,.inr (.inl 2)),(1,.inr (.inr 0)),(1,.inr (.inr 1)),(1,.inr (.inr 2)),
    (2,.inl 0),(2,.inl 1),(2,.inr (.inl 0)),(2,.inr (.inl 2)),
    (2,.inr (.inr 0)),(2,.inr (.inr 1)),(3,.inl 0),(3,.inl 1),
    (3,.inl 2),(3,.inr (.inl 0)),(3,.inr (.inl 2)),(3,.inr (.inr 0)),
    (3,.inr (.inr 1)),(3,.inr (.inr 2)),(4,.inl 0),(4,.inl 1),
    (4,.inl 2),(4,.inr (.inl 0)),(4,.inr (.inr 0)),(4,.inr (.inr 1))]
private def dcode:ℕ:= 3191861435835496715206538477100223269786527191294454867129695916976772177391476375202424559688544040077290550055083402386707371156755634784986830556883984739733818978389509906625970786668705015781833069170427732678580292091605140982225314126930881703298459466216061847980387674465846322402078146086736043368799042812577345977385069121655045559750821750014709092064856896021954037933248392269607185978338462794575697500662363149984505590333059502846914264703085068655440619095457241842501063694172924700207895942278179654950952429670315931417743329978931346764465459867944890865556422560153460185242798557241238850377845934281387734453426061728114350999235385647325569352932899443426993829456144643398333335854191218036884139775955543972995572820809547565490065014703039431200105652147599090344725585336445140054407399843892981214867837995352674020521970893236838721726852724077333458365983934849365764379198452249109872158449221572975557749635003465406671324927312891732143303888851687096964853735887208019476587555467673055272293607221830591680245672516858339120048365229774605556535457007421166284725021240264750878540591593182983163827683885493144279006428544964712939240607250844730366959308023559540356792585696711573702561253335186504850388381354538438824742339919788278336581471463601023006914559050485687999366185545287281266040922713731437324860691361120153683563190008249706193460917263412713035688040981082102904274240908910226063354316979423199384824685241359115615914965590829640653852190596802398638471615117095426655485946954093420754970613280924216637970024863309453496541281496900761961181518555617016186960131454116914519106640755692467390483848976312035317628471633929981088442841909693112158474474085451461505853489287706997813734155857085003807203674362829289523194779362490973674184524435996127660903513281041747095098007348022483922072437775552523465593688078310299826668307488738476766130752846622764169812203522734702038746966877418815705040054785511149378295051699118230184852648342077661057160155594156463920366177568465963901267975312276985147773865020417701829907156490651088983025414852912359274479498865474308757958006381002162637167666284553313946190588095498433342579578370028482558593363126891832673469765777104116134086598334963577953771623858932732143206601226218523554124729970124107436969517837130265744731837468001458305070891136960991681451956419259434865202968058998091093932511557999003060409999569759327564750623200989238119782792101626297850235767929918698558613082756829672032160212949762618135395127662195806588022789505536785994338329225419012140188690830354530358085052866235902744794025043442044044801216993502340504801509294799243707944984865558661541416939905469289104838792092948
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow0:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 0 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow1:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 1 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow2:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 2 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow3:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 3 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow4:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 4 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow5:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 5 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow6:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 6 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow7:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 7 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow8:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 8 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow9:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 9 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow10:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 10 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow11:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 11 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow12:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 12 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow13:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 13 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow14:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 14 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow15:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 15 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow16:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 16 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow17:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 17 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow18:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 18 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow19:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 19 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow20:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 20 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow21:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 21 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow22:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 22 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow23:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 23 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow24:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 24 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow25:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 25 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow26:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 26 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow27:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 27 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow28:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 28 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow29:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 29 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow30:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 30 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow31:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 31 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow32:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 32 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow33:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 33 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow34:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 34 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem drow35:checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode 35 = true:= by decide +kernel
private theorem dcheck:∀ i, checkRow ((dA.submatrix rowD id).submatrix id dcol) dcode i=true:= by
  intro i
  fin_cases i
  · exact drow0
  · exact drow1
  · exact drow2
  · exact drow3
  · exact drow4
  · exact drow5
  · exact drow6
  · exact drow7
  · exact drow8
  · exact drow9
  · exact drow10
  · exact drow11
  · exact drow12
  · exact drow13
  · exact drow14
  · exact drow15
  · exact drow16
  · exact drow17
  · exact drow18
  · exact drow19
  · exact drow20
  · exact drow21
  · exact drow22
  · exact drow23
  · exact drow24
  · exact drow25
  · exact drow26
  · exact drow27
  · exact drow28
  · exact drow29
  · exact drow30
  · exact drow31
  · exact drow32
  · exact drow33
  · exact drow34
  · exact drow35
theorem triple_diagonal:ActualSpan (Fin 3) (Fin 3) (Fin 4) (Fin 5):= by
  have hs:= packed_surjective
    (dA.submatrix rowD id) dcol dcode dcheck
  have hfull:= surjective_of_rows rowD rowD_surjective dA hs
  unfold dA at hfull
  rw [cast_tangent] at hfull
  have h:= (PartialTangent.at_iff_surjective (fun _:Fin 5 => true)
    (fun t i => (dX t i:ℂ)) (fun t j => (dY t j:ℂ))
    (fun t k => (dZ t k:ℂ))).mpr hfull
  refine ⟨(fun t i => (dX t i:ℂ)),(fun t j => (dY t j:ℂ)),
    (fun t k => (dZ t k:ℂ)),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩:= h T
  refine ⟨u,v,w,?_⟩
  intro i j k
  simpa only [if_true] using ht i j k
private def cX:Fin 5→Fin 3→ℤ :=
  ![![10,1,8],![1,6,1],![10,8,7],![5,6,3],![8,6,3]]
private def cY:Fin 5→Fin 3→ℤ :=
  ![![0,6,7],![0,3,8],![5,0,0],![1,6,6],![4,0,1]]
private def cX':Fin 3→Fin 3→ℤ :=
  ![![7,0,3],![6,1,4],![9,3,1]]
private def cZ:Fin 3→Fin 2→ℤ :=
  ![![3,8],![8,6],![10,1]]
private def cA:= crossMatrix cX cY cX' cZ
private def ccol:Fin 18→CrossCol (Fin 3) (Fin 2) (Fin 5) (Fin 3) :=
  ![.inl (0,0),.inl (0,1),.inl (1,0),.inl (1,1),.inl (2,0),
    .inl (2,1),.inl (3,0),.inl (3,1),.inl (4,0),.inl (4,1),
    .inr (0,0),.inr (0,1),.inr (0,2),.inr (1,0),.inr (1,1),
    .inr (1,2),.inr (2,0),.inr (2,1)]
private def ccode:ℕ:= 34049115382973178966445969717931778469901135032814251164893438526930884393182677038849641753316856712281582115034069359361844018305480317011095417597638279199085765555160040605986836738230027563338877543633822609228231766288418143527894198901093112844891363251804955346006176443692063579313925388740173962467341557896978468749637331974862662865935056065040677582251639924896789942033363769009488523499765256273590754081975027968779898971336338351671118970636751375048700253108327841422083060906140516908386903035488281217270472019374933897251361846457874186855429764559777508126318544601042264013430052347893291991159823180539806095877673471004110159844542421269522848965152482174997
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow0:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 0 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow1:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 1 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow2:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 2 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow3:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 3 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow4:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 4 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow5:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 5 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow6:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 6 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow7:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 7 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow8:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 8 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow9:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 9 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow10:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 10 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow11:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 11 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow12:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 12 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow13:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 13 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow14:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 14 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow15:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 15 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow16:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 16 = true:= by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem crow17:checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode 17 = true:= by decide +kernel
private theorem ccheck:∀ i, checkRow ((cA.submatrix rowX id).submatrix id ccol) ccode i=true:= by
  intro i
  fin_cases i
  · exact crow0
  · exact crow1
  · exact crow2
  · exact crow3
  · exact crow4
  · exact crow5
  · exact crow6
  · exact crow7
  · exact crow8
  · exact crow9
  · exact crow10
  · exact crow11
  · exact crow12
  · exact crow13
  · exact crow14
  · exact crow15
  · exact crow16
  · exact crow17
theorem triple_plane_cross :
    CrossSpan (Fin 3) (Fin 3) (Fin 2) (Fin 5) (Fin 3):= by
  have hs:= packed_surjective
    (cA.submatrix rowX id) ccol ccode ccheck
  have hfull:= surjective_of_rows rowX rowX_surjective cA hs
  unfold cA at hfull
  rw [cast_cross] at hfull
  exact ⟨_,_,_,_,hfull⟩
end ResearchVerification.Friedland.RectH2.AdjacentSeeds
end
section
namespace ResearchVerification.Friedland.RectH2.AdjacentWidth
open scoped BigOperators
open Matrix AdjacentCross
theorem reindex_span {I J K R J' K' R':Type}
    [Fintype R] [Fintype R']
    (eJ:J' ≃ J) (eK:K' ≃ K) (eR:R' ≃ R)
    (h:ActualSpan I J K R):ActualSpan I J' K' R':= by
  obtain ⟨X,Y,Z,hspan⟩:= h
  refine ⟨X ∘ eR,fun t j => Y (eR t) (eJ j),
    fun t k => Z (eR t) (eK k),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩:= hspan
    (fun i j k => T i (eJ.symm j) (eK.symm k))
  refine ⟨u ∘ eR,fun t j => v (eR t) (eJ j),
    fun t k => w (eR t) (eK k),?_⟩
  intro i j k
  have H:= ht i (eJ j) (eK k)
  simp only [Equiv.symm_apply_apply] at H
  exact H.trans (eR.sum_comp (fun t =>
    u t i*(Y t (eJ j)*Z t (eK k))+
    X t i*(v t (eJ j)*Z t (eK k))+
    X t i*(Y t (eJ j)*w t (eK k)))).symm
theorem cross_swap {I J K R S:Type}
    [Fintype J] [Fintype K] [Fintype R] [Fintype S]
    [DecidableEq J] [DecidableEq K]
    (h:CrossSpan I J K R S):CrossSpan I K J S R:= by
  obtain ⟨x,y,x',z,hs⟩:= h
  refine ⟨x',z,x,y,?_⟩
  intro T
  obtain ⟨v,hv⟩:= hs (fun q => T (q.1,q.2.2,q.2.1))
  let e:CrossCol K J S R ≃ CrossCol J K R S:= Equiv.sumComm _ _
  refine ⟨v ∘ e,?_⟩
  funext q
  rcases q with ⟨i,k,j⟩
  have H:= congrFun hv (i,j,k)
  change (∑ c:CrossCol J K R S,
    crossMatrix x y x' z (i,j,k) c*v c)=T (i,k,j) at H
  change (∑ c:CrossCol K J S R,
    crossMatrix x' z x y (i,k,j) c*v (e c))=T (i,k,j)
  calc
    _ = ∑ c:CrossCol K J S R,
        crossMatrix x y x' z (i,j,k) (e c)*v (e c):= by
      apply Finset.sum_congr rfl
      intro c _
      rcases c with ⟨t,l⟩|⟨t,l⟩ <;> rfl
    _ = ∑ c:CrossCol J K R S,
        crossMatrix x y x' z (i,j,k) c*v c :=
      e.sum_comp (fun c => crossMatrix x y x' z (i,j,k) c*v c)
    _ = T (i,k,j):= H
abbrev Blocks (n e:ℕ):= Fin n ⊕ Fin e
def width {n e:ℕ}:Blocks n e→ℕ :=
  Sum.elim (fun _ => 2) (fun _ => 3)
def points {n e:ℕ}:Blocks n e→ℕ :=
  Sum.elim (fun _ => 3) (fun _ => 5)
abbrev Axis {n e:ℕ} (g:Blocks n e):= Fin (width g)
abbrev Labels {n e:ℕ} (g:Blocks n e):= Fin (points g)
theorem width_card (n e:ℕ) :
    Fintype.card (Sigma (fun g:Blocks n e => Axis g))=2*n+3*e:= by
  classical
  simp [Fintype.card_sigma,Fintype.sum_sum_type,width,Nat.mul_comm]
theorem points_card (n e:ℕ) :
    Fintype.card (Sigma (fun g:Blocks n e => Labels g))=3*n+5*e:= by
  classical
  simp [Fintype.card_sigma,Fintype.sum_sum_type,points,Nat.mul_comm]
theorem diagonal (n e:ℕ) (g:Blocks n e) :
    ActualSpan (Fin 3) (Axis g) (Axis g ⊕ Unit) (Labels g):= by
  classical
  rcases g with i|i
  · change ActualSpan (Fin 3) (Fin 2) (Fin 2 ⊕ Unit) (Fin 3)
    let eq:Fin 2 ⊕ Unit ≃ Fin 3 :=
      Fintype.equivOfCardEq (by simp)
    exact reindex_span (Equiv.refl _) eq (Equiv.refl _)
      (AdjacentPlane.plane_diagonal 3)
  · change ActualSpan (Fin 3) (Fin 3) (Fin 3 ⊕ Unit) (Fin 5)
    let eq:Fin 3 ⊕ Unit ≃ Fin 4 :=
      Fintype.equivOfCardEq (by simp)
    exact reindex_span (Equiv.refl _) eq (Equiv.refl _)
      AdjacentSeeds.triple_diagonal
theorem cross (n e:ℕ) (he:e ≤ 1) (g h:Blocks n e)
    (hne:g≠h) :
    CrossSpan (Fin 3) (Axis g) (Axis h) (Labels g) (Labels h):= by
  classical
  rcases g with i|i <;> rcases h with j|j
  · exact plane_cross_three
  · exact cross_swap AdjacentSeeds.triple_plane_cross
  · exact AdjacentSeeds.triple_plane_cross
  · have hij:i=j:= by
      apply Fin.ext
      have hi:= i.isLt
      have hj:= j.isLt
      omega
    exact (hne (congrArg Sum.inr hij)).elim
theorem block_span (n e:ℕ) (he:e ≤ 1) :
    ComplexWitness (2*n+3*e) (2*n+3*e+1) (3*n+5*e):= by
  classical
  have hs:= SharedColumnOpen.amplify
    (G:=Blocks n e) (I:=Fin 3) (S:=Unit)
    (B:=fun g => Axis g) (C:=fun g => Axis g)
    (R:=fun g => Labels g) (diagonal n e) (cross n e he)
  let eJ:Fin (2*n+3*e) ≃ Sigma (fun g:Blocks n e => Axis g) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,width_card])
  let eK:Fin (2*n+3*e+1) ≃
      (Sigma (fun g:Blocks n e => Axis g)) ⊕ Unit :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_sum,width_card]; simp)
  let eR:Fin (3*n+5*e) ≃ Sigma (fun g:Blocks n e => Labels g) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,points_card])
  exact reindex_span eJ eK eR hs
theorem adjacent_complex (b:ℕ) (hb:3 ≤ b) :
    ComplexWitness b (b+1) (expected b (b+1)):= by
  let e:= b%2
  let n:= (b-3*e)/2
  have he:e ≤ 1:= by dsimp [e]; omega
  have hb':b=2*n+3*e:= by dsimp [n,e]; omega
  have hr:expected b (b+1)=3*n+5*e:= by
    rw [AdjacentPlane.adjacent_rank]
    omega
  have hs:= block_span n e he
  rw [← hb',← hr] at hs
  exact hs
end ResearchVerification.Friedland.RectH2.AdjacentWidth
end
section
namespace ResearchVerification.Friedland.RectH2.PaperAssembly
open LocalParameters PartialTangent
structure PaperGates:Prop where
  outside:∀ b c:ℕ, 5 ≤ b→b+1 < c→c < 2*(b-1) →
    ¬ (26*b < 15*expected b c ∧ 4*expected b c < 7*b) →
      ComplexWitness b c (expected b c)
  dense:∀ b T q p:ℕ, NarrowChart b T q p →
    DenseRight T p→Witness b T q p
  unequal:∀ b T q p:ℕ, NarrowChart b T q p →
    UnequalFloor T p→Witness b T q p
  aligned:∀ b T q p:ℕ, NarrowChart b T q p →
    Aligned T p→Witness b T q p
  unbalanced:∀ b T q p:ℕ, NarrowChart b T q p →
    Unbalanced T p→Witness b T q p
theorem local_of_paper_gates (g:PaperGates) {b T q p:ℕ}
    (h:NarrowChart b T q p):Witness b T q p:= by
  rcases classify h with hd | hu | ha | hb
  · exact g.dense b T q p h hd
  · exact g.unequal b T q p h hu
  · exact g.aligned b T q p h ha
  · exact g.unbalanced b T q p h hb
theorem complex_of_paper_gates (g:PaperGates)
    (b c:ℕ) (hb:5 ≤ b) (hbc:b < c) (hc:c < 2*(b-1)) :
    ComplexWitness b c (expected b c):= by
  by_cases hadj:c=b+1
  · subst c
    exact AdjacentWidth.adjacent_complex b (by omega)
  · have hnonadj:b+1 < c:= by omega
    by_cases h:26*b < 15*expected b c ∧ 4*expected b c < 7*b
    · obtain ⟨T₁,T₂,p₁,p₂,hT,hp,_,_,_,_,_,_,h₁,h₂⟩ :=
        NarrowStrip.split b c hb hbc hc h.1 h.2
      have l:= local_of_paper_gates g h₁
      have r:= local_of_paper_gates g h₂
      rw [← hp] at l r
      have H:= SupportedGluing.two_blocks l r
      rw [hT,hp] at H
      exact H
    · exact g.outside b c hb hnonadj hc h
theorem exact_of_paper_gates (g:PaperGates):H2Exact :=
  exact_of_complex (complex_of_paper_gates g)
end ResearchVerification.Friedland.RectH2.PaperAssembly
end
section
namespace ResearchVerification.Friedland.RectH2.UnequalFloorWitness
open WeightedMoments LocalParameters PartialTangent
open scoped BigOperators
section Cardinalities
variable {E:Type} [Fintype E]
theorem index_card (s:E→ℕ) (extra:ℕ) :
    Fintype.card (Index s extra) =
      3*(∑ i:E,s i)+(1+extra)*Fintype.card E:= by
  simp only [Index,Fintype.card_sigma,Fintype.card_fin]
  calc
    _ = ∑ i:E, (3*s i+(1+extra)):= by
      apply Finset.sum_congr rfl
      intro i _
      omega
    _ = _:= by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp [Nat.mul_comm]
theorem factor_card (s:E→ℕ) :
    Fintype.card (Output s ⊕ Input s) =
      2*(∑ i:E,s i)+Fintype.card E:= by
  have hO:Fintype.card (Output s) = (∑ i:E,s i)+Fintype.card E:= by
    simp [Output,Fintype.card_sigma,Finset.sum_add_distrib]
  have hI:Fintype.card (Input s) = ∑ i:E,s i:= by
    simp [Input,Fintype.card_sigma]
  rw [Fintype.card_sum,hO,hI]
  omega
end Cardinalities
def binary (u v:ℕ):Fin u ⊕ Fin v→ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)
def positive (e w:ℕ):Unit ⊕ Fin w→ℕ :=
  Sum.elim (fun _ => e+1) (fun _ => 1)
theorem binary_sum (u v:ℕ) :
    (∑ i:Fin u ⊕ Fin v,binary u v i)=u:= by
  simp [binary,Fintype.sum_sum_type]
theorem positive_sum (e w:ℕ) :
    (∑ i:Unit ⊕ Fin w,positive e w i)=e+1+w:= by
  simp [positive,Fintype.sum_sum_type]
theorem binary_le_one (u v:ℕ) (i:Fin u ⊕ Fin v) :
    binary u v i≤1:= by
  cases i with
  | inl j => exact le_rfl
  | inr j => exact Nat.zero_le _
theorem one_le_positive (e w:ℕ) (i:Unit ⊕ Fin w) :
    1≤positive e w i:= by
  cases i with
  | inl j =>
    change 1≤e+1
    omega
  | inr j => exact le_rfl
theorem binary_positive_witness (u v e w b T q p:ℕ)
    (hpq:p≤q) (hq:q=5*u+2*v) (hb:b=3*u+v)
    (hp:p=3*e+4*w+4) (hT:T=2*e+3*w+3) :
    Witness b T q p:= by
  classical
  have hunit:Fintype.card Unit=1:= by decide
  apply LocalPathWitness.witness_of_paths (binary u v) (positive e w) b T q p hpq
  · simp only [index_card,binary_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  · simp only [index_card,positive_sum,Fintype.card_sum,hunit,Fintype.card_fin]
    omega
  · rw [factor_card]
    simp only [binary_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  · rw [factor_card]
    simp only [positive_sum,Fintype.card_sum,hunit,Fintype.card_fin]
    omega
  · intro i j
    have hz:binary u v i-positive e w j=0 :=
      Nat.sub_eq_zero_of_le ((binary_le_one u v i).trans (one_le_positive e w j))
    rw [hz]
    exact Nat.zero_le _
  · have hz (i:Fin u ⊕ Fin v) (j:Unit ⊕ Fin w) :
        binary u v i-positive e w j=0 :=
      Nat.sub_eq_zero_of_le ((binary_le_one u v i).trans (one_le_positive e w j))
    simp only [hz,Finset.sum_const_zero,Nat.zero_le]
theorem unequal_gate (b T q p:ℕ) (h:NarrowChart b T q p)
    (hu:UnequalFloor T p):Witness b T q p:= by
  let u:ℕ:= (A b q).toNat
  let v:ℕ:= (G b q).toNat
  let e:ℕ:= (rightR T p-rightJ T p).toNat
  let w:ℕ:= (rightJ T p-1).toNat
  have hu0:0≤A b q:= le_of_lt h.left_pos
  have hv0:0≤G b q:= le_of_lt h.positive_G
  have he0:0≤rightR T p-rightJ T p:= sub_nonneg.mpr hu.2
  have hw0:0≤rightJ T p-1:= by have hh:= hu.1; omega
  have hU:(u:ℤ)=A b q:= Int.toNat_of_nonneg hu0
  have hV:(v:ℤ)=G b q:= Int.toNat_of_nonneg hv0
  have hE:(e:ℤ)=rightR T p-rightJ T p:= Int.toNat_of_nonneg he0
  have hW:(w:ℤ)=rightJ T p-1:= Int.toNat_of_nonneg hw0
  have hqz:(q:ℤ)=5*(u:ℤ)+2*(v:ℤ):= by
    rw [hU,hV]
    exact (signed_identities b T q p).1
  have hbz:(b:ℤ)=3*(u:ℤ)+(v:ℤ):= by
    rw [hU,hV]
    exact (signed_identities b T q p).2.1
  have hpz:(p:ℤ)=3*(e:ℤ)+4*(w:ℤ)+4:= by
    rw [hE,hW]
    unfold rightJ rightV rightR
    ring
  have hTz:(T:ℤ)=2*(e:ℤ)+3*(w:ℤ)+3:= by
    rw [hE,hW]
    unfold rightJ rightV rightR
    ring
  exact binary_positive_witness u v e w b T q p h.owners_le
    (by exact_mod_cast hqz) (by exact_mod_cast hbz)
    (by exact_mod_cast hpz) (by exact_mod_cast hTz)
theorem exact_of_four_gates
    (outside:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
        ComplexWitness b c (expected b c))
    (dense:∀ b T q p:ℕ,NarrowChart b T q p →
      DenseRight T p→Witness b T q p)
    (aligned:∀ b T q p:ℕ,NarrowChart b T q p →
      Aligned T p→Witness b T q p)
    (unbalanced:∀ b T q p:ℕ,NarrowChart b T q p →
      Unbalanced T p→Witness b T q p):H2Exact :=
  PaperAssembly.exact_of_paper_gates ⟨outside,dense,unequal_gate,aligned,unbalanced⟩
end ResearchVerification.Friedland.RectH2.UnequalFloorWitness
end
section
namespace ResearchVerification.Friedland.RectH2.OrderedPathWitness
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
open scoped Nat BigOperators
section Paths
variable {G H:Type} [Fintype G] [Fintype H]
theorem ordered_witness (s:G→ℕ) (t:H→ℕ)
    (b T q p:ℕ) (hpq:p ≤ q)
    (hq:Fintype.card (Index s 1)=q)
    (hp:Fintype.card (Index t 0)=p)
    (hb:Fintype.card (Output s ⊕ Input s)=b)
    (hT:Fintype.card (Output t ⊕ Input t)=T)
    (horder:∀ g h,s g ≤ t h):Witness b T q p:= by
  classical
  have hz (g:G) (h:H):s g-t h=0 :=
    Nat.sub_eq_zero_of_le (horder g h)
  apply LocalPathWitness.witness_of_paths s t b T q p hpq hq hp hb hT
  · intro g h
    rw [hz]
    exact Nat.zero_le _
  · simp only [hz,Finset.sum_const_zero,Nat.zero_le]
theorem reverse_budget (s:G→ℕ) (t:H→ℕ)
    (b T q p:ℕ)
    (hq:Fintype.card (Index s 1)=q)
    (hp:Fintype.card (Index t 0)=p)
    (hb:Fintype.card (Output s ⊕ Input s)=b)
    (hT:Fintype.card (Output t ⊕ Input t)=T)
    (horder:∀ g h,t h ≤ s g) :
    ((∑ g:G, ∑ h:H,(s g-t h):ℕ):ℤ) =
      (p:ℤ)-slack b T q p:= by
  classical
  let U:= ∑ g:G,s g
  let R:= ∑ h:H,t h
  let K:= Fintype.card G
  let J:= Fintype.card H
  let k:= ∑ g:G, ∑ h:H,(s g-t h)
  have hq':q=3*U+2*K:= by
    simpa only [index_card] using hq.symm
  have hp':p=3*R+J:= by
    simpa only [index_card,Nat.add_zero,one_mul] using hp.symm
  have hb':b=2*U+K:= by
    simpa only [factor_card] using hb.symm
  have hT':T=2*R+J:= by
    simpa only [factor_card] using hT.symm
  have hdim:= GroupedPathKernel.grouped_kernel_dimension_of_reverse s t horder
  rw [GroupedPathKernel.grouped_kernel_dimension] at hdim
  change k+K*R=J*U at hdim
  have hdimz:(k:ℤ)+(K:ℤ)*R=(J:ℤ)*U:= by exact_mod_cast hdim
  have hqz:(q:ℤ)=3*(U:ℤ)+2*(K:ℤ):= by exact_mod_cast hq'
  have hpz:(p:ℤ)=3*(R:ℤ)+(J:ℤ):= by exact_mod_cast hp'
  have hbz:(b:ℤ)=2*(U:ℤ)+(K:ℤ):= by exact_mod_cast hb'
  have hTz:(T:ℤ)=2*(R:ℤ)+(J:ℤ):= by exact_mod_cast hT'
  change (k:ℤ)=(p:ℤ)-slack b T q p
  have he:slack b T q p=(p:ℤ)+(K:ℤ)*R-(J:ℤ)*U:= by
    unfold slack
    rw [hqz,hpz,hbz,hTz]
    ring
  rw [he]
  linarith only [hdimz]
theorem reverse_witness (s:G→ℕ) (t:H→ℕ)
    (b T q p:ℕ) (hpq:p ≤ q)
    (hq:Fintype.card (Index s 1)=q)
    (hp:Fintype.card (Index t 0)=p)
    (hb:Fintype.card (Output s ⊕ Input s)=b)
    (hT:Fintype.card (Output t ⊕ Input t)=T)
    (horder:∀ g h,t h ≤ s g)
    (hcap:∀ g h,s g-t h ≤ 3*t h+1)
    (hslack:0 ≤ slack b T q p):Witness b T q p:= by
  classical
  apply LocalPathWitness.witness_of_paths s t b T q p hpq hq hp hb hT hcap
  have he:= reverse_budget s t b T q p hq hp hb hT horder
  have hle:((∑ g:G, ∑ h:H,(s g-t h):ℕ):ℤ) ≤ (p:ℤ):= by
    linarith only [he,hslack]
  exact_mod_cast hle
end Paths
def balanced (d a g:ℕ):Fin a ⊕ Fin g→ℕ :=
  Sum.elim (fun _ => d+1) (fun _ => d)
theorem balanced_sum (d a g:ℕ) :
    (∑ i:Fin a ⊕ Fin g,balanced d a g i)=(d+1)*a+d*g:= by
  simp [balanced,Fintype.sum_sum_type,Nat.mul_comm]
theorem balanced_bounds (d a g:ℕ) (i:Fin a ⊕ Fin g) :
    d ≤ balanced d a g i ∧ balanced d a g i ≤ d+1:= by
  rcases i with i|i
  · change d ≤ d+1 ∧ d+1 ≤ d+1
    omega
  · change d ≤ d ∧ d ≤ d+1
    omega
theorem balanced_floor_witness (d e a g B D b T q p:ℕ)
    (hpq:p ≤ q)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((e+1)*B+e*D)+(B+D))
    (hT:T=2*((e+1)*B+e*D)+(B+D))
    (hfloor:d<e ∨ (e<d ∧ d ≤ 4*e))
    (hslack:0 ≤ slack b T q p):Witness b T q p:= by
  let s:= balanced d a g
  let t:= balanced e B D
  have hq':Fintype.card (Index s 1)=q:= by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp':Fintype.card (Index t 0)=p:= by
    simp only [t,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,
      Nat.add_zero,one_mul]
    exact hp.symm
  have hb':Fintype.card (Output s ⊕ Input s)=b:= by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hb.symm
  have hT':Fintype.card (Output t ⊕ Input t)=T:= by
    rw [factor_card]
    simp only [t,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hT.symm
  rcases hfloor with hlt|⟨hlt,hcap⟩
  · apply ordered_witness s t b T q p hpq hq' hp' hb' hT'
    intro i j
    have hi:= (balanced_bounds d a g i).2
    have hj:= (balanced_bounds e B D j).1
    change balanced d a g i ≤ balanced e B D j
    omega
  · apply reverse_witness s t b T q p hpq hq' hp' hb' hT' ?_ ?_ hslack
    · intro i j
      have hi:= (balanced_bounds d a g i).1
      have hj:= (balanced_bounds e B D j).2
      change balanced e B D j ≤ balanced d a g i
      omega
    · intro i j
      have hi:= (balanced_bounds d a g i).2
      have hj:= (balanced_bounds e B D j).1
      change balanced d a g i-balanced e B D j ≤ 3*balanced e B D j+1
      omega
theorem equal_floor_zero_witness (d a g B D b T q p:ℕ)
    (hpq:p ≤ q)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (hzero:a=0 ∨ B=0) (hslack:0 ≤ slack b T q p) :
    Witness b T q p:= by
  let s:= balanced d a g
  let t:= balanced d B D
  have hq':Fintype.card (Index s 1)=q:= by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp':Fintype.card (Index t 0)=p:= by
    simp only [t,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,
      Nat.add_zero,one_mul]
    exact hp.symm
  have hb':Fintype.card (Output s ⊕ Input s)=b:= by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hb.symm
  have hT':Fintype.card (Output t ⊕ Input t)=T:= by
    rw [factor_card]
    simp only [t,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hT.symm
  rcases hzero with ha|hB
  · apply ordered_witness s t b T q p hpq hq' hp' hb' hT'
    intro i j
    have hj:= (balanced_bounds d B D j).1
    have hi:s i=d:= by
      rcases i with i|i
      · have hz:= i.isLt
        omega
      · rfl
    change s i ≤ t j
    rw [hi]
    exact hj
  · apply reverse_witness s t b T q p hpq hq' hp' hb' hT' ?_ ?_ hslack
    · intro i j
      have hi:= (balanced_bounds d a g i).1
      have hj:t j=d:= by
        rcases j with j|j
        · have hz:= j.isLt
          omega
        · rfl
      change t j ≤ s i
      rw [hj]
      exact hi
    · intro i j
      have hi:= (balanced_bounds d a g i).2
      have hj:= (balanced_bounds d B D j).1
      change balanced d a g i-balanced d B D j ≤ 3*balanced d B D j+1
      omega
theorem global_path_parameters (b c:ℕ) (hb:5 ≤ b)
    (hs:b+2 ≤ c) (hc:c<2*(b-1)) :
    let r:= expected b c
    let u:= 2*b-r
    let k:= 2*r-3*b
    let R:= r-c
    let J:= 3*c-2*r
    0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧
    r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧
    u*J ≤ 2*R*k ∧ 0 ≤ slack b c r r:= by
  dsimp only
  let r:= expected b c
  have hr:3*b*c ≤ (b+c+1)*r:= NarrowStrip.rank_budget b c
  have hrz:3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*(r:ℤ):= by exact_mod_cast hr
  have hrupper:r ≤ 2*b-1:= by
    change expected b c ≤ 2*b-1
    rw [expected_eq]
    apply (ceilDiv_le_iff_le_mul (by omega:0<b+c+1)).mpr
    have he:((2*b-1:ℕ):ℤ)=2*(b:ℤ)-1:= by omega
    have hgap:= mul_nonneg (by positivity:0 ≤ (b:ℤ)+1)
      (by omega:0 ≤ 2*(b:ℤ)-1-(c:ℤ))
    have hz:3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*(2*(b:ℤ)-1):= by
      nlinarith only [hgap]
    rw [← he] at hz
    exact_mod_cast hz
  have hrc:c<r:= by
    by_contra! hh
    have hm:= mul_le_mul_of_nonneg_left
      (by exact_mod_cast hh:(r:ℤ) ≤ (c:ℤ))
      (by positivity:0 ≤ (b:ℤ)+c+1)
    have hg:= mul_pos (by omega:0<(c:ℤ))
      (by omega:0<2*(b:ℤ)-c-1)
    nlinarith only [hrz,hm,hg]
  have hmin:¬ 3*b*c ≤ (b+c+1)*(r-1):= by
    intro h
    have hh:expected b c ≤ r-1:= by
      rw [expected_eq]
      exact (ceilDiv_le_iff_le_mul (by omega:0<b+c+1)).mpr h
    change r ≤ r-1 at hh
    omega
  have hminz:((b:ℤ)+c+1)*((r:ℤ)-1)<3*(b:ℤ)*c:= by
    have hn:= lt_of_not_ge hmin
    have he:((r-1:ℕ):ℤ)=(r:ℤ)-1:= by omega
    have hz:((b:ℤ)+c+1)*((r-1:ℕ):ℤ)<3*(b:ℤ)*c:= by
      exact_mod_cast hn
    rwa [he] at hz
  have hj:2*r<3*c:= by
    by_contra! hh
    have hm:= mul_le_mul_of_nonneg_right
      (by omega:3*(c:ℤ)-2 ≤ 2*((r:ℤ)-1))
      (by positivity:0 ≤ (b:ℤ)+c+1)
    have hg:= mul_nonneg (by positivity:0 ≤ 3*(c:ℤ))
      (by omega:0 ≤ (c:ℤ)-b-2)
    have hg':0<7*(c:ℤ)-2*b-2:= by omega
    nlinarith only [hm,hg,hg',hminz]
  have hk:= NarrowStrip.width_gap_le b c r (by omega) hc hr
  let u:= 2*b-r
  let k:= 2*r-3*b
  let R:= r-c
  let J:= 3*c-2*r
  have huR:u ≤ R:= by dsimp [u,R,k,J]; omega
  have hJk:J ≤ 2*k:= by dsimp [J,k]; omega
  have hratio:u*J ≤ 2*R*k:= by
    calc
      u*J ≤ R*(2*k):= Nat.mul_le_mul huR hJk
      _=2*R*k:= by ring
  have hslack:0 ≤ slack b c r r:= by
    unfold slack
    nlinarith only [hrz]
  change 0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧
    r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧
    u*J ≤ 2*R*k ∧ 0 ≤ slack b c r r
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hratio,hslack⟩ <;>
    dsimp [u,k,R,J] <;> omega
theorem full_owner_witness (b T p:ℕ) (h:Witness b T p p) :
    ComplexWitness b T p:= by
  let e:Fin p ≃ Fin p ⊕ Fin (p-p) :=
    (finCongr (by omega:p=p+(p-p))).trans finSumFinEquiv.symm
  have hown (i:Fin p ⊕ Fin (p-p)):leftOwner i=true:= by
    rcases i with i|i
    · rfl
    · have hi:= i.isLt
      omega
  obtain ⟨x,y,z,hs⟩:= reindex_labels e
    (leftOwner (R:=Fin p) (S:=Fin (p-p))) h
  refine ⟨x,y,z,?_⟩
  intro A
  obtain ⟨u,v,w,ht⟩:= hs A
  refine ⟨u,v,w,?_⟩
  intro i j k
  simpa only [Function.comp_apply,hown,if_true] using ht i j k
theorem euclidean_balanced_counts (u k:ℕ) (hk:0<k) :
    let d:= u/k
    let a:= u%k
    let g:= k-a
    a+g=k ∧ (d+1)*a+d*g=u:= by
  dsimp only
  let d:= u/k
  let a:= u%k
  let g:= k-a
  have ha:a<k:= Nat.mod_lt u hk
  have hcount:a+g=k:= by dsimp [g]; omega
  have hdiv:k*d+a=u:= Nat.div_add_mod u k
  change a+g=k ∧ (d+1)*a+d*g=u
  refine ⟨hcount,?_⟩
  calc
    (d+1)*a+d*g=d*(a+g)+a:= by ring
    _=d*k+a:= by rw [hcount]
    _=u:= by rw [Nat.mul_comm d k,hdiv]
theorem floor_cap_of_ratio (u k R J:ℕ) (hk:0<k) (hJ:0<J)
    (hRatio:u*J ≤ 2*R*k) (he:0<R/J):u/k ≤ 4*(R/J):= by
  let d:= u/k
  let e:= R/J
  have he':0<e:= he
  have h1:d*k ≤ u:= Nat.div_mul_le_self u k
  have h2:R<(e+1)*J:= by
    have hm:= Nat.mod_lt R hJ
    have hd:J*e+R%J=R:= Nat.div_add_mod R J
    nlinarith only [hm,hd]
  have h3:= Nat.mul_le_mul_right J h1
  have h4:= mul_lt_mul_of_pos_right h2 hk
  have hd:d<2*(e+1):= by
    by_contra! hbad
    have h5:= Nat.mul_le_mul_right (k*J) hbad
    nlinarith only [h3,h4,hRatio,h5]
  change d ≤ 4*e
  omega
theorem global_simple_floor_exact (b c:ℕ) (hb:5 ≤ b)
    (hs:b+2 ≤ c) (hc:c<2*(b-1)) :
    let r:= expected b c
    let u:= 2*b-r
    let k:= 2*r-3*b
    let R:= r-c
    let J:= 3*c-2*r
    (u/k<R/J ∨ (R/J<u/k ∧ 0<R/J) ∨
      (u/k=R/J ∧ (u%k=0 ∨ R%J=0))) →
      BoundedWitness b c r:= by
  dsimp only
  let r:= expected b c
  let u:= 2*b-r
  let k:= 2*r-3*b
  let R:= r-c
  let J:= 3*c-2*r
  let d:= u/k
  let e:= R/J
  let a:= u%k
  let g:= k-a
  let B:= R%J
  let D:= J-B
  intro hcase
  change d<e ∨ (e<d ∧ 0<e) ∨
    (d=e ∧ (a=0 ∨ B=0)) at hcase
  have hparams:= global_path_parameters b c hb hs hc
  change 0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧
    r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧
    u*J ≤ 2*R*k ∧ 0 ≤ slack b c r r at hparams
  obtain ⟨_,hk,_,hJ,hq0,hb0,hp0,hT0,hRatio,hSlack⟩:= hparams
  have hl:= euclidean_balanced_counts u k hk
  change a+g=k ∧ (d+1)*a+d*g=u at hl
  have hr:= euclidean_balanced_counts R J hJ
  change B+D=J ∧ (e+1)*B+e*D=R at hr
  have hq:r=3*((d+1)*a+d*g)+2*(a+g):= by
    rw [hl.1,hl.2]
    exact hq0
  have hb':b=2*((d+1)*a+d*g)+(a+g):= by
    rw [hl.1,hl.2]
    exact hb0
  have hp:r=3*((e+1)*B+e*D)+(B+D):= by
    rw [hr.1,hr.2]
    exact hp0
  have hT:c=2*((e+1)*B+e*D)+(B+D):= by
    rw [hr.1,hr.2]
    exact hT0
  have hw:Witness b c r r:= by
    rcases hcase with hlt|⟨hgt,hpos⟩|⟨heq,hzero⟩
    · exact balanced_floor_witness d e a g B D b c r r le_rfl
        hq hb' hp hT (Or.inl hlt) hSlack
    · have hcap:d ≤ 4*e:= floor_cap_of_ratio u k R J hk hJ hRatio hpos
      exact balanced_floor_witness d e a g B D b c r r le_rfl
        hq hb' hp hT (Or.inr ⟨hgt,hcap⟩) hSlack
    · have hp':r=3*((d+1)*B+d*D)+(B+D):= by
        simpa only [heq] using hp
      have hT':c=2*((d+1)*B+d*D)+(B+D):= by
        simpa only [heq] using hT
      exact equal_floor_zero_witness d a g B D b c r r le_rfl
        hq hb' hp' hT' hzero hSlack
  exact bounded_of_complex (full_owner_witness b c r hw)
end ResearchVerification.Friedland.RectH2.OrderedPathWitness
end
section
namespace ResearchVerification.Friedland.RectH2.DenseSupportWitness
open Matrix WeightedMoments PartialTangent LocalParameters
  ConormalElimination DenseInverseLift DenseSupportMoments
open scoped BigOperators
section Chart
variable {G H:Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
theorem spans_of_supports (a:G→ℕ) (b:H→ℕ) {J:Type} [Fintype J]
    (e:Output b ⊕ J ≃ Output a)
    (ha:∀ g,a g≤2) (hb:∀ h,b h≤2)
    (own:Output a→Bool) (hown:∀ o:Output b,own (e (.inl o))=true) :
    Spans (I:=Fin 3) (J:=Input a) (K:=Input b) own:= by
  classical
  let x:Output a→ℂ:= fun n => (((Fintype.equivFin (Output a) n).val+1:ℕ):ℂ)
  let d:Output b→Output a:= fun o => e (.inl o)
  let y:Output b→ℂ:= x ∘ d
  have hx:Function.Injective x:= by
    intro i j he
    apply (Fintype.equivFin (Output a)).injective
    apply Fin.ext
    have hh:(Fintype.equivFin (Output a) i).val+1 =
        (Fintype.equivFin (Output a) j).val+1:= by
      change (((Fintype.equivFin (Output a) i).val+1:ℕ):ℂ) =
        (((Fintype.equivFin (Output a) j).val+1:ℕ):ℂ) at he
      exact_mod_cast he
    omega
  have hn:∀ n,x n≠0:= by
    intro n
    change (((Fintype.equivFin (Output a) n).val+1:ℕ):ℂ)≠0
    exact_mod_cast (Nat.succ_ne_zero (Fintype.equivFin (Output a) n).val)
  have hy:Function.Injective y:= by
    intro i j he
    exact Sum.inl.inj (e.injective (hx he))
  have hny:∀ o,y o≠0:= fun o => hn (d o)
  let P:= support a
  let Q:= (support b).transpose
  let Y:= factor a
  let Z:= factor b
  let z:Output a→Input b→ℂ :=
    fun n k => (e.symm n).elim (fun o => Z o k) (fun _ => 0)
  have hz:rightFactors d z=Z.transpose:= by
    ext k o
    simp only [rightFactors,Matrix.of_apply,z,d,Equiv.symm_apply_apply,
      Sum.elim_inl,Matrix.transpose_apply]
  have hP:P*leftFactors Y=0:= factor_annihilator a
  have hQ:rightFactors d z*Q=0:= by
    rw [hz]
    simpa only [Z,Q,Matrix.transpose_mul,Matrix.transpose_zero] using
      congrArg (fun M:Matrix H (Input b) ℂ => M.transpose) (factor_annihilator b)
  have hL:leftInverse a*leftFactors Y=1:= factor_left_inverse a
  have hR:rightFactors d z*(leftInverse b).transpose=1:= by
    rw [hz]
    simpa only [Z,Matrix.transpose_mul,Matrix.transpose_one] using
      congrArg (fun M:Matrix (Input b) (Input b) ℂ => M.transpose)
        (factor_left_inverse b)
  have hkill:∀ M:Matrix (Output a) (Output b) ℂ,
      P*M=0→M*Q=0→P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0 →
      (P*diagonal (fun n => (x n)⁻¹))*M*
        (diagonal (fun o => (x (d o))⁻¹)*Q)=0→M=0:= by
    intro M h0 h1 h2 h3 h4
    exact reciprocal_cross_kill a b x y ha hb hx hy hn hny M h0 h1 h2 h3 h4
  obtain ⟨eps,_,hspan⟩:= exists_inverse_tangent P Q own d hown x hx hn Y z
    hP hQ (leftInverse a) (leftInverse b).transpose hL hR hkill
  exact ⟨_,Y,z,hspan⟩
theorem witness_of_supports (a:G→ℕ) (b:H→ℕ)
    (B T q p:ℕ) (hpq:p≤q)
    (hq:Fintype.card (Output a)=q) (hp:Fintype.card (Output b)=p)
    (hB:Fintype.card (Input a)=B) (hT:Fintype.card (Input b)=T)
    (ha:∀ g,a g≤2) (hb:∀ h,b h≤2) :
    Witness B T q p:= by
  classical
  have hc:Fintype.card (Output b ⊕ Fin (q-p))=Fintype.card (Output a):= by
    rw [Fintype.card_sum,Fintype.card_fin,hq,hp]
    omega
  let e:Output b ⊕ Fin (q-p) ≃ Output a:= Fintype.equivOfCardEq hc
  let own:Output a→Bool :=
    (leftOwner (R:=Output b) (S:=Fin (q-p))) ∘ e.symm
  have hown (o:Output b):own (e (.inl o))=true:= by
    simp [own,leftOwner]
  have hs:= spans_of_supports a b e ha hb own hown
  let ep:Fin p ≃ Output b :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hp])
  let eR:Fin p ⊕ Fin (q-p) ≃ Output a :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels:own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)):= by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hr:= reindex_labels eR own hs
  rw [hlabels] at hr
  let eJ:Fin B ≃ Input a:= Fintype.equivOfCardEq (by rw [Fintype.card_fin,hB])
  let eK:Fin T ≃ Input b:= Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT])
  exact LocalPathWitness.reindex_axes eJ eK _ hr
end Chart
def smallLengths (u v w:ℕ):Fin u ⊕ (Fin v ⊕ Fin w)→ℕ :=
  Sum.elim (fun _ => 2) (Sum.elim (fun _ => 1) (fun _ => 0))
theorem small_le_two (u v w:ℕ) (i:Fin u ⊕ (Fin v ⊕ Fin w)) :
    smallLengths u v w i≤2:= by
  rcases i with i|i|i
  · exact le_rfl
  · exact Nat.le_succ 1
  · exact Nat.zero_le _
theorem small_input_card (u v w:ℕ) :
    Fintype.card (Input (smallLengths u v w))=2*u+v:= by
  simp only [Input,Fintype.card_sigma,Fintype.card_fin]
  simp [smallLengths,Fintype.sum_sum_type,Nat.mul_comm]
theorem small_output_card (u v w:ℕ) :
    Fintype.card (Output (smallLengths u v w))=3*u+2*v+w:= by
  have H:Fintype.card (Output (smallLengths u v w)) =
      Fintype.card (Input (smallLengths u v w))+
        Fintype.card (Fin u ⊕ (Fin v ⊕ Fin w)):= by
    simp [Output,Input,Fintype.card_sigma,Finset.sum_add_distrib]
  rw [H,small_input_card]
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega
theorem dense_gate (b T q p:ℕ) (h:NarrowChart b T q p)
    (hd:DenseRight T p):Witness b T q p:= by
  have hl0:= h.left_pos
  have hl1:= h.left_small
  unfold leftU at hl0
  unfold leftU leftL at hl1
  have hr0:(3:ℤ)*T≤2*(p:ℤ):= by
    unfold DenseRight rightV rightR at hd
    omega
  let ul:= 2*b-q
  let vl:= 2*q-3*b
  let ur:= 2*T-p
  let vr:= T-2*ur
  let wr:= p-2*T
  have hb:2*ul+vl=b:= by dsimp [ul,vl]; omega
  have hq:3*ul+2*vl=q:= by dsimp [ul,vl]; omega
  have hT:2*ur+vr=T:= by dsimp [ur,vr]; omega
  have hp:3*ur+2*vr+wr=p:= by dsimp [ur,vr,wr]; omega
  apply witness_of_supports (smallLengths ul vl 0) (smallLengths ur vr wr)
    b T q p h.owners_le
  · rw [small_output_card,add_zero]
    exact hq
  · rw [small_output_card]
    exact hp
  · rw [small_input_card]
    exact hb
  · rw [small_input_card]
    exact hT
  · exact small_le_two ul vl 0
  · exact small_le_two ur vr wr
theorem exact_of_three_gates
    (outside:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
        ComplexWitness b c (expected b c))
    (aligned:∀ b T q p:ℕ,NarrowChart b T q p →
      Aligned T p→Witness b T q p)
    (unbalanced:∀ b T q p:ℕ,NarrowChart b T q p →
      Unbalanced T p→Witness b T q p):H2Exact :=
  UnequalFloorWitness.exact_of_four_gates outside dense_gate aligned unbalanced
theorem binary_selected_witness (a g u d b T q p:ℕ)
    (hpos:0<a ∨ g=0) (hpq:p≤q)
    (hq:q=5*a+2*g) (hb:b=3*a+g)
    (hp:p=4*u+d) (hT:T=3*u+d)
    (hbudget:a*d-min g a*min u d≤p):Witness b T q p:= by
  classical
  let s:Fin a ⊕ Fin g→ℕ:= AlignedSingleProduct.binaryLength
  let t:Fin u ⊕ Fin d→ℕ:= AlignedSingleProduct.binaryLength
  have hs:(∑ i:Fin a ⊕ Fin g,s i)=a:= by
    simp [s,AlignedSingleProduct.binaryLength,Fintype.sum_sum_type]
  have ht:(∑ i:Fin u ⊕ Fin d,t i)=u:= by
    simp [t,AlignedSingleProduct.binaryLength,Fintype.sum_sum_type]
  have hq':Fintype.card (Index s 1)=q:= by
    rw [UnequalFloorWitness.index_card,hs]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hp':Fintype.card (Index t 0)=p:= by
    rw [UnequalFloorWitness.index_card,ht]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hb':Fintype.card (Output s ⊕ Input s)=b:= by
    rw [UnequalFloorWitness.factor_card,hs]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hT':Fintype.card (Output t ⊕ Input t)=T:= by
    rw [UnequalFloorWitness.factor_card,ht]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  let f:Fin g→Fin a:= fun i => if hi:i.val<a then ⟨i.val,hi⟩ else ⟨0,by omega⟩
  let l:Fin (min g a)→Fin g:= Fin.castLE (min_le_left _ _)
  let r:Fin (min u d)→Fin u:= Fin.castLE (min_le_left _ _)
  let h:Fin (min u d)→Fin d:= Fin.castLE (min_le_right _ _)
  have hf:Function.Injective (f ∘ l):= by
    intro i j he
    have hi:(l i).val<a:= i.isLt.trans_le (min_le_right _ _)
    have hj:(l j).val<a:= j.isLt.trans_le (min_le_right _ _)
    simp only [Function.comp_apply,f,dif_pos hi,dif_pos hj] at he
    exact Fin.ext (congrArg (fun k:Fin a => k.val) he)
  have hr:Function.Injective r:= fun i j he => Fin.ext
    (congrArg (fun k:Fin u => k.val) he)
  have hh:Function.Injective h:= fun i j he => Fin.ext
    (congrArg (fun k:Fin d => k.val) he)
  have hc:Fintype.card (PolynomialRightChart.Nodes t ⊕ Fin (q-p))=
      Fintype.card (Index s 1):= by
    change Fintype.card (Index t 0 ⊕ Fin (q-p))=Fintype.card (Index s 1)
    rw [Fintype.card_sum,Fintype.card_fin,hp',hq']
    omega
  let e:PolynomialRightChart.Nodes t ⊕ Fin (q-p) ≃ Index s 1 :=
    Fintype.equivOfCardEq hc
  let own:Index s 1→Bool :=
    (leftOwner (R:=PolynomialRightChart.Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hown (o:PolynomialRightChart.Nodes t):own (e (.inl o))=true:= by
    simp [own,leftOwner]
  have hcap:Fintype.card (Fin a)*Fintype.card (Fin d)-
      Fintype.card (Fin (min g a))*Fintype.card (Fin (min u d))≤
        Fintype.card (PolynomialRightChart.Nodes t):= by
    change Fintype.card (Fin a)*Fintype.card (Fin d)-
      Fintype.card (Fin (min g a))*Fintype.card (Fin (min u d))≤Fintype.card (Index t 0)
    rw [hp']
    simpa only [Fintype.card_fin] using hbudget
  have hspan:= AlignedSingleProduct.spans_of_selected_chart f l r h hf hr hh e own hown hcap
  let ep:Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p)=Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp'])
  let eR:Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels:own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)):= by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hspan':= reindex_labels eR own hspan
  rw [hlabels] at hspan'
  let eJ:Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb'])
  let eK:Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT'])
  exact LocalPathWitness.reindex_axes eJ eK _ hspan'
theorem binary_aligned_witness (a g u d b T q p:ℕ)
    (hga:g≤a) (hud:u≤d) (hpq:p≤q)
    (hq:q=5*a+2*g) (hb:b=3*a+g)
    (hp:p=4*u+d) (hT:T=3*u+d)
    (hbudget:a*d-g*u≤p):Witness b T q p:= by
  apply binary_selected_witness a g u d b T q p (by omega) hpq hq hb hp hT
  simpa only [min_eq_left hga,min_eq_left hud] using hbudget
theorem aligned_gate (b T q p:ℕ) (h:NarrowChart b T q p)
    (ha:Aligned T p):Witness b T q p:= by
  let a:= (A b q).toNat
  let g:= (G b q).toNat
  let u:= (B T p).toNat
  let d:= (D T p).toNat
  have ha0:0≤A b q:= le_of_lt h.left_pos
  have hg0:0≤G b q:= le_of_lt h.positive_G
  have hu0:0≤B T p:= le_of_lt ha.1
  have hd0:0≤D T p:= hu0.trans ha.2.2
  have ha':(a:ℤ)=A b q:= Int.toNat_of_nonneg ha0
  have hg':(g:ℤ)=G b q:= Int.toNat_of_nonneg hg0
  have hu':(u:ℤ)=B T p:= Int.toNat_of_nonneg hu0
  have hd':(d:ℤ)=D T p:= Int.toNat_of_nonneg hd0
  have hbudget:= AlignedSingleProduct.aligned_budget b T q p h ha
  change g≤a ∧ u≤d ∧ a*d-g*u≤p at hbudget
  obtain ⟨hga,hud,hcap⟩:= hbudget
  have hqz:(q:ℤ)=5*(a:ℤ)+2*(g:ℤ):= by
    rw [ha',hg']
    exact (signed_identities b T q p).1
  have hbz:(b:ℤ)=3*(a:ℤ)+(g:ℤ):= by
    rw [ha',hg']
    exact (signed_identities b T q p).2.1
  have hpz:(p:ℤ)=4*(u:ℤ)+(d:ℤ):= by
    rw [hu',hd']
    exact (signed_identities b T q p).2.2.1
  have hTz:(T:ℤ)=3*(u:ℤ)+(d:ℤ):= by
    rw [hu',hd']
    exact (signed_identities b T q p).2.2.2.1
  exact binary_aligned_witness a g u d b T q p hga hud h.owners_le
    (by exact_mod_cast hqz) (by exact_mod_cast hbz)
    (by exact_mod_cast hpz) (by exact_mod_cast hTz) hcap
theorem exact_of_two_gates
    (outside:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
        ComplexWitness b c (expected b c))
    (unbalanced:∀ b T q p:ℕ,NarrowChart b T q p →
      Unbalanced T p→Witness b T q p):H2Exact :=
  exact_of_three_gates outside aligned_gate unbalanced
theorem direct_floor_zero_aligned (b c:ℕ) (hb:5≤b)
    (hs:b+2≤c) (hc:c<2*(b-1)) :
    let r:= expected b c
    let u:= 2*b-r
    let k:= 2*r-3*b
    let R:= r-c
    let J:= 3*c-2*r
    u<k→R<J→k-u≤u→R≤J-R→ ComplexWitness b c r:= by
  dsimp only
  let r:= expected b c
  let u:= 2*b-r
  let k:= 2*r-3*b
  let R:= r-c
  let J:= 3*c-2*r
  let g:= k-u
  let d:= J-R
  intro hleft hright hga hRd
  change u<k at hleft
  change R<J at hright
  change g≤u at hga
  change R≤d at hRd
  have hpar:= OrderedPathWitness.global_path_parameters b c hb hs hc
  change 0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧
    r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧
    u*J≤2*R*k ∧ 0 ≤ LocalParameters.slack b c r r at hpar
  obtain ⟨hu,hk,hR,hJ,hq0,hb0,hp0,hT0,_,hS⟩:= hpar
  have hg:u+g=k:= by dsimp [g]; omega
  have hd:R+d=J:= by dsimp [d]; omega
  have hA:(u:ℤ)=LocalParameters.A b r:= by
    unfold LocalParameters.A leftU
    dsimp [u]
    omega
  have hK:(k:ℤ)=leftK b r:= by
    unfold leftK leftL leftU
    dsimp [k]
    omega
  have hG:(g:ℤ)=LocalParameters.G b r:= by
    have he:(g:ℤ)=(k:ℤ)-(u:ℤ):= by dsimp [g]; omega
    rw [he,hK,hA]
    rfl
  have hB:(R:ℤ)=LocalParameters.B c r:= by
    unfold LocalParameters.B rightR
    dsimp [R]
    omega
  have hJz:(J:ℤ)=rightJ c r:= by
    unfold rightJ rightV rightR
    dsimp [J]
    omega
  have hD:(d:ℤ)=LocalParameters.D c r:= by
    have he:(d:ℤ)=(J:ℤ)-(R:ℤ):= by dsimp [d]; omega
    rw [he,hJz,hB]
    rfl
  have he:= (signed_identities b c r r).2.2.2.2
  rw [← hA,← hG,← hB,← hD] at he
  have hcapz:(u:ℤ)*d≤(g:ℤ)*R+r:= by
    linarith only [he,hS]
  have hcap:u*d≤g*R+r:= by exact_mod_cast hcapz
  have hW:Witness b c r r :=
    binary_aligned_witness u g R d b c r r hga hRd le_rfl
      (by omega) (by omega) (by omega) (by omega) (by omega)
  exact OrderedPathWitness.full_owner_witness b c r hW
def DirectSimpleCase (b c:ℕ):Prop :=
  let r:= expected b c
  let u:= 2*b-r
  let k:= 2*r-3*b
  let R:= r-c
  let J:= 3*c-2*r
  (u/k<R/J ∨ (R/J<u/k ∧ 0<R/J) ∨
    (u/k=R/J ∧ (u%k=0 ∨ R%J=0))) ∨
  (u<k ∧ R<J ∧ k-u≤u ∧ R≤J-R)
theorem direct_simple_complex (b c:ℕ) (hb:5≤b)
    (hs:b+2≤c) (hc:c<2*(b-1))
    (hcase:DirectSimpleCase b c):ComplexWitness b c (expected b c):= by
  unfold DirectSimpleCase at hcase
  dsimp only at hcase
  rcases hcase with hfloor|⟨hl,hr,hga,hBd⟩
  · exact complex_of_bounded
      (OrderedPathWitness.global_simple_floor_exact b c hb hs hc hfloor)
  · exact direct_floor_zero_aligned b c hb hs hc hl hr hga hBd
theorem exact_of_remaining_gates
    (outside:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c→ ComplexWitness b c (expected b c))
    (unbalanced:∀ b T q p:ℕ,NarrowChart b T q p →
      Unbalanced T p→Witness b T q p):H2Exact:= by
  apply exact_of_two_gates ?_ unbalanced
  intro b c hb hbc hc hstrip
  by_cases hcase:DirectSimpleCase b c
  · exact direct_simple_complex b c hb (by omega) hc hcase
  · exact outside b c hb hbc hc hstrip hcase
end ResearchVerification.Friedland.RectH2.DenseSupportWitness
end
section
namespace ResearchVerification.Friedland.RectH2.BinaryDetector
open Matrix WeightedMoments ActualPathBlocks TriangularRightChart
theorem five {N:Type} (S:Finset N) (hc:S.card ≤ 5)
    (x w:N→ℂ) (hi:Function.Injective x)
    (h:∀ k:ℕ, k < 5→(∑ i ∈ S, w i * x i ^ k) = 0) :
    ∀ i ∈ S, w i = 0:= by
  classical
  let e:= Fintype.equivFin (↥S)
  have hz:(fun j => w (e.symm j).val) = 0:= by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f:=fun j => x (e.symm j).val) (hi.comp (Subtype.val_injective.comp e.symm.injective))
    intro k
    rw [← Equiv.sum_comp e (fun j => w (e.symm j).val * x (e.symm j).val ^ k.val)]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_coe_sort S (fun i => w i * x i ^ k.val)]
    exact h _ (lt_of_lt_of_le k.isLt (by simpa using hc))
  intro i hS
  simpa using congrFun hz (e ⟨i,hS⟩)
theorem local_zero {N:Type} (S:Finset N) (hc:S.card ≤ 5)
    (x:N→ℂ) (hi:Function.Injective x) (hn:∀ n, x n ≠ 0)
    (d:ℕ) (hd:d ≤ 2) (Y:Fin d→N→ℂ)
    (he:∀ n, (∑ j:Fin d, x n ^ (3*j.val) * Y j n) = 0)
    (h0:∀ j, (∑ n ∈ S, Y j n) = 0)
    (h1:∀ j, (∑ n ∈ S, Y j n * x n) = 0)
    (hm:∀ j, j.val=0→(∑ n ∈ S, Y j n * (x n)⁻¹) = 0) :
    ∀ j, ∀ n ∈ S, Y j n = 0:= by
  interval_cases d
  · intro j
    exact Fin.elim0 j
  · intro j n _
    fin_cases j
    simpa using he n
  · have hz (n:N):Y 0 n = -(x n ^ 3 * Y 1 n):= by
      apply eq_neg_of_add_eq_zero_left
      simpa [Fin.sum_univ_two] using he n
    have h2 (n:N):Y 1 n * x n ^ 2 = -(Y 0 n * (x n)⁻¹):= by
      rw [hz]
      field_simp [hn n]
    have h3 (n:N):Y 1 n * x n ^ 3 = -Y 0 n:= by rw [hz]; ring
    have h4 (n:N):Y 1 n * x n ^ 4 = -(Y 0 n * x n):= by rw [hz]; ring
    have hv:∀ n ∈ S, Y 1 n = 0:= by
      apply five S hc x _ hi
      intro k hk
      interval_cases k
      · simpa using h0 1
      · simpa using h1 1
      · simp only [h2, Finset.sum_neg_distrib, hm 0 rfl, neg_zero]
      · simp only [h3, Finset.sum_neg_distrib, h0, neg_zero]
      · simp only [h4, Finset.sum_neg_distrib, h1, neg_zero]
    intro j n hS
    fin_cases j
    · simp [hz n, hv n hS]
    · exact hv n hS
variable {B L:Type} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
def owner (f:L→B) (n:Nodes B L):= Sum.elim id f n.1
def fibre (f:L→B) (b:B):= Finset.univ.filter (fun n:Nodes B L => b=owner f n)
def tag:Nodes B L→Fin 4 ⊕ Unit
  | ⟨.inl _,i⟩ => .inl i
  | ⟨.inr _,_⟩ => .inr ()
omit [DecidableEq L] in
theorem small (f:L→B) (hf:Function.Injective f) (b:B) :
    (fibre f b).card ≤ 5:= by
  have hin:Set.InjOn (tag (B:=B) (L:=L)) ↑(fibre f b):= by
    intro n hn m hm h
    have ho:owner f n = owner f m :=
      (Finset.mem_filter.mp hn).2.symm.trans (Finset.mem_filter.mp hm).2
    rcases n with ⟨b₁|l₁,i⟩ <;> rcases m with ⟨b₂|l₂,j⟩
    · change b₁=b₂ at ho
      subst b₂
      have hij:i=j:= Sum.inl.inj h
      subst j
      rfl
    · cases h
    · cases h
    · have hl:= hf (show f l₁ = f l₂ from ho)
      subst l₂
      have hij:i=j:= Subsingleton.elim (α:=Fin 1) _ _
      subst j
      rfl
  rw [← Finset.card_image_of_injOn hin]
  exact le_trans (Finset.card_le_univ _) (by simp)
def share (f:L→B) (b:B) (l:L):ℂ:= if b=f l then 1 else 0
abbrev t (B L:Type):B ⊕ L→ℕ:= lengths
omit [Fintype B] [Fintype L] in
theorem pick (f:L→B) (b:B) (x:Nodes B L→ℂ) (hn:∀ n,x n ≠ 0)
    (n:Nodes B L) :
    columns (t B L) 0 x (weights (share f)) n ⟨.inl b,(0:Fin 1)⟩ =
    if b=owner f n then 1 else 0:= by
  change weights (share f) n (.inl b) * (x n)⁻¹ * x n ^ 1 = _
  rw [pow_one,mul_assoc,inv_mul_cancel₀ (hn n),mul_one]
  rcases n with ⟨b|l,i⟩ <;> rfl
variable {G:Type} [Fintype G] [DecidableEq G]
theorem first_zero (s:G→ℕ) (X:Matrix (Input s) (Output (t B L)) ℂ)
    (hX:paired s (t B L) X=0) (g:G) (j:Fin (s g)) (hj:j.val=0) (b:B) :
    X ⟨g,j⟩ (low (t B L) ⟨.inl b,(0:Fin 1)⟩)=0:= by
  have h:= congrFun ((paired_zero_iff _ _ X).mp hX g (.inl b)) ((0:Fin 1),0)
  rw [CanonicalMatrix.action] at h
  have hg:0 < s g:= by omega
  have hje:j=⟨0,hg⟩:= Fin.ext hj
  subst j
  simpa [CanonicalMatrix.pad, hg, block, low] using h
theorem inject (s:G→ℕ) (hs:∀ g, s g ≤ 2)
    (f:L→B) (hf:Function.Injective f)
    (x:Nodes B L→ℂ) (hn:∀ n,x n ≠ 0) (hi:Function.Injective x)
    (V:Matrix (Nodes B L) (Nodes B L) ℂ)
    (hV:V * evaluation (t B L) 0 x (weights (share f)) = 1)
    (X:Matrix (Input s) (Output (t B L)) ℂ) (hX:paired s (t B L) X=0)
    (hE:∀ g n, DiagonalEvaluation.diagonalArray s (t B L) x
       (projection (t B L) 0 V) X g n = 0):X=0:= by
  let T:= t B L
  let C:= columns T 0 x (weights (share f))
  let M:= X * projection T 0 V
  have hz:M * C = 0:= by
    dsimp only [M, C]
    rw [Matrix.mul_assoc, moment_zero _ _ _ _ _ hV,Matrix.mul_zero]
  have h₁:M * diagonal x * C = 0:= by
    dsimp only [M,C]
    rw [Matrix.mul_assoc X,Matrix.mul_assoc X,moment_one _ _ _ _ _ hV,Matrix.mul_zero]
  let Q:Matrix (Output T) (Input T) ℂ:= fun o i => if o = low T i then 1 else 0
  have hm:M * diagonal (fun n => (x n)⁻¹) * C =
      X * Q:= by
    dsimp only [M,C]
    rw [Matrix.mul_assoc X,Matrix.mul_assoc X,moment_inverse _ _ _ _ _ hV hn]
  have hM:M=0:= by
    ext ⟨g,j⟩ n
    let b:= owner f n
    let i:Input T:= ⟨.inl b,(0:Fin 1)⟩
    have hc (m):C m i = if b=owner f m then 1 else 0:= pick f b x hn m
    refine local_zero (fibre f b) (small f hf b) x hi hn _ (hs g)
      (fun a => M ⟨g,a⟩) (hE g) ?_ ?_ ?_ j n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    · intro a
      have h:= congrArg (fun A:Matrix (Input s) (Input T) ℂ => A ⟨g,a⟩ i) hz
      simpa only [Matrix.mul_apply,Matrix.zero_apply,hc,mul_ite,mul_one,mul_zero,
        fibre,Finset.sum_filter] using h
    · intro a
      have h:= congrArg (fun A:Matrix (Input s) (Input T) ℂ => A ⟨g,a⟩ i) h₁
      simp only [Matrix.mul_apply (N:=C),Matrix.mul_diagonal] at h
      simpa only [Matrix.zero_apply,hc,mul_ite,
        mul_one,mul_zero,fibre,Finset.sum_filter] using h
    · intro a ha
      have h:= congrArg (fun A:Matrix (Input s) (Input T) ℂ => A ⟨g,a⟩ i) hm
      have he:X ⟨g,a⟩ (low T i) = 0:= first_zero s X hX g a ha b
      simp only [Matrix.mul_apply (N:=C), Matrix.mul_diagonal, Matrix.mul_apply (M:=X) (N:=Q)] at h
      simpa [Q,hc,mul_ite,fibre,Finset.sum_filter,he] using h
  let R:= (evaluation T 0 x (weights (share f))).submatrix id (rowIndex T 0)
  have hp:projection T 0 V * R = 1:= by
    ext o p
    change (V * evaluation T 0 x (weights (share f))) (rowIndex T 0 o) (rowIndex T 0 p) = _
    rw [hV]
    simp only [Matrix.one_apply,(row_injective T 0).eq_iff]
  calc
    X = M * R:= by dsimp only [M]; rw [Matrix.mul_assoc,hp,Matrix.mul_one]
    _ = 0:= by rw [hM,Matrix.zero_mul]
open ActualSupportRank PolynomialRightChart RegularRightChart ActualGenericCompletion MvPolynomial
theorem regular (s:G→ℕ) (hs:∀ g, s g ≤ 2)
    (f:L→B) (hf:Function.Injective f) :
    ∃ p:Param (t B L)→ℂ, eval p (regularPoly (t B L))≠0 ∧
      ∀ A:Residual s (t B L), (∀ n,canonicalColumns s (t B L) p n A=0)→A=0:= by
  let T:= t B L
  obtain ⟨x,hn,hcube,_⟩:= LagrangeRightChart.exists_global_nodes T
  have hi:Function.Injective x:= fun _ _ h => hcube (congrArg (· ^ 3) h)
  let y:= fun b i => x (highNode b i)
  let z:= fun l => x (lowNode l)
  have hy (b:B):Function.Injective (y b):= by
    intro i j h
    have h':= hi h
    exact Fin.ext (congrArg (fun n:Nodes B L => n.2.val) h')
  have he:nodes y z=x:= by
    funext n
    rcases n with ⟨b|l,i⟩
    · rfl
    · have hh:i=0:= Subsingleton.elim (α:=Fin 1) _ _
      subst i
      rfl
  obtain ⟨V,hV⟩:= exists_inverse y z (share f) hy (fun _ _ => hn _) (fun _ => hn _)
  unfold chart at hV
  rw [he] at hV
  let p:Param T→ℂ:= Sum.elim x (fun q => weights (share f) q.1 q.2)
  have hv:V * evaluation T 0 (node T p) (weight T p)=1:= hV
  have hp:eval p (regularPoly T)≠0:= (regular_iff T p).mpr
    ⟨hn,hi,Matrix.det_ne_zero_of_left_inverse hv⟩
  have hI:V=canonicalInverse T p:= canonical_unique T p hp V hv
  refine ⟨p,hp,?_⟩
  intro A hA
  apply Subtype.ext
  apply inject s hs f hf x hn hi V hV A.val A.property
  intro g n
  rw [hI]
  exact congrFun (hA n) g
end ResearchVerification.Friedland.RectH2.BinaryDetector
namespace ResearchVerification.Friedland.RectH2.ActualGenericCompletion
open ActualSupportRank RegularRightChart PolynomialRightChart MvPolynomial
def HasDetector {G H:Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (s:G→ℕ) (t:H→ℕ):Prop :=
  ∃ p:Param t→ℂ, eval p (regularPoly t)≠0 ∧
    ∀ A:Residual s t, (∀ n,canonicalColumns s t p n A=0)→A=0
end ResearchVerification.Friedland.RectH2.ActualGenericCompletion
namespace ResearchVerification.Friedland.RectH2.ActualGenericCompletion
open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart MvPolynomial
section Actual
variable {G H:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]
theorem minimum_injective_of_detector (s:G→ℕ) (t:H→ℕ)
    (hchart:ActualGenericCompletion.HasDetector s t)
    (p:Param t→ℂ)
    (hmin:∀ q:Param t→ℂ, eval q (regularPoly t)≠0 →
      ∀ S:Finset (Nodes t),
        finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S) ≤
        finrank ℂ (SupportDimension.supported (canonicalColumns s t q) S)) :
    ∀ A:Residual s t, (∀ n,canonicalColumns s t p n A=0)→A=0:= by
  obtain ⟨q,hq,hdet⟩:= hchart
  have H:= hmin q hq ∅
  rw [SupportDimension.supported_empty _ hdet,finrank_bot] at H
  have he:SupportDimension.supported (canonicalColumns s t p) ∅=⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero H)
  intro A hA
  have hmem:A ∈ SupportDimension.supported (canonicalColumns s t p) ∅ :=
    fun n _ => hA n
  rw [he] at hmem
  simpa only [Submodule.mem_bot] using hmem
theorem exists_actual_scalar_tests_of_detector (s:G→ℕ) (t:H→ℕ)
    (hchart:ActualGenericCompletion.HasDetector s t)
    (hdim:finrank ℂ (Residual s t)≤Fintype.card (Nodes t)) :
    ∃ p:Param t→ℂ, eval p (regularPoly t)≠0 ∧
      ∃ ell:Nodes t→Module.Dual ℂ (G→ℂ),
        ∀ A:Residual s t, (∀ n,ell n (canonicalColumns s t p n A)=0)→A=0:= by
  classical
  obtain ⟨p,hp,hmin⟩:= exists_common_minimum s t
  let f (k:ℕ):ℕ :=
    if h:∃ S:Finset (Nodes t), S.card=k then
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) (Classical.choose h))
    else 0
  have hsym (S:Finset (Nodes t)) :
      finrank ℂ (SupportDimension.supported (canonicalColumns s t p) S)=f S.card:= by
    have he:∃ T:Finset (Nodes t), T.card=S.card:= ⟨S,rfl⟩
    dsimp only [f]
    rw [dif_pos he]
    exact minimum_symmetry s t p hp hmin S (Classical.choose he)
      (Classical.choose_spec he).symm
  exact ⟨p,hp,DiagonalCompletion.symmetric_diagonal_completion
    (canonicalColumns s t p) f (minimum_injective_of_detector s t hchart p hmin) hdim hsym⟩
end Actual
end ResearchVerification.Friedland.RectH2.ActualGenericCompletion
namespace ResearchVerification.Friedland.RectH2.JointEvaluationChart
open Matrix Module WeightedMoments PolynomialRightChart
  ActualSupportRank RegularRightChart ActualGenericCompletion
  SharedWeightOpen LeftRankOpen MvPolynomial
open scoped BigOperators
section Chart
variable {G H J:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]
theorem exists_joint_chart_of_detector [Fintype J] (s:G→ℕ) (t:H→ℕ)
    (e:Nodes t ⊕ J ≃ Index s 1)
    (hchart:ActualGenericCompletion.HasDetector s t)
    (hdim:finrank ℂ (Residual s t)≤Fintype.card (Nodes t)) :
    ∃ p:Param t→ℂ, eval p (regularPoly t)≠0 ∧
      ∃ z:Nodes t ⊕ J→ℂ, Function.Injective z ∧
        (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=node t p i) ∧
      ∃ a:Alpha (Nodes t) J G→ℂ,
      ∃ V:Matrix (Index s 1) (Index s 1) ℂ,
        V*evaluation s 1 (z ∘ e.symm) (leftAlpha s e a)=1 ∧
        (LeftStackedRank.leftStack s (z ∘ e.symm) V).rank =
          2*Fintype.card (Output s) ∧
        LinearMap.ker (LeftStackedRank.leftStack s (z ∘ e.symm) V).mulVecLin =
          LinearMap.range (columns s 1 (z ∘ e.symm) (leftAlpha s e a)).mulVecLin ∧
        LinearMap.ker (RightStackedRank.rightStack t (node t p) (weight t p)).mulVecLin =
          LinearMap.range (projection t 0 (canonicalInverse t p)).transpose.mulVecLin ∧
        (∀ X:Residual s t,
          (∀ i:Nodes t, (columns s 1 z (fun n g => a (n,g)) * X.val *
            projection t 0 (canonicalInverse t p)) (.inl i) i=0)→X=0):= by
  classical
  obtain ⟨p,hp,ell,hell⟩:= exists_actual_scalar_tests_of_detector s t hchart hdim
  obtain ⟨hn,hi,_⟩:= (regular_iff t p).mp hp
  obtain ⟨z,hzi,hzn,hze⟩:= extend_nodes (J:=J) (node t p) hi hn
  obtain ⟨Q,hQ,hleft⟩:= exists_left_rank_open s e z hzi hzn
  obtain ⟨a,ha,hsep⟩:= exists_weights_with_open (residualBasis s t)
    (canonicalColumns s t p) ell hell Q hQ
  obtain ⟨V,hV,hr⟩:= hleft a ha
  refine ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,?_,?_,?_⟩
  · exact exact_generic_left_kernel s (z ∘ e.symm) (leftAlpha s e a) V hV hr
  · exact RightStackedRank.exact_right_kernel t (node t p) (weight t p)
      (canonicalInverse t p) (Equiv.refl (Nodes t)) (canonical_left_inverse t p hp)
  · intro X hX
    apply hsep X
    intro i
    rw [← shared_diagonal s t p z hze hn a X i]
    exact hX i
end Chart
end ResearchVerification.Friedland.RectH2.JointEvaluationChart
namespace ResearchVerification.Friedland.RectH2.ResidualFactorization
open Matrix Module WeightedMoments
section Actual
variable {G H N O:Type} [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
  [Fintype O] [DecidableEq O]
theorem exists_residual_elimination_chart_of_detector {J:Type} [Fintype J]
    (s:G→ℕ) (t:H→ℕ)
    (e:PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (hchart:ActualGenericCompletion.HasDetector s t)
    (hdim:finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t)) :
    ∃ p:PolynomialRightChart.Param t→ℂ,
      MvPolynomial.eval p (RegularRightChart.regularPoly t)≠0 ∧
      ∃ z:PolynomialRightChart.Nodes t ⊕ J→ℂ, Function.Injective z ∧
        (∀ i,z i≠0) ∧ (∀ i,z (.inl i)=PolynomialRightChart.node t p i) ∧
      ∃ a:SharedWeightOpen.Alpha (PolynomialRightChart.Nodes t) J G→ℂ,
      ∃ V:Matrix (Index s 1) (Index s 1) ℂ,
        V*evaluation s 1 (z ∘ e.symm) (LeftRankOpen.leftAlpha s e a)=1 ∧
        (LeftStackedRank.leftStack s (z ∘ e.symm) V).rank =
          2*Fintype.card (Output s) ∧
        ∀ M:Matrix (Index s 1) (PolynomialRightChart.Nodes t) ℂ,
          LeftStackedRank.leftStack s (z ∘ e.symm) V*M=0 →
          RightStackedRank.rightStack t (PolynomialRightChart.node t p)
            (PolynomialRightChart.weight t p)*M.transpose=0 →
          projection s 1 V*
            LaurentProjection.laurentWeight (z ∘ e.symm)
              (PolynomialRightChart.node t p) M*
            columns t 0 (PolynomialRightChart.node t p)
              (PolynomialRightChart.weight t p)=0 →
          (∀ j:PolynomialRightChart.Nodes t,M (e (.inl j)) j=0) →
          M=0:= by
  classical
  obtain ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,hL,hR,hsep⟩ :=
    JointEvaluationChart.exists_joint_chart_of_detector s t e hchart hdim
  have hW:= RegularRightChart.canonical_left_inverse t p hp
  have hn:= ((RegularRightChart.regular_iff t p).mp hp).1
  refine ⟨p,hp,z,hzi,hzn,hze,a,V,hV,hr,?_⟩
  intro M hPM hQM hproj hdiag
  apply residual_zero_of_projection_and_diagonal s t (z ∘ e.symm)
    (PolynomialRightChart.node t p) (LeftRankOpen.leftAlpha s e a)
    (PolynomialRightChart.weight t p) V (RegularRightChart.canonicalInverse t p)
    hV hW (fun i => hzn (e.symm i)) hn hL hR (fun j => e (.inl j))
    _ M hPM hQM hproj hdiag
  intro X hX
  apply hsep X
  intro j
  rw [← diagonal_reindex s t e z a (RegularRightChart.canonicalInverse t p) X.val j]
  exact hX j
end Actual
end ResearchVerification.Friedland.RectH2.ResidualFactorization
namespace ResearchVerification.Friedland.RectH2.LocalPathWitness
open Matrix Module WeightedMoments PartialTangent ChartFactorBases
  ConormalElimination ConormalFiniteLift
open scoped BigOperators
section Chart
variable {G H J:Type} [Fintype G] [Fintype H] [Fintype J]
  [DecidableEq G] [DecidableEq H]
theorem spans_of_joint_path_chart_of_detector (s:G→ℕ) (t:H→ℕ)
    (e:PolynomialRightChart.Nodes t ⊕ J ≃ Index s 1)
    (own:Index s 1→Bool)
    (hown:∀ o:PolynomialRightChart.Nodes t,own (e (.inl o))=true)
    (hchart:ActualGenericCompletion.HasDetector s t)
    (hdim:finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t)) :
    Spans (I:=Fin 3) (J:=Output s ⊕ Input s) (K:=Output t ⊕ Input t) own:= by
  classical
  obtain ⟨p,hp,z,hzi,hzn,hze,a,W,hW,_,hsep⟩ :=
    ResidualFactorization.exists_residual_elimination_chart_of_detector s t e hchart hdim
  let x:Index s 1→ℂ:= z ∘ e.symm
  let beta:= PolynomialRightChart.weight t p
  let y:= PolynomialRightChart.node t p
  let d:PolynomialRightChart.Nodes t→Index s 1:= fun o => e (.inl o)
  let P:= projection s 1 W
  let Q:= columns t 0 y beta
  have hx:Function.Injective x:= hzi.comp e.symm.injective
  have hn:∀ n,x n≠0:= fun n => hzn (e.symm n)
  have hxy:x ∘ d=y:= by
    funext o
    simpa only [x,d,Function.comp_apply,Equiv.symm_apply_apply,y] using hze o
  obtain ⟨Y,L,hPY,hLY⟩ :=
    left_factors s x (LeftRankOpen.leftAlpha s e a) W hW
  obtain ⟨Z,R,hZQ,hZR⟩:= right_factors t y beta
    (RegularRightChart.canonicalInverse t p)
    (RegularRightChart.canonical_left_inverse t p hp)
  let zfull:Index s 1→(Output t ⊕ Input t)→ℂ :=
    fun n k => (e.symm n).elim (fun o => Z k o) (fun _ => 0)
  have hZ:rightFactors d zfull=Z:= by
    ext k o
    simp only [rightFactors,Matrix.of_apply,zfull,d,Equiv.symm_apply_apply,Sum.elim_inl]
  have hP:P*leftFactors Y=0:= hPY
  have hQ:rightFactors d zfull*Q=0:= by rw [hZ]; exact hZQ
  have hL:L*leftFactors Y=1:= hLY
  have hR:rightFactors d zfull*R=1:= by rw [hZ]; exact hZR
  have hkill:∀ M:Matrix (Index s 1) (PolynomialRightChart.Nodes t) ℂ,
      P*M=0→M*Q=0→P*diagonal x*M=0 →
      M*diagonal (x ∘ d)*Q=0 →
      P*LaurentProjection.laurentWeight x (x ∘ d) M*Q=0 →
      (∀ o,M (d o) o=0)→M=0:= by
    intro M h0 h1 h2 h3 h4 h5
    rw [hxy] at h3 h4
    obtain ⟨hLeft,hRight⟩:= moment_to_stacks s t x y beta W M h0 h2 h1 h3
    exact hsep M hLeft hRight h4 h5
  obtain ⟨eps,_,hspan⟩:= exists_actual_tangent P Q own d hown x hx hn
    Y zfull hP hQ L R hL hR hkill
  exact ⟨_,Y,zfull,hspan⟩
end Chart
section Local
variable {G H:Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
theorem witness_of_paths_of_detector (s:G→ℕ) (t:H→ℕ)
    (b T q p:ℕ) (hpq:p≤q)
    (hq:Fintype.card (Index s 1)=q)
    (hp:Fintype.card (Index t 0)=p)
    (hb:Fintype.card (Output s ⊕ Input s)=b)
    (hT:Fintype.card (Output t ⊕ Input t)=T)
    (hchart:ActualGenericCompletion.HasDetector s t)
    (hbudget:(∑ g:G, ∑ h:H, (s g - t h)) ≤ p) :
    Witness b T q p:= by
  classical
  have hd:finrank ℂ (ActualSupportRank.Residual s t)≤
      Fintype.card (PolynomialRightChart.Nodes t):= by
    change finrank ℂ (LinearMap.ker (GroupedPathKernel.pairedLin s t))≤
      Fintype.card (Index t 0)
    rw [GroupedPathKernel.grouped_kernel_dimension,hp]
    exact hbudget
  have hc:Fintype.card (PolynomialRightChart.Nodes t ⊕ Fin (q-p)) =
      Fintype.card (Index s 1):= by
    change Fintype.card (Index t 0 ⊕ Fin (q-p))=Fintype.card (Index s 1)
    rw [Fintype.card_sum,Fintype.card_fin,hp,hq]
    omega
  let e:PolynomialRightChart.Nodes t ⊕ Fin (q-p) ≃ Index s 1 :=
    Fintype.equivOfCardEq hc
  let own:Index s 1→Bool :=
    (leftOwner (R:=PolynomialRightChart.Nodes t) (S:=Fin (q-p))) ∘ e.symm
  have hown (o:PolynomialRightChart.Nodes t):own (e (.inl o))=true:= by
    simp [own,leftOwner]
  have hs:= spans_of_joint_path_chart_of_detector s t e own hown hchart hd
  let ep:Fin p ≃ PolynomialRightChart.Nodes t :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin p) = Fintype.card (Index t 0)
      rw [Fintype.card_fin,hp])
  let eR:Fin p ⊕ Fin (q-p) ≃ Index s 1 :=
    (ep.sumCongr (Equiv.refl (Fin (q-p)))).trans e
  have hlabels:own ∘ eR=leftOwner (R:=Fin p) (S:=Fin (q-p)):= by
    funext n
    cases n <;> simp [own,eR,leftOwner]
  have hr:= reindex_labels eR own hs
  rw [hlabels] at hr
  let eJ:Fin b ≃ Output s ⊕ Input s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hb])
  let eK:Fin T ≃ Output t ⊕ Input t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hT])
  exact reindex_axes eJ eK _ hr
end Local
end ResearchVerification.Friedland.RectH2.LocalPathWitness
namespace ResearchVerification.Friedland.RectH2.BinaryDetector
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness
theorem one_zero_witness (a g B D b c r:ℕ) (hf:D ≤ B)
    (hq:r=3*(2*a+g)+2*(a+g))
    (hb:b=2*(2*a+g)+(a+g))
    (hp:r=3*B+(B+D))
    (hc:c=2*B+(B+D))
    (hsl:0 ≤ slack b c r r):Witness b c r r:= by
  let s:= balanced 1 a g
  let v:= balanced 0 B D
  have hq':Fintype.card (Index s 1)=r:= by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have hp':Fintype.card (Index v 0)=r:= by
    simp only [v,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have hb':Fintype.card (Output s ⊕ Input s)=b:= by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have hc':Fintype.card (Output v ⊕ Input v)=c:= by
    rw [factor_card]
    simp only [v,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have horder (i j):v j ≤ s i :=
    (balanced_bounds 0 B D j).2.trans (balanced_bounds 1 a g i).1
  apply LocalPathWitness.witness_of_paths_of_detector s v b c r r le_rfl hq' hp' hb' hc'
  · exact regular s (fun i => (balanced_bounds 1 a g i).2)
      (Fin.castLE hf) (fun _ _ he => Fin.ext (congrArg (fun i:Fin B => i.val) he))
  · have he:= reverse_budget s v b c r r hq' hp' hb' hc' horder
    omega
theorem global_one_zero (b c:ℕ) (hb:5≤b) (hs:b+2≤c) (hc:c<2*(b-1)) :
    let r:= expected b c
    let u:= 2*b-r
    let k:= 2*r-3*b
    let R:= r-c
    let J:= 3*c-2*r
    k ≤ u→R < J→ ComplexWitness b c r:= by
  intro r u k R J hku hRJ
  obtain ⟨_,hk,_,hJ,hq,hb',hp,hc',hm,hsl⟩:= global_path_parameters b c hb hs hc
  change u*J ≤ 2*R*k at hm
  change 0<k at hk
  change 0<J at hJ
  have hD:J ≤ 2*R:= by
    by_contra! he
    nlinarith [Nat.mul_le_mul_right J hku, Nat.mul_lt_mul_of_pos_right he hk]
  have hU:u < 2*k:= by
    by_contra! he
    nlinarith [Nat.mul_le_mul_right J he, Nat.mul_lt_mul_of_pos_right hRJ hk]
  change r=3*u+2*k at hq
  change b=2*u+k at hb'
  change r=3*R+J at hp
  change c=2*R+J at hc'
  apply full_owner_witness
  exact one_zero_witness (u-k) (2*k-u) R (J-R) b c r
    (by omega) (by omega) (by omega) (by omega) (by omega) hsl
theorem all_unequal (b c:ℕ) (hb:5≤b) (hs:b+2≤c) (hc:c<2*(b-1)) :
    let r:= expected b c
    let u:= 2*b-r
    let k:= 2*r-3*b
    let R:= r-c
    let J:= 3*c-2*r
    u/k ≠ R/J→BoundedWitness b c r:= by
  intro r u k R J hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact global_simple_floor_exact b c hb hs hc (.inl h)
  · by_cases hp:0<R/J
    · exact global_simple_floor_exact b c hb hs hc (.inr (.inl ⟨h,hp⟩))
    have hku:k ≤ u:= le_of_not_gt (by
      intro hl
      have e:= Nat.div_eq_of_lt hl
      exact Nat.not_lt_zero _ (h.trans_eq e))
    have hJ:0<J:= (global_path_parameters b c hb hs hc).2.2.2.1
    have hRJ:R<J:= lt_of_not_ge (fun he => hp (Nat.div_pos he hJ))
    exact bounded_of_complex (global_one_zero b c hb hs hc hku hRJ)
def EqualResidual (b c:ℕ):Prop :=
  let r:= expected b c
  let u:= 2*b-r
  let k:= 2*r-3*b
  let R:= r-c
  let J:= 3*c-2*r
  u/k=R/J ∧ u%k ≠ 0 ∧ R%J ≠ 0
theorem exact_of_equal_floor_gates
    (outside:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c→EqualResidual b c→ ComplexWitness b c (expected b c))
    (unbalanced:∀ b T q p:ℕ,NarrowChart b T q p →
      Unbalanced T p→Witness b T q p):H2Exact:= by
  apply exact_of_remaining_gates ?_ unbalanced
  intro b c hb hs hc hstrip hn
  have ho:= outside b c hb hs hc hstrip hn
  let r:= expected b c
  let u:= 2*b-r
  let k:= 2*r-3*b
  let R:= r-c
  let J:= 3*c-2*r
  have hnot:¬ (u/k<R/J ∨ (R/J<u/k ∧ 0<R/J) ∨
      (u/k=R/J ∧ (u%k=0 ∨ R%J=0))):= fun h => hn (Or.inl h)
  by_cases he:u/k=R/J
  · exact ho ⟨he, fun e => hnot (.inr (.inr ⟨he,.inl e⟩)),
      fun e => hnot (.inr (.inr ⟨he,.inr e⟩))⟩
  · exact complex_of_bounded (all_unequal b c hb (by omega) hc he)
end ResearchVerification.Friedland.RectH2.BinaryDetector
end
section
namespace ResearchVerification.Friedland.RectH2.DirectCapacity
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector
theorem balanced_capacity (d a g B D b T q p:ℕ)
    (hpq:p ≤ q)
    (hq:q=3*((d+1)*a+d*g)+2*(a+g))
    (hb:b=2*((d+1)*a+d*g)+(a+g))
    (hp:p=3*((d+1)*B+d*D)+(B+D))
    (hT:T=2*((d+1)*B+d*D)+(B+D))
    (hfit:a*D ≤ p) :
    Witness b T q p:= by
  let s:= balanced d a g
  let t:= balanced d B D
  have hq':Fintype.card (Index s 1)=q:= by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp':Fintype.card (Index t 0)=p:= by
    simp only [t,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,
      Nat.add_zero,one_mul]
    exact hp.symm
  have hb':Fintype.card (Output s ⊕ Input s)=b:= by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hb.symm
  have hT':Fintype.card (Output t ⊕ Input t)=T:= by
    rw [factor_card]
    simp only [t,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hT.symm
  apply LocalPathWitness.witness_of_paths s t b T q p hpq hq' hp' hb' hT'
  · intro i j
    have hi:= (balanced_bounds d a g i).2
    have hj:= (balanced_bounds d B D j).1
    change balanced d a g i - balanced d B D j ≤ 3*balanced d B D j+1
    omega
  · simpa [s,t,balanced,Fintype.sum_sum_type] using hfit
theorem equal_capacity (b c:ℕ) (hb:5 ≤ b)
    (hs:b+2 ≤ c) (hc:c<2*(b-1)) :
    let r:= expected b c
    let u:= 2*b-r
    let k:= 2*r-3*b
    let R:= r-c
    let J:= 3*c-2*r
    u/k=R/J→(u%k)*(J-R%J) ≤ r→BoundedWitness b c r:= by
  dsimp only
  let r:= expected b c
  let u:= 2*b-r
  let k:= 2*r-3*b
  let R:= r-c
  let J:= 3*c-2*r
  let d:= u/k
  let e:= R/J
  let a:= u%k
  let g:= k-a
  let B:= R%J
  let D:= J-B
  intro heq hfit
  change d=e at heq
  change a*D ≤ r at hfit
  have hparams:= global_path_parameters b c hb hs hc
  change 0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧
    r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧
    u*J ≤ 2*R*k ∧ 0 ≤ slack b c r r at hparams
  obtain ⟨_,hk,_,hJ,hq0,hb0,hp0,hT0,_,_⟩:= hparams
  have hl:= euclidean_balanced_counts u k hk
  change a+g=k ∧ (d+1)*a+d*g=u at hl
  have hr:= euclidean_balanced_counts R J hJ
  change B+D=J ∧ (e+1)*B+e*D=R at hr
  have hq:r=3*((d+1)*a+d*g)+2*(a+g):= by
    rw [hl.1,hl.2]
    exact hq0
  have hb':b=2*((d+1)*a+d*g)+(a+g):= by
    rw [hl.1,hl.2]
    exact hb0
  have hp:r=3*((e+1)*B+e*D)+(B+D):= by
    rw [hr.1,hr.2]
    exact hp0
  have hT:c=2*((e+1)*B+e*D)+(B+D):= by
    rw [hr.1,hr.2]
    exact hT0
  rw [← heq] at hp hT
  exact bounded_of_complex (full_owner_witness b c r
    (balanced_capacity d a g B D b c r r le_rfl hq hb' hp hT hfit))
theorem narrow_capacity (b T q p:ℕ) (h:NarrowChart b T q p)
    (hu:Unbalanced T p) (hfit:A b q * D T p ≤ (p:ℤ)):Witness b T q p:= by
  obtain ⟨hq,hb,hp,hT,_⟩:= signed_identities b T q p
  have hA:0<A b q:= h.left_pos
  have hG:= h.positive_G
  have hB:0<B T p:= hu.1
  have hD:= hu.2.2.1
  have hfit':(A b q).toNat*(D T p).toNat ≤ p:= by
    have he:((A b q).toNat:ℤ)*(D T p).toNat ≤ (p:ℤ):= by
      rw [Int.toNat_of_nonneg hA.le,Int.toNat_of_nonneg hD.le]
      exact hfit
    exact_mod_cast he
  exact balanced_capacity 0 (A b q).toNat (G b q).toNat (B T p).toNat (D T p).toNat
    b T q p h.owners_le (by omega) (by omega) (by omega) (by omega) hfit'
def OverCapacity (b c:ℕ):Prop :=
  let r:= expected b c
  let u:= 2*b-r
  let k:= 2*r-3*b
  let R:= r-c
  let J:= 3*c-2*r
  r < (u%k)*(J-R%J)
theorem exact_of_repair_gates
    (outside:∀ b c:ℕ,5≤b→b+1<c→c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c→EqualResidual b c→OverCapacity b c →
      ComplexWitness b c (expected b c))
    (unbalanced:∀ b T q p:ℕ,NarrowChart b T q p →
      Unbalanced T p→(p:ℤ)<A b q*D T p→Witness b T q p):H2Exact:= by
  apply exact_of_equal_floor_gates
  · intro b c hb hs hc hstrip hn he
    by_cases ho:OverCapacity b c
    · exact outside b c hb hs hc hstrip hn he ho
    · exact complex_of_bounded
        (equal_capacity b c hb (by omega) hc he.1 (le_of_not_gt ho))
  · intro b T q p h hu
    rcases lt_or_ge (p:ℤ) (A b q*D T p) with ho|ho
    · exact unbalanced b T q p h hu ho
    · exact narrow_capacity b T q p h hu ho
end ResearchVerification.Friedland.RectH2.DirectCapacity
end
open ResearchVerification.Friedland.RectH2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H1 := by
  intro b c hb hs hc
  let r := expected b c
  let u := 2*b-r
  let k := 2*r-3*b
  let v := r-c
  let j := 3*c-2*r
  change (c=b+1 ∨ u/k≠v/j ∨ (u%k)*(j-v%j)≤r) → BoundedWitness b c r
  intro h
  by_cases he : c=b+1
  · subst c
    exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  by_cases hq : u/k=v/j
  · exact DirectCapacity.equal_capacity b c hb (by omega) hc hq ((h.resolve_left he).resolve_left (not_not.mpr hq))
  · exact BinaryDetector.all_unequal b c hb (by omega) hc hq
