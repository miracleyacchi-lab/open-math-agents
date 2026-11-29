
/-! Research-only: splitting one long axis into equal groups.
Append to the unchanged original parent file to respect the private scope.
Local numerical full rank is NOT asserted by this generic lemma. -/
namespace SixSliceTensor.OneAxis
open MvPolynomial

variable {a d c n : ℕ} {G : Type}

private abbrev Slot (G : Type) (n : ℕ) := G × Fin n
private abbrev Param (G : Type) (a d c n : ℕ) :=
  Slot G n × (Fin a ⊕ (Fin d ⊕ Fin c))
private abbrev Col (G : Type) (a d c n : ℕ) :=
  (Slot G n × Fin d) ⊕ ((Fin n × Fin a) ⊕ (Fin n × Fin c))

private def av (x : Param G a d c n → ℂ) (t : Slot G n) (i : Fin a) :=
  x (t, .inl i)
private def bv (x : Param G a d c n → ℂ) (t : Slot G n) (j : Fin d) :=
  x (t, .inr (.inl j))
private def cv (x : Param G a d c n → ℂ) (t : Slot G n) (k : Fin c) :=
  x (t, .inr (.inr k))

private noncomputable def localMatrix (g : G) :
    Matrix (Fin a × Fin d × Fin c) (Col G a d c n)
      (MvPolynomial (Param G a d c n) ℂ)
  | (i,j,k), .inl (t,q) =>
      if q=j then X (t,.inl i) * X (t,.inr (.inr k)) else 0
  | (i,j,k), .inr (.inl (t,q)) =>
      if q=i then X ((g,t),.inr (.inl j)) * X ((g,t),.inr (.inr k)) else 0
  | (i,j,k), .inr (.inr (t,q)) =>
      if q=k then X ((g,t),.inl i) * X ((g,t),.inr (.inl j)) else 0

private lemma local_action [Fintype G] (g : G)
    (x : Param G a d c n → ℂ) (v : Col G a d c n → ℂ)
    (i : Fin a) (j : Fin d) (k : Fin c) :
    ((localMatrix g).map (eval x)).mulVec v (i,j,k) =
      (∑ t, v (.inr (.inl (t,i))) * (bv x (g,t) j * cv x (g,t) k)) +
      (∑ l, ∑ t, av x (l,t) i * (v (.inl ((l,t),j)) * cv x (l,t) k)) +
      ∑ t, av x (g,t) i * (bv x (g,t) j * v (.inr (.inr (t,k)))) := by
  classical
  change (∑ z : Col G a d c n, eval x (localMatrix g (i,j,k) z) * v z) = _
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, localMatrix,
    av,bv,cv,apply_ite,Finset.sum_ite_eq',mul_assoc,mul_comm,add_assoc,add_comm,add_left_comm]

private def pad [DecidableEq G] (g : G) (y : Fin d → ℂ) (j : G × Fin d) :=
  if g=j.1 then y j.2 else 0

private lemma assemble [Fintype G] [DecidableEq G]
    (x : Param G a d c n → ℂ)
    (H : ∀ g : G, Function.Surjective ((localMatrix g).map (eval x)).mulVec)
    (T : Fin a → (G × Fin d) → Fin c → ℂ) :
    ∃ u : Slot G n → Fin a → ℂ, ∃ v : Slot G n → (G × Fin d) → ℂ,
    ∃ w : Slot G n → Fin c → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i * (pad t.1 (bv x t) j * cv x t k) +
        av x t i * (v t j * cv x t k) +
        av x t i * (pad t.1 (bv x t) j * w t k)) := by
  classical
  choose V hV using fun g => H g (fun (r : Fin a × Fin d × Fin c) => T r.1 (g,r.2.1) r.2.2)
  refine ⟨fun t i => V t.1 (.inr (.inl (t.2,i))),
    fun t j => V j.1 (.inl (t,j.2)), fun t k => V t.1 (.inr (.inr (t.2,k))), ?_⟩
  rintro i ⟨g,j⟩ k
  have hv := congrFun (hV g) (i,j,k)
  rw [local_action] at hv
  change _ = T i (g,j) k at hv
  rw [← hv]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp [Fintype.sum_prod_type,pad,ite_mul,mul_ite,Finset.sum_ite_irrel]
    · simp [Fintype.sum_prod_type]
  · simp [Fintype.sum_prod_type,pad,ite_mul,mul_ite,Finset.sum_ite_irrel]

/-- Independent local witnesses are enough: nonvanishing determinants
provide a single shared specialization. The original private Spans is
the conclusion, not a substituted definition. -/
theorem spans_of_local {q a d c n : ℕ}
    (H : ∀ g : Fin q, ∃ x : Param (Fin q) a d c n → ℂ,
      Function.Surjective ((localMatrix g).map (eval x)).mulVec) :
    SixSliceTensor.Spans a (q*d) c (q*n) := by
  classical
  obtain ⟨x,_,hx⟩ := SixSliceTensor.Growth.simultaneous_surjectivity
    (fun g : Fin q => localMatrix (a:=a) (d:=d) (c:=c) (n:=n) g) H 1 one_ne_zero
  let e : (Fin q × Fin d) ≃ Fin (q*d) := finProdFinEquiv
  let er : Slot (Fin q) n ≃ Fin (q*n) := finProdFinEquiv
  refine ⟨fun t => av x (er.symm t), fun t j => pad (er.symm t).1 (bv x (er.symm t)) (e.symm j),
    fun t => cv x (er.symm t), ?_⟩
  intro T
  obtain ⟨u,v,w,hw⟩ := assemble x hx (fun i j k => T i (e j) k)
  refine ⟨fun t => u (er.symm t), fun t j => v (er.symm t) (e.symm j),
    fun t => w (er.symm t), ?_⟩
  intro i j k
  have hv := hw i (e.symm j) k
  simp only [Equiv.apply_symm_apply] at hv
  rw [hv, ← er.sum_comp]
  simp only [Equiv.symm_apply_apply]

#print axioms spans_of_local
end SixSliceTensor.OneAxis
