import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3

/-! Research candidate, not kernel checked. Generic equal-width gluing
of the actual augmented tangent through public R3 spans_of_blocks.
The finite complement proof is provided here explicitly; no private
constant is referenced or exported. -/
namespace FourMarkThreePlaneGlue

theorem restricted_of_split {A B C P M N : Type*}
    [Fintype P] [Fintype M] [Fintype N] (active : P → Prop) [DecidablePred active]
    (e : (M ⊕ N) ≃ P) (marked : ∀ t : M, active (e (.inl t)))
    (one : ∃ x : M → A → ℂ, ∃ y : M → B → ℂ, ∃ z : M → C → ℂ,
      ∃ x' : N → A → ℂ, ∃ y' : N → B → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : M → A → ℂ, ∃ v : M → B → ℂ, ∃ w : M → C → ℂ,
      ∃ w' : N → C → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k)) :
    ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ,
      ∀ i j k, T i j k = ∑ t, ((if active t then u t i*(Y t j*Z t k)+X t i*(v t j*Z t k) else 0) +
        X t i*(Y t j*w t k)) := by
  obtain ⟨x,y,z,x',y',hit⟩ := one
  let X (p : P) := (e.symm p).elim x x'
  let Y (p : P) := (e.symm p).elim y y'
  let Z (p : P) := (e.symm p).elim z 0
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨u,v,w,w',cover⟩ := hit T
  refine ⟨fun p => (e.symm p).elim u 0,fun p => (e.symm p).elim v 0,fun p => (e.symm p).elim w w',?_⟩
  intro i j k
  rw [cover i j k,← e.sum_comp,Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp only [X,Y,Z,Equiv.symm_apply_apply,Sum.elim_inl,if_pos (marked t)]
  · apply Finset.sum_congr rfl
    intro t _
    simp [X,Y,Z]

theorem group_complement {h m r : ℕ} (slots : h*m ≤ r) (g : Fin h) :
    ∃ e : (Fin m ⊕ Fin (r-m)) ≃ ((Fin h × Fin m) ⊕ Fin (r-h*m)),
      ∀ j : Fin m, e (.inl j) = .inl (g,j) := by
  classical
  let P := (Fin h × Fin m) ⊕ Fin (r-h*m)
  let f : Fin m → P := fun j => .inl (g,j)
  have finj : Function.Injective f := fun u v ev => congrArg Prod.snd (Sum.inl.inj ev)
  let front := Equiv.ofInjective f finj
  have size : Fintype.card P = r := by
    simp only [P,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega
  have frontSize : Fintype.card {p : P // p ∈ Set.range f} = m := by
    rw [← Fintype.card_congr front,Fintype.card_fin]
  let rest : {p : P // p ∉ Set.range f} ≃ Fin (r-m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl,frontSize,size])
  let e := (Equiv.sumCongr front rest.symm).trans (Equiv.sumCompl (fun p => p ∈ Set.range f))
  exact ⟨e,fun _ => rfl⟩

theorem many_third (a b h m r k : ℕ) (slots : h*m ≤ r)
    (one : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin k → ℂ,
      ∃ x' : Fin (r-m) → Fin a → ℂ, ∃ y' : Fin (r-m) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin k → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin k → ℂ, ∃ w' : Fin (r-m) → Fin k → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin (k*h) → ℂ,
    ∀ T : Fin a → Fin b → Fin (k*h) → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
    ∃ w : Fin r → Fin (k*h) → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*w t k)) := by
  classical
  by_cases empty : h=0
  · subst h
    simp only [Nat.mul_zero]
    exact ⟨0,0,0,fun _ => ⟨0,0,0,fun _ _ k => Fin.elim0 k⟩⟩
  let P := (Fin h × Fin m) ⊕ Fin (r-h*m)
  let label : P → Fin h := Sum.elim Prod.fst (fun _ => ⟨0,Nat.pos_of_ne_zero empty⟩)
  have each (g : Fin h) : ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin b → ℂ, ∃ Z : P → Fin k → ℂ,
      ∀ T : Fin a → Fin b → Fin k → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin b → ℂ, ∃ w : P → Fin k → ℂ,
      ∀ i j k, T i j k = ∑ t, ((if label t=g then u t i*(Y t j*Z t k)+X t i*(v t j*Z t k) else 0) +
        X t i*(Y t j*w t k)) := by
    obtain ⟨e,he⟩ := group_complement slots g
    apply restricted_of_split (fun t => label t=g) e _ one
    intro s
    rw [he s]
    rfl
  obtain ⟨x,y,z,span⟩ := CriticalHigher.Blocks.spans_of_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq (by
    simp only [P,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega)
  let coords : (Fin h × Fin k) ≃ Fin (k*h) := (Equiv.prodComm _ _).trans finProdFinEquiv
  refine ⟨fun t => x (points.symm t),fun t => y (points.symm t),fun t k => z (points.symm t) (coords.symm k),?_⟩
  intro T
  obtain ⟨u,v,w,hcover⟩ := span fun i j k => T i j (coords k)
  refine ⟨fun t => u (points.symm t),fun t => v (points.symm t),fun t k => w (points.symm t) (coords.symm k),?_⟩
  intro i j k
  have atRow := hcover i j (coords.symm k)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow,← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

end FourMarkThreePlaneGlue

#print axioms FourMarkThreePlaneGlue.many_third
