import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3

/-! Research candidate, not yet kernel-checked. Uses the actual coordinate
derivative and public R3 common_surjective, without altering any reduction.
The varying coordinate types are essential; padding a singleton to a
surjective two-slice map would impose an unjustified extra hypothesis. -/
namespace FriedlandMixed

open MvPolynomial

theorem variable_blocks {A B P G : Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype G] [DecidableEq G]
    (K : G → Type*) [∀ g, Fintype (K g)] (label : P → G)
    (each : ∀ g, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ,
      ∃ z : P → K g → ℂ,
      ∀ T : A → B → K g → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ,
        ∃ w : P → K g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = g then
          u t i*(y t j*z t k)+x t i*(v t j*z t k) else 0)
            + x t i*(y t j*w t k))) :
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → (Σ g, K g) → ℂ,
      ∀ T : A → B → (Σ g, K g) → ℂ, ∃ u : P → A → ℂ,
        ∃ v : P → B → ℂ, ∃ w : P → (Σ g, K g) → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k)) := by
  classical
  let V := P × (A ⊕ (B ⊕ (Σ g, K g)))
  let M (g : G) : Matrix ((A × B) × K g) V (MvPolynomial V ℂ) :=
    fun row col => col.2.elim
      (fun i => if label col.1 = g ∧ i = row.1.1 then
        X (col.1,.inr (.inl row.1.2))*X (col.1,.inr (.inr ⟨g,row.2⟩)) else 0)
      (Sum.elim
        (fun j => if label col.1 = g ∧ j = row.1.2 then
          X (col.1,.inl row.1.1)*X (col.1,.inr (.inr ⟨g,row.2⟩)) else 0)
        (fun k => if k = ⟨g,row.2⟩ then
          X (col.1,.inl row.1.1)*X (col.1,.inr (.inl row.1.2)) else 0))
  have action (g : G) (p q : V → ℂ) (i : A) (j : B) (k : K g) :
      ((M g).map (eval p)).mulVec q ((i,j),k) = ∑ t,
        ((if label t=g then
          q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr ⟨g,k⟩))) +
          p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr ⟨g,k⟩)))
          else 0) + p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr ⟨g,k⟩)))) := by
    change (∑ s : V, eval p (M g ((i,j),k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    by_cases hit : label t=g <;>
      simp [M,hit,apply_ite,ite_mul,Finset.sum_ite_eq'] <;> ring
  let lift (g : G) (f : P → K g → ℂ) (t : P) (s : Σ g, K g) : ℂ :=
    if e : s.1 = g then f t (e ▸ s.2) else 0
  let pack (g : G) (x : P → A → ℂ) (y : P → B → ℂ)
      (z : P → K g → ℂ) : V → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (lift g z t))
  have localFull (g : G) : ∃ p : V → ℂ,
      Function.Surjective ((M g).map (eval p)).mulVec := by
    obtain ⟨x,y,z,cover⟩ := each g
    refine ⟨pack g x y z,?_⟩
    intro T
    obtain ⟨u,v,w,rep⟩ := cover (fun i j k => T ((i,j),k))
    refine ⟨pack g u v w,?_⟩
    funext ⟨⟨i,j⟩,k⟩
    have eqn := action g (pack g x y z) (pack g u v w) i j k
    simp [pack,lift] at eqn
    exact eqn.trans (rep i j k).symm
  obtain ⟨p,good⟩ := CriticalHigher.Blocks.common_surjective M localFull
  let X₀ (t : P) (i : A) := p (t,.inl i)
  let Y₀ (t : P) (j : B) := p (t,.inr (.inl j))
  let Z₀ (t : P) (s : Σ g, K g) := p (t,.inr (.inr s))
  have localCover (g : G) (T : A → B → K g → ℂ) :
      ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → K g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t=g then
          u t i*(Y₀ t j*Z₀ t ⟨g,k⟩) + X₀ t i*(v t j*Z₀ t ⟨g,k⟩)
          else 0) + X₀ t i*(Y₀ t j*w t k)) := by
    obtain ⟨q,hq⟩ := good g (fun s => T s.1.1 s.1.2 s.2)
    exact ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),
      fun t k => q (t,.inr (.inr ⟨g,k⟩)),
      fun i j k => (congrFun hq ((i,j),k)).symm.trans (action g p q i j k)⟩
  let Z (t : P) (s : Σ g, K g) := if label t=s.1 then Z₀ t s else 0
  refine ⟨X₀,Y₀,Z,?_⟩
  intro T
  choose U D W hit using fun g => localCover g (fun i j k => T i j ⟨g,k⟩)
  refine ⟨fun t => U (label t) t,fun t => D (label t) t,
    fun t k => W k.1 t k.2,?_⟩
  rintro i j ⟨g,k⟩
  rw [hit g i j k]
  apply Finset.sum_congr rfl
  intro t _
  by_cases e : label t=g <;> simp [Z,e]

/-- The marked points cover the first n rows and columns of a singleton;
the other coordinate products cover the complementary rectangle. -/
theorem singleton_sum (n d e : ℕ) :
    ∃ x : Fin n → (Fin n ⊕ Fin d) → ℂ, ∃ y : Fin n → (Fin n ⊕ Fin e) → ℂ,
    ∃ X : (Fin d × Fin e) → (Fin n ⊕ Fin d) → ℂ,
    ∃ Y : (Fin d × Fin e) → (Fin n ⊕ Fin e) → ℂ,
    ∀ T : (Fin n ⊕ Fin d) → (Fin n ⊕ Fin e) → ℂ,
      ∃ u : Fin n → (Fin n ⊕ Fin d) → ℂ,
      ∃ v : Fin n → (Fin n ⊕ Fin e) → ℂ,
      ∃ w : (Fin d × Fin e) → ℂ, ∀ i j,
      T i j = (∑ t, (u t i*y t j + x t i*v t j)) +
        ∑ t, X t i*(Y t j*w t) := by
  classical
  let x (t : Fin n) (i : Fin n ⊕ Fin d) : ℂ := if i = .inl t then 1 else 0
  let y (t : Fin n) (j : Fin n ⊕ Fin e) : ℂ := if j = .inl t then 1 else 0
  let X (t : Fin d × Fin e) (i : Fin n ⊕ Fin d) : ℂ := if i = .inr t.1 then 1 else 0
  let Y (t : Fin d × Fin e) (j : Fin n ⊕ Fin e) : ℂ := if j = .inr t.2 then 1 else 0
  refine ⟨x,y,X,Y,?_⟩
  intro T
  refine ⟨fun t i => T i (.inl t),fun t j => j.elim (fun _ => 0)
    (fun j => T (.inl t) (.inr j)),fun t => T (.inr t.1) (.inr t.2),?_⟩
  intro i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [x,y,X,Y,Fintype.sum_prod_type,Finset.sum_ite_eq,Finset.sum_ite_eq',
      mul_ite,ite_mul]

/-- The residual arithmetic assumptions at h=3 leave exactly the
three middle widths listed in the research handoff. This does not assert
the rank equalities, which need the finite tangent certificates. -/
theorem h3_candidates (b : ℕ) (hb : 6 ≤ b) (hi : b < 16) (nd : ¬ 3 ∣ b)
    (gap : min (2*(b-1)) ((2*b-3)*(b+1)/(b+3)) ≠ b+2)
    (outside : let r := 2*b-3
      let N := min (2*(b-1)) (r*(b+1)/(b+3))
      ¬(N ≤ r ∧ r+1 ≤ (r-N+2)*(b/3)+(r-N))) :
    b=11 ∨ b=13 ∨ b=14 := by
  interval_cases b <;> norm_num at nd gap outside ⊢

end FriedlandMixed

#print axioms FriedlandMixed.variable_blocks
#print axioms FriedlandMixed.singleton_sum
#print axioms FriedlandMixed.h3_candidates
