import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A finite block can be repeated arbitrarily many times

Pure logic: one surjective base map and one surjective increment map
give a surjective base-plus-Fin(t)-copies product map for all t.
This is the universal induction kernel required by the grid growth
families; it does NOT yet identify the actual tensor Jacobian with
this block product. That exact matrix/factor identification remains
an explicit separate proof obligation.
-/
namespace OMA.GridParameters

theorem surjective_base_with_repeated_blocks
    {U₀ V₀ U V : Type*}
    (base : U₀ → V₀) (increment : U → V)
    (hbase : Function.Surjective base)
    (hinc : Function.Surjective increment)
    (t : ℕ) :
    Function.Surjective
      (fun input : U₀ × (Fin t → U) =>
        (base input.1, fun i : Fin t => increment (input.2 i))) := by
  intro target
  obtain ⟨u, hu⟩ := hbase target.1
  have hv : ∀ i : Fin t, ∃ v : U, increment v = target.2 i :=
    fun i => hinc (target.2 i)
  choose v hvs using hv
  refine ⟨(u,v), ?_⟩
  apply Prod.ext
  · exact hu
  · funext i
    exact hvs i

#print axioms surjective_base_with_repeated_blocks

end OMA.GridParameters
