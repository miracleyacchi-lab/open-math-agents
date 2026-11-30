# Phase 4 specification and mathematical audit

Date: 2026-11-30. Parent: 2e097d213e8b7e4447bcde38f84bdfc2da48dc40.

## Independently reviewed interfaces

1. **Divisor lower bound.** The final E theorem takes only ExactData,
   positive b, Odd v, and e=b*v. The packet product, lower bounds,
   ordinary factors, and injectivity are proved, not final hypotheses.
   FiveForest.roots and L5 are the actual previously defined objects.
   UpstreamDivisorCount uses the unchanged n-to-ExactData bridge.
2. **Pure chain obstruction.** The Lean conclusion is False under the
   explicit integer equation and exact divisibility or valuation inputs.
   The valuation version explicitly includes R>0, avoiding the
   factorization(0)=0 degeneracy. The paper derives these inputs from the
   full source quotient and pure chain. The full graph interface is not
   represented as already Lean-checked.
3. **Penalty formulas.** All denominators used in comparisons are positive.
   The variable products Q,R,C are explicit local inputs. The reset and
   five-cost bounds apply only to internal vertices. Extending rho to
   a leaf gives a gain; a terminal five-cost is not a positive penalty.
   Branch/reset/five classes used simultaneously in the count inequality
   are disjoint. A root factor and an internal factor are genuinely
   separate factors and may both occur at a root which is internal.
4. **Finite product optimization.** Each retained option is a complete
   descendant closure. Disjoint leaf sets are equivalent to disjoint
   closures, so the dynamic recurrence covers every eligible prefix.
   Including unused eligible leaves only increases an upper bound.
   The full smooth tail is summed exactly; no large prime is dropped.
5. **Unbounded exceptional prime.** Removing its entire ancestor chain
   leaves a complete forest with parentless3. The fixed five-source
   components remain intact. The chain factor is valid at every height.
   A rational cutoff is proved first, then every smaller eligible prime
   is checked. A bound which does not give a finite cutoff is explicitly
   recorded as unresolved.
6. **Relaxed example.** The 52-prime control is a complete successor
   forest, satisfies both exponent ledgers at a182/e68 and the displayed
   exponent filters, but omits ordinary source divisor29. It is not an
   ExactBalance solution, an H2 counterexample, or an unbounded family.

## Checked algebraic corrections

- For the complete prime quotient, ord_Q(5)=2bp is valid.
- The isolated transport to a Mersenne exponent is ord_p(2)|(r-1).
  It is not p|(r-1). The 61→31 control only tests that isolated inference.
- B^p/(B+1)<Q<B^(p-1), with the upper inequality in this direction.
- The compulsory reset occurs after exactly s+v2(p-1) pure steps.
  Its size is exponential in p up to a polynomial factor, so its
  existence alone does not furnish a uniform positive loss.

## Provenance and exclusions from the claim

The parentless3 forced list, much of the e2mod4 table, the smooth-leaf
majorants, and the PR44 leaf potential cap are earlier results.
Their reproduction is identified. New assembly of all regimes is not a
literature-wide priority claim.

No original H2 target or upstream theorem is modified. Parent proof
sources are copied byte-for-byte. The principal formal statements use
only the standard axioms allowed by the parent. Fresh-build verification
and precise theorem axiom lists are recorded in verification.json.

The full L5>=3 claim and the absolute dyadic-exponent bound remain
unproved. No unknown estimate is inserted as a new axiom or passed as an
unadvertised final hypothesis.
