# Continuation audit: full formalization and remaining mathematical gaps

2026-11-30 JST. Parent proof: 4e083ca04741753b332511a8abee0e0e41d2d3cf.

## Verification actually performed

`verify.py` rebuilt all 50 local Lean sources from scratch in dependency
order. The Mathlib dependency build was reused, pinned to
0df444a360eaa60ab8c11dca51a86af692955474. Local proof oleans from the
previous session and the agents' development directories were excluded
from LEAN_PATH. All 50 compilation commands returned 0.

The 40 inherited source hashes were checked before the build; all source
hashes were checked again after it. The 35 original sources in 4e083ca
are unchanged. There are 200 distinct declarations in the axiom audit,
60 new relative to the inherited 140. All reported axioms are among
propext, Classical.choice and Quot.sound. Source scanning rejects
admitted proofs and new axioms after stripping comments.

The principal exact-source theorem, its critical-interval construction,
the two actual-source gap wrappers, the actual forest tail, and the
finite recurrence occur in the audit. The final original-n theorem also
appears explicitly in its source log and the integrated verification.

## Semantic checks of the main theorem

ExactData means exactly ordinary primality of the finite support and the
unchanged balance equation. It does not contain a complexity bound or a
conclusion about a/e. The actual full forest has nodes P and the complete
ordinary divisors of p+1 as children. Both complete source forests are
included; no favorable subforest is substituted.

Ktotal counts only internal vertices with M(p) != 2. Critical vertices
are leaves, branches, or those internal exceptions. The count <=2L+K
allows overlap and does not confuse branch vertices with child excess.

The finite prime-segment theorem proves its own length bound from
primality and the recurrence. Empty critical intervals are converted
into empty ordinary-prime intervals by finite natural-number descent.
The finite reciprocal tail is derived from the actual leaves by an
upward induced forest and an injective selected-child map. No path-length
bound is assumed.

The rational gap is uniform in the other source exponent. The actual
prefix denominator is bounded by C^C with no reduced-fraction assumption.
The product tail is derived with the finite union-bound inequality.
The five-source error is bounded by the dyadic error using 5^e>=2^e.
The N+1 intervals are disjoint and contain N+1 distinct critical vertices
if a source exponent exceeds A. This contradicts the proved cardinal bound.

The final explicit_max_bound has no hforce, htail, hgap, or hidden height
premise. Its only data premises are ExactData, Ltotal<=L0 and Ktotal<=K0.
The positive-exponent formulation and original n-level formulation are
also checked. Original n uses the literal existing unitary-perfect
predicate and unique repeated odd prime hypothesis.

Two independent reviews inspected this assembly:
`FINITE_BOUND_SEMANTIC_AUDIT.md` and `TASK3_BRIDGES_AUDIT.md`.

## Scope of the S-unit advance

The new four-variable full-quotient equation has fixed coefficients and
proved nondegeneracy. Its ambient multiplicative group has finite rank
only after a fixed finite support for the positive odd intercept is
assumed. The rank is 6+|S|. The zero-step beta=0 case is handled by a
different two-variable equation, not inserted into a multiplicative group.
Finite coordinate solutions imply finite exponents and finite chains;
the ESS solution-count formula is not misreported as a height bound.

The fixed-support theorem and escape corollary are complete paper
deductions using the published ESS theorem. Only their elementary
identity, parity, exception-count inequality and nondegeneracy are
formalized. The ESS theorem is not an axiom in any Lean source.

The support condition is not derived from bounded L, source closure or
unique supply. The local prime example 751->47->3, with beta=17 absent
from that local support, illustrates the missing implication. It is not
called an exact-balance solution or a counterexample to H2.

## Scope of the branching advance

The new linear-defect bound aggregates all extra children through a
product. It is conditional on the generic finite local inequalities and
disjointness, with those inputs already justified for actual forests in
the mathematical report and inherited local formalization. The new
finite-product algebra itself is kernel checked.

The global logarithmic budget and smooth-leaf cap remain paper results
with inherited exact rational certificates. They are not needed by the
fully checked explicit forest bound. The branch estimate requires
nonempty branches for strictness, and cutoff occupancy for a numerical
collision. The number L-r alone supplies neither occupancy nor a positive
count-only reciprocal lower bound. Root growth can increase L without
increasing L-r.

## Continuity and publication

The starting ledger and subsequently observed automatic addendum are
preserved. The automatic addendum reports the recovery of the previously
missing pinned input archive; that historical obstacle is not repeated
as a current failure. The conditional 69-branch computation is not rerun
or promoted to a statement about all H2 solutions here.

The resulting proof package is published on a new branch of the user's
fork, and the shared ledger is updated with optimistic concurrency after
re-reading its latest contents. The source commit and publication
readback record are recorded by the ending ledger entry.

## Exact unresolved statements

- No proof of bounded L implies bounded K for the general actual forest.
- No fixed finite support theorem for all relevant affine intercepts.
- No exclusion of all families with L tending to infinity.
- No unconditional original-H2 bound on a, or proof of general L5>=3.
- No formalization of the external ESS theorem or the full global log budget.
- No official H2 submission or official checker acceptance.

The conditional explicit upper bound itself, including the original
integer wrapper, has no remaining formalization gap in this package.
