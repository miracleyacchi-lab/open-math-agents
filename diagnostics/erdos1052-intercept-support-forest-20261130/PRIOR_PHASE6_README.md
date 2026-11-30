# Erdős 1052: explicit complexity bounds and exact forest loss accounts

Research date: 2026-11-30. Parent proof commit:
`4e083ca04741753b332511a8abee0e0e41d2d3cf`.

## Main result

The earlier conditional compactness theorem now has a fully explicit,
elementary, finite bound for **both** source exponents. If `ExactData a e P`,
`a,e >= 1`, the full forest has `L <= L0` leaves, and at most `K0` internal
vertices have smooth multiplier different from 2, define

\[
\begin{aligned}
N&=2L_0+K_0,& C(H)&=H2^H,& D(x)&=x^x,\\
U(H)&=64(L_0+1)D(C(H))^2,&H_0&=2,&H_{i+1}&=U(H_i),\\
A(L_0,K_0)&=2C(H_N)^2+4.
\end{aligned}
\]

Then

\[
\boxed{\max(a,e)\le A(L_0,K_0).}
\]

The proof uses finite prime-chain obstructions, a uniform rational gap,
finite product tails, and a finite pigeonhole argument. It uses neither
subsequence limits nor S-unit finiteness. The formula is extremely large;
no numerically useful search cutoff is claimed.

**This is a paper theorem with independently checked key Lean lemmas.**
The full graph wrappers and final recurrence theorem are not claimed to
have been formalized. No global leaf or exception-count bound is assumed
to follow from H2. Original H2 remains open in this work.

## Outcomes of the three requested tasks

| Task | Established result | Remaining point |
|---|---|---|
| Bounded leaves and S-units | Exact segment count; affine defect growth; exact unary product and summable losses; coupled source/valuation audit | Bounded L implies bounded K has not been proved or disproved |
| Branching losses | Charge all but one child, retaining a residual factor; exactly L distinct root/extra-child charges; weighted budget for all structural vertices | Charge sizes can escape; no count-only contradiction to L tending to infinity |
| Explicit compactness bound | Formula above, bounding max(a,e), with a complete finite proof and independent audit | Full Lean graph integration of this theorem is still pending |

## New exact identities

For a unary segment with top x, bottom z, prefix multiplier products A_i,
total multiplier A and intercept beta, put Delta=A-beta-1. Then

\[
x-1=A(z-1)+\Delta,\qquad
\Delta=\sum_i A_i(M_i-2),\qquad 0\le\Delta<A.
\]

If k steps are exceptional, `3*Delta >= 2*(4^k-1)`. Nevertheless,

\[
\prod_i\rho_i=\frac{A(z-1)}{x-1}>\frac{z-1}{z},\qquad
\sum_i(1-\rho_i)\le\frac1{z-1}-\frac1{x-1}<\frac1{z-1}.
\]

Thus the unnormalized defect grows while its normalized losses remain
summable. This obstructs an argument assigning a uniform positive loss
to each additional exceptional stage.

At any internal vertex choose one child s, and write
`A_p=M_p*product(other children)`. Exactly,

\[
\rho_p=\prod_{q\ne s}(1-1/q)\,\theta_p,
\qquad\theta_p=\frac{A_p(s-1)}{A_ps-2}.
\]

At a branch, `1-theta_p >= 2/(3s-1)`. Roots and unselected children
form a distinct set C of size exactly L. For the remaining H2 range,

\[
\sum_{c\in\mathscr C}\frac1c+
\sum_{p\text{ internal}}\frac{A_p-2}{p-1}<\frac{53}{100}.
\]

Let R be the roots together with every child of a branch or exceptional
unary vertex. Then

\[
L+K\le|\mathscr R|=L+B+K_u\le2L+K,
\qquad\sum_{q\in\mathscr R}\frac1q<\frac{53}{50}.
\]

These are single-solution budgets. Distinctness alone does not force
the reciprocal sum to grow with the number of large primes.

## Proofs and verification entry points

- `EXPLICIT_FINITE_BOUND.md`: complete proof of the explicit bound and
  the precise remaining Lean interfaces.
- `EXPLICIT_BOUND_INDEPENDENT_AUDIT.md`: separate audit, including the
  bound on e and semantics of the rational-gap helper.
- `SEGMENT_AUDIT.md`: bounded-leaf/S-unit analysis, exact segment accounts,
  and carefully scoped integer relaxation.
- `MULTI_CHILD_GRAHAM.md`: all-child factorization, global budgets,
  rational cutoff tables, and limits of the inference from leaf counts.
- `ForestCharges.lean`, `MultiChildGraham.lean`,
  `FiniteCunninghamSegments.lean`, `UniformAbundanceGap.lean`,
  `UnarySegmentLoss.lean`: five new Lean modules.
- `verify.py`, `verification.json`, and the `.check.log` files: fresh
  integrated build and axiom audit. The verifier requires all 35 parent
  Lean sources to remain byte-identical.
- `segment_check.py/json`, `multi_child_check.py`,
  `multi_child_certificates.json`: exact finite controls and rational
  certificates. No finite experiment is used as an infinite proof.

To reproduce:

```bash
ERDOS1052_LEAN_BIN=/path/to/lean-4.33.1/bin \
  python verify.py --mathlib /path/to/pinned/mathlib
```

Mathlib is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`.
All local Lean dependencies are compiled into a fresh output directory;
only the pinned Mathlib build is reused. The allowed reported axioms are
`propext`, `Classical.choice`, and `Quot.sound`. The source gate rejects
admitted proofs and new axioms.

## Continuity and automatic research

The shared ledger was read at `5fd3f68773ad04f40ed2f524b1a99bd9ba339ff6`;
the phase6 plan was registered at
`8e48c640da66f3b25822b04f9447831a56684713`.
The ending ledger update records this package's immutable proof commit.
`PROVENANCE_PHASE6.json` records primary sources and the 52 research
branch references read before publication.

The parent's scoped automatic-research integration is retained unchanged,
including the 26-prime source exclusions for all odd-e H2 cases. The
conditional 68-prime/69-branch report is not upgraded to an all-H2
reduction. Its missing archive inputs and hash mismatch are not bypassed,
and that search has not been rerun in this phase.

Prior documentation and verification records are retained under
`PRIOR_PHASE5_*` names. The exact original target is `target_H2.txt`.
No official desk lease, note, submission, or upstream PR was made as
part of this phase.
