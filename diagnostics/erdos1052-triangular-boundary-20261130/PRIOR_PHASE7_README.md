# Erdős 1052: fully checked explicit forest-complexity bound

Research date: 2026-11-30 JST. Parent proof commit:
`4e083ca04741753b332511a8abee0e0e41d2d3cf`.

## Main result

The conditional compactness theorem now has a completely explicit,
elementary bound, **fully proved in Lean from the actual exact-balance
forest and connected to the original integer n**. Both source exponents
are bounded. No compactness theorem, S-unit theorem, finite-tail conclusion,
or interval-forcing conclusion is supplied as an axiom or hidden premise.

For natural L0,K0 define

\[
\begin{aligned}
N&=2L_0+K_0,& C(H)&=H2^H,&D(x)&=x^x,\\
U(H)&=64(L_0+1)D(C(H))^2,&H_0&=2,&H_{i+1}&=U(H_i),\\
A(L_0,K_0)&=2C(H_N)^2+4.
\end{aligned}
\]

For `ExactData a e P`, if the **actual full forest** has at most L0
leaves and at most K0 internal vertices with smooth multiplier M(p) != 2,
then

\[
\boxed{\max(a,e)\le A(L_0,K_0).}
\]

The formula is primitive recursive and extremely large; it is not a
practical numerical search cutoff. It does not bound L or K in H2.

The principal theorem is:

```lean
Erdos1052Phase3.ExactData.explicit_max_bound
```

Its actual type is

```lean
theorem explicit_max_bound (E : ExactData a e P)
    {L0 K0 : ℕ} (hL : E.Ltotal ≤ L0) (hK : E.Ktotal ≤ K0) :
    max a e ≤ exponentCap L0 K0
```

The original positive-exponent formulation is included. The proof actually
works without those positivity premises, so it gives a stronger domain.
The full original-integer theorem is
`Erdos1052Phase3.UnitaryNormalization.upstream_bounded_complexity_exponents`:

\[
\begin{gathered}
\operatorname{IsUnitaryPerfect}(n),\quad
\forall p,\ (p\text{ prime}\land p\ne2\land p^2\mid n)\iff p=5,\\
\#\operatorname{actualLeaves}(n)\le L_0,\quad
\#\operatorname{actualInternalExceptions}(n)\le K_0\\
\Longrightarrow\max(v_2(n),v_5(n))\le A(L_0,K_0).
\end{gathered}
\]

The definitions of actual leaves and exceptions are made directly from
n's ordinary prime factors and p+1. A branching vertex with M(p)=2 is
not included in K. Leaves are excluded from K.

## Outcomes of the three requested tasks

| Task | Completed result | Remaining mathematical obligation |
|---|---|---|
| Bounded leaves and S-units | A fixed four-variable equation for complete five-source unary chains; fixed intercept prime support implies finite chain tuples without a K bound; `4^K <= 3 beta + 1`; intercept-prime escape necessary for e tending to infinity | Bounded L does not yet imply bounded intercept support or bounded K; the general branching reduction remains open |
| Branching penalties | Correct branch/excess count; all-extra-child lower bound for the sum of linear defects; cutoff-occupancy collision criterion without a degree bound | No lower bound on bounded-size occupancy follows from distinct prime labels and L alone; root-count growth must also be treated |
| Explicit compactness bound | Formula above, complete finite proof, full Lean derivation from ExactData, and original-integer wrapper | No formalization gap remains for this conditional theorem; global structural bounds are still unknown |

## Task 1: a new fixed-dimensional S-unit criterion

For fixed b>=1, let D=5^b+1 and consider a complete quotient unary chain
with `DQ=5^e+1`, multiplier product A, terminal smooth value W, and affine
intercept beta. Then

\[
Q=A(W-1)-\beta,\qquad
\boxed{DAW-DA-D\beta-5^e=1.}
\]

For a nonempty chain beta is positive and odd. This four-term equation is
nondegenerate: every subsum omitting the unique positive term is negative,
and every subsum containing it is at least 1. If all ordinary prime
divisors of beta belong to a fixed finite set S, the coordinate group has
rank 6+|S|. Evertse–Schlickewei–Schmidt Theorem 1.1 gives finiteness of
the full chain tuples, without an assumed bound on their length or K.
The zero-step case beta=0 is handled separately by a rank-three
two-variable equation.

Consequently, along such a family with fixed b and e tending to infinity,
the largest prime divisor of beta other than 2 and 5 must tend to infinity.
This also holds uniformly for the finite set b in {1,2,4}. It does not
imply that the least prime divisor or the number of prime divisors diverges.

`INTERCEPT_SUPPORT_FINITE.md` gives the complete paper proof and exact
scope. `InterceptSupport.lean` checks the elementary identity,
nondegeneracy, parity, and `4^K <= 3 beta + 1`. The external ESS theorem
is not formalized or added as a Lean axiom. The independence audit is
`INTERCEPT_INDEPENDENT_AUDIT.md`.

## Task 2: retain every extra child in the linear-defect estimate

Let B be the branching set, and let E be all children except one selected
child at each branch. Unique supply gives |E|=L-r. For B nonempty,

\[
\boxed{\sum_{p\in B}(1-\rho_p)
>1-\prod_{q\in E}(1-1/q).}
\]

Writing N_E(X)=|{q in E:q<=X}|, for X>1,

\[
\sum_{p\in B}(1-\rho_p)
>1-(1-1/X)^{N_E(X)}\ge\frac{N_E(X)}{X+N_E(X)}.
\]

This handles a single branch of high degree. It does not replace L-r by
the number of branch vertices, and it does not add all reciprocal charges
directly beneath one linear defect. Together with the exact Graham
identity it gives the precise collision conditions in
`BRANCH_DEFECT_AGGREGATION.md`. The finite algebra is checked in
`BranchDefectAggregation.lean`; the full logarithmic H2 application is
a paper deduction using the inherited smooth-leaf product cap.

## The ten new Lean modules

| Source | Checked role |
|---|---|
| `InterceptSupport.lean` | Intercept arithmetic and fixed four-term nondegeneracy |
| `BranchDefectAggregation.lean` | Finite product and linear-defect aggregation |
| `ExactForestCutoff.lean` | Actual complete forest, critical count, finite pure descent, empty intervals |
| `ExactAbundanceGap.lean` | Both exact source identities and actual prefix gaps |
| `ForestReciprocalTail.lean` | Actual finite reciprocal tail from leaf count |
| `ExactProductTail.lean` | Finite abundance-product tail and both source errors |
| `FiniteCutoffNumerics.lean` | Natural/rational cutoff inequalities |
| `FiniteThresholdRecurrence.lean` | Explicit recurrence and finite interval counting |
| `ExactExplicitBound.lean` | Complete assembly from actual ExactData |
| `UpstreamExplicitBound.lean` | Original n, both valuations, effective escape alternative |

`EXPLICIT_FINITE_BOUND.md` contains the full mathematical proof.
`FINITE_BOUND_SEMANTIC_AUDIT.md` checks the definitions, quantifiers,
direction of every major inequality, interval endpoints, and absence of
hidden premises. `TASK3_BRIDGES_AUDIT.md` independently checks the bridges.

## Fresh integrated verification

All **50 Lean sources** were rebuilt into a fresh output directory with
Lean **4.33.1** and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. All exited 0.
The 40 inherited phase6 sources, including all 35 sources from 4e083ca,
remain byte-identical. There are **200 distinct audited declarations**,
including **60 new** relative to phase6's 140. These are cumulative
audit counts, not counts of independent mathematical discoveries.

Only `propext`, `Classical.choice`, and `Quot.sound` occur. No local
preexisting proof olean was reused. There are no admitted proofs or added
axioms. This is local Lean-kernel verification, not an official upstream
checker acceptance or a submission of the original H2.

```bash
ERDOS1052_LEAN_BIN=/path/to/lean-4.33.1/bin \
  python verify.py --mathlib /path/to/pinned/mathlib
```

The source hashes, command results and declaration-by-declaration axiom
audit are in `verification.json`, `fresh_build.log`, and `*.check.log`.

## Continuity and limitations

This continuation recovered the completed, previously unpublished phase6
work and completed its remaining explicit-bound formalization. Prior
phase6 verification and documentation are preserved under `PRIOR_PHASE6_*`.

The latest shared ledger read during this continuation was
`cacc6bc12953831274c7e6f35611afea09294210`. Its automatic-research addendum
reports recovery of the pinned 69-branch inputs and their successful
replay. That supersedes the parent's earlier missing-input status. The
replay remains conditional on the specified 68-prime support and is not
an all-H2 reduction. It was not rerun here. Existing ledger entries are
preserved in the ending update.

Original H2, the general implication bounded L => bounded K, exclusion of
all leaf-divergent families, and general L5>=3 remain unresolved.
No official lease, beat, note, or H2 submission was performed.

## External primary source

J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in
variables which lie in a multiplicative group*, Annals of Mathematics
155 (2002), 807–836, Theorem 1.1:
[paper](https://arxiv.org/pdf/math/0409604),
[journal](https://annals.math.princeton.edu/2002/155-3/p04).

The explicit forest bound does not depend on this external theorem.
