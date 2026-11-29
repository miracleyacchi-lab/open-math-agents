# Friedland conjecture: precise full-proof dependency graph (2026-11-29)

The original mathematical statement and the required Lean endpoint are
[FormalConjectures `isGenericRank_of_le_critical`](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/).
No proper subcase or conditional lemma is a full resolution.

```mermaid
flowchart TD
  A["Original: all admissible a≤b≤c≤(a−1)(b−1), excluding (3,odd,odd)"]
  A --> K{"Published solved subcase?"}
  K -->|"a≤4; a=b=c; c=(a−1)(b−1)"| Y["Known mathematical results; check exact Lean imports"]
  K -->|"other cases"| C{"b=c?"}
  C -->|"yes"| S["Square-ended family: all a,m"]
  C -->|"no"| R["Strict rectangular family: all a,b,c with b<c"]
  S --> G["Uniform Spans+Border+Cross growth"]
  R --> I["One-axis induction / AOP specialization"]
  I --> PL["Rank plateau projection: prove only rightmost width for each rank block"]
  G --> SEEDS["Prove all required finite seed conditions WITHOUT assuming infinitely many seeds"]
  PL --> SEEDS
  SEEDS --> GF["Exact GF(p) tangent full rank, integral minor"]
  GF --> CG["Complex tangent surjectivity / generic rank at r0"]
  Y --> FIN{"All admissible (a,b,c) covered?"}
  CG --> FIN
  FIN -->|"no"| GAP["Identify missing universal construction or uncovered dimensions"]
  GAP --> C
  FIN -->|"yes"| LEAN["Original Lean theorem; no sorryAx / nonstandard axioms"]
  LEAN --> SOLVED["Complete proof"]
```

## Proven implications versus open existence

1. The parameter-count lower bound
   `r0(a,b,c)=ceil(abc/(a+b+c−2))` is general and known.
2. [Published upstream R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean)
   formalizes the exact implication `bounded_of_witness → IsGenericRank` at this rank.
3. The [private `SixSliceTensor.grow` reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean)
   makes one square width-two induction conditional on `Spans`,
   `Border`, and `Cross`.
4. [Accepted seven-square conditional closure](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203442290)
   uses **twelve finite hypotheses** for all `7×m×m`, `m≥7`.
   The finite hypotheses are **not all discharged**, and a=7 alone
   would not prove all a.
5. [New rank-plateau truncation](./TangentTruncationPlateau.lean)
   mathematically proves that tangent spanning at c+1 implies
   spanning at c with the *same r* and so yields exact generic-rank
   equality at c whenever `r0(a,b,c)=r0(a,b,c+1)`.
   New Lean declarations are pending kernel acceptance.
6. [Rank-block generator](./friedland_rank_plateaus.py) computes the
   exact right-endpoint anchors. Example: for a=7,b=9, there are
   **40 critical widths but just 23 distinct rank blocks**, so
   17 widths follow by projection once the appropriate later
   right-endpoints are proved.
7. Literal [7×9×9..25 GF(2) full-rank certificates](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-rectangular-strip-20261129)
   and the [7×9×26 GF(3) certificate](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-twenty-six-gf3-20261129)
   give finite evidence, not a universal rectangular induction.
8. FormalConjectures identifies `a≤4`, `a=b=c`, and
   `c=(a−1)(b−1)` as known mathematically. New 3/4-slice
   computer-assisted certificates are *formalization work*,
   not discoveries of previously unknown mathematical cases.

## Critical gap to resolve the original conjecture

The project still needs a **uniform nondefectivity mechanism for the
three-factor Segre secant varieties in every remaining admissible
format** (especially `a≥5, b<c`) or a logically equivalent complete
induction. A finite list of selected dimensions, any finite-width
strip, and a conditional statement with infinitely many unspecified
seed cases are insufficient.

Promising targets to prove *as exact Lean lemmas*:

- factor-slice projection with critical rank plateau;
- an Abo–Ottaviani–Peterson-style uniform specialization that controls
  all dimension/rank congruences rather than only a handful of examples;
- a one-axis growth rule allowing existing third-factor coordinates
  to change on the new slice (zero-padding + too few new points
  is dimension-obstructed);
- synchronized square/rectangular induction with a verified decreasing
  complexity measure and finite initial cases.

**Quality gate:** no complete-proof claim until a single exact original
Lean statement is derived using verified dependencies and only the
standard Lean axioms. The absence of CI runs is an unverified state,
not success.
