# Parallel open-problem research: initial 14-day trial (2026-11-29 JST)

## Research objective

Maximize opportunities for a **genuinely new complete mathematical proof**, not the count of commits or accepted Lean formalizations of already-solved theorems. Preserve the existing Friedland conjecture project separately.

Initial research allocation: ~60% exploration and proof work on alternative open problems, ~40% on Friedland. For roughly equal task-run durations this is scheduled as alternate-problem work every 2 hours and existing Friedland work every 3 hours. The proportion measures scheduled iterations, not guaranteed mathematical progress or exact CPU hours.

## Candidate shortlist and independent status checks

| Priority | Exact target | Original source | Proven facts | Critical unsolved portion |
|---|---|---|---|---|
| 1 | \`Erdos556.erdos_556\`: \`multicolourRamsey (cycleGraph n) 3 ≤ 4*n-3\` for n≥4 | https://www.erdosproblems.com/556 | Large even and odd n have literature theorems; these have *separate solved-category FormalConjectures statements* | An effective finite upper threshold and a feasible verification of all exceptional smaller n; eventual assertions alone are not an executable algorithm |
| 2 | \`Erdos151.erdos_151.variants.cliqueFree_four\`: \`τ(G) ≤ n-H(n)\` for every K4-free n-vertex graph | https://www.erdosproblems.com/151 | Triangle-free case known; fork/upstream have reductions and partial substeps, including an already-proved H(n)≤9 region | Structural argument for larger H(n), possibly reusing Ramsey/independence bound; finite n≤7 audits are far from this |
| 3 | \`Erdos366.erdos_366.variants.weaker\`: consecutive positive 3-full integers | https://www.erdosproblems.com/366 | Exact existence statement in pinned Lean; counterexamples to a different reversed 3-full/2-full uniqueness question are known | Find a valid specific positive n or prove no such n exists. No known example; bounded searches cannot disprove an existential statement |
| 4 | \`Erdos723.erdos_723.variants.eq_12\`: existence of order-12 projective plane | https://www.erdosproblems.com/723 | Order n≤11 classification known; this is a *separate* finite question | Prove existence with an exact incidence system, or prove nonexistence using a complete finite proof; impractically large naive enumeration |
| 5 | \`Erdos1160.erdos_1160.variants.sum\`: eventual sum of the number of groups of orders below 2^m bounded by g(2^m) | https://www.erdosproblems.com/1160 | Original weaker conjecture has a partial result for odd n and huge m, but the sum variant is substantially stronger | Quantitative upper bound on group counts uniformly in n, requiring major new group-theoretic estimates |

Pinned source: \`google-deepmind/formal-conjectures\` commit \`9097e2f90e66d2f6244209cb1c07f7120d17ec53\`, files \`FormalConjectures/ErdosProblems/{556,151,366,723,1160}.lean\`. **"Open" is a source-specific research status and must be rechecked before claiming a new result.** Left to Solve's numeric difficulty scores are not calibrated success probabilities.

## Sixth candidate: OEIS A153330 conjecture3

A new high-leverage arithmetic reduction was identified: all n≥28
are representable as 5x+8y; the conjecture reduces to avoiding a
finite set of 25 signed **values** of the Collatz stopping-time
difference at infinitely many indices. A finite scan n≤100000 found
no counterexample. See [A153330_CONJECTURE3_REDUCTION.md](./A153330_CONJECTURE3_REDUCTION.md).
The pinned Lean statement's signed exclusions are slightly stronger
than the prose's absolute-value exclusions, so this must be checked
before any claimed proof. Treat this as exploratory third candidate,
not an assured short solution.

## Executed finite audit for candidate 2 (#151)

Source: [\`erdos151_small_graph_exhaust.cpp\`](./erdos151_small_graph_exhaust.cpp).

The program enumerates **all labeled simple graphs** on n vertices for n=0,...,7 via all 2^(n(n-1)/2) adjacency patterns. For each graph G it enumerates all vertex subsets and computes:

- Clique and independent-set membership exactly from adjacency bitmasks.
- All inclusion-maximal cliques with at least 2 vertices.
- \`maxSafe(G)\`, largest subset S containing **no** such maximal clique. Therefore \`τ(G)=n-maxSafe(G)\`.
- \`H(n) = min{α(G): G is triangle-free on n vertices}\` by complete enumeration.
- The number of graphs satisfying \`G.CliqueFree 4\`.

Exact compiled C++17 output, independently cross-checked in Python for n≤6:

\`\`\`
n=0 graphs=1 triangle_free=1 K4_free=1 H=0 min(n-tau)=0 violations=0 K4_violations=0
n=1 graphs=1 triangle_free=1 K4_free=1 H=1 min(n-tau)=1 violations=0 K4_violations=0
n=2 graphs=2 triangle_free=2 K4_free=2 H=1 min(n-tau)=1 violations=0 K4_violations=0
n=3 graphs=8 triangle_free=7 K4_free=8 H=2 min(n-tau)=2 violations=0 K4_violations=0
n=4 graphs=64 triangle_free=41 K4_free=63 H=2 min(n-tau)=2 violations=0 K4_violations=0
n=5 graphs=1024 triangle_free=388 K4_free=958 H=2 min(n-tau)=2 violations=0 K4_violations=0
n=6 graphs=32768 triangle_free=5789 K4_free=27626 H=3 min(n-tau)=3 violations=0 K4_violations=0
n=7 graphs=2097152 triangle_free=133501 K4_free=1486597 H=3 min(n-tau)=3 violations=0 K4_violations=0
\`\`\`

Thus no counterexample through 7 vertices, **including all graphs, not only K4-free**. This is only a basic software-audited finite check (and is already subsumed by more general established small-range results). No new open-problem theorem or Lean kernel verification is claimed.

To reproduce on Linux with g++:
\`\`\`sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic diagnostics/erdos151_small_graph_exhaust.cpp -o /tmp/erdos151_audit
/tmp/erdos151_audit 7
\`\`\`

## Research priorities for the next two weeks

1. Re-read existing **exact** #556 and #151 reductions and the strongest accepted leaves, rather than reproducing the already-known portions. For #556, establish whether published finite thresholds are explicit and practical; for #151, isolate the unresolved large-H structural lemma and mathematical dependencies. Use real mathematical statements, not a generic "finite check" promise.
2. Search for counterexamples or constructive lemmas only where feasibility can be measured. Do not use brute force over a cutoff as proof of a universal assertion.
3. For each alternative target, report both the **mathematical** and **Lean formalization** status, distinguish conditional proofs from discharged hypotheses, and preserve a reproducible test.
4. Compare with Friedland's outstanding uniform Segre nondefectivity proof, which remains a very large gap; do not infer its completion from a growing number of finite certificates.

Decision after ~14 days: compare concrete mathematical deductions, number and importance of discharged original proof obligations, verifiability, and remaining obstacles. No fabricated success percentages, and do not select a target merely because of prior sunk time.

## Outcome criteria

A research breakthrough requires the original unchanged mathematical target to be proved or refuted with rigorous mathematics. Where a Lean endpoint is claimed, require the pinned original target, a completed checker verdict, **no** \`sorryAx\` or added axiom, and unchanged quantifiers. A temporary branch or an accepted *reduction* alone does not count.
