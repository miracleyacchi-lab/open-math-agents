# Erdős 1052 H2 — latest research handoff, 2026-11-29 JST

**Original assigned theorem remains OPEN:** find A independent of n such
that a=v₂(n)≤A for every actual unitary-perfect n in the residual
sole-repeated-odd-prime-five branch, e=v₅(n)≥41 and 8∤e.

## Accepted auxiliary Lean theorems from owner-machine logs

- 14 initial odd-five support and exponent lemmas: owner pinned accepted.
- 5 cross-factor coprimality lemmas: owner pinned accepted, PR #18.
- 9 source-successor lemmas: owner pinned accepted, PR #19.
- 3 exact-support-generation lemmas: owner pinned accepted after
  a parity-normalization fix, PR #23.
- 3 odd-a mod-three support lemmas: owner pinned accepted, PR #24.
- Total 34 distinct primary supplementary lemmas in these five groups.
- Separately accepted e=67 pinned Lucas and e=94 obstruction work
  is NOT included in the 34 total.
- Additional `non_source_prime_requires_external_parent`
  boundary lemma is NEW and NOT yet owner-kernel accepted;
  pinned checker: `diagnostics/check_erdos1052_support_boundary_pinned.sh`
  in PR #25.

No one should misstate a supplementary lemma count as a
percentage of completion of the open original problem.

## The genuinely NEW unconditional-on-exponent tail theorem

From the exact unchanged balance, the odd-prime successor
graph has strict descent, unique larger predecessors,
squarefree non-5 odd successors, and at most one supported
p≡2 mod3. This holds in ALL e/a parity branches.

Two independently compiled and executed deterministic
C++17 factorization/DFS programs agree that among primes
p≤100,000,000, at most 110860 are individually
eligible and (3 or 1 mod3), plus at most ONE
p≡2 mod3 in any actual support. Therefore
`|P∩[1,10^8]|≤110861`.

Every supported p>B can be charged to either:
(a) a unique boundary small descendant q≤B, whose
ascending ancestors have 1/p sum ≤2/B;
(b) a large terminal prime l=2^k5^t−1,
whose ascending ancestor reciprocals are bounded by
a convergent double geometric series.

For B=10^8, exact rational arithmetic gives

```text
sum_{p∈P,p>10^8}1/p
  ≤ 1816920646113/819200000000000
  ≈ 0.002217920710587158 < 1/450.
```

This is a genuine UNIFORM estimate on the **ENTIRE**
infinite prime tail, not just local finite residue
sieving and not just the boundary-parent subset.
It depends on a deterministic computer-assisted
finite count (not yet Lean-kernel accepted).
The proof's graph covering and geometric bounds
apply for unbounded a,e.

Main sources in PR #26:
- `diagnostics/ERDOS1052_UNIFORM_FULL_PRIME_TAIL_100M_20261129.md`
- `diagnostics/erdos1052_tail_sieve_100m.cpp`
- `diagnostics/erdos1052_tail_sieve_100m_independent.cpp`
- `diagnostics/erdos1052_uniform_full_tail_100m.py`
- CI workflow `verify-erdos1052-uniform-full-tail-100m.yml`

## Quantified finite-prefix consequence

Using the independently exact finite exclusions for a≤18
under H2, any actual candidate has a≥19. The original
unitary-perfect product identity then implies

```text
product_{p∈P,p≤10^8}(1+1/p)
 > 39911/20000 = 1.99555.
```

An odd a or odd e requires ≥16 supported primes
below 10^8. In the even-even case ≥7 below 10^8.
Exact rational verifier:
`diagnostics/erdos1052_h2_finite_prefix_necessary.py`.

## What remains: the one important missing estimate

The full tail has a uniform quantitative bound; however,
the required **finite small-prime product upper estimate**
is still UNPROVED when all the true source exponent
conditions and possible external parents are respected.

PR #25 exhibits an exact 40-prime LOCAL forest with product>2,
even though every root individually passes a basic
multiplicative-order profile. It is NOT an actual
unitary-perfect solution: root 313 would force the
already excluded a=78·odd, and root 12703 would
force forbidden 29|e. This demonstrates that
simultaneous global source-exponent constraints are essential.

Also, a small q may have its unique larger predecessor
p>B. Finite root-order filters that ignore such boundary
predecessors are NOT valid necessary conditions for
the truncated actual prime support. The newly added Lean
boundary lemma captures the correct statement.

### Correct research next step

Develop an exact **boundary-aware finite-prefix
source-compatibility theorem** that contradicts the
required `F_{≤10^8}>1.99555`, OR derive another
global argument controlling a. No official solved-claim
submission or statement of H2 completion is warranted.

Citable original sources:
- Published upstream parent theorem:
  `lefttosolve2/open-math-agents`,
  `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean`.
- Erdős problem statement: https://www.erdosproblems.com/1052
- Companion repository draft PRs #18–#26 are mathematical
  research artifacts, NOT accepted original-problem solutions.
