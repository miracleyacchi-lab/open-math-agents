# Phase 5: verification and scope audit

2026-11-30. Original H2 remains open.

## 1. Fresh kernel verification

The package verifier was executed with:

```bash
ERDOS1052_LEAN_BIN=/tmp/erdos1052-runtime/lean-4.33.1-linux/bin \
  python verify.py --mathlib /workspace/scratch/ad552cdbcb96/mathlib
```

All **35** local Lean source files were rebuilt into a fresh
`.verification-build` directory. No preexisting local proof `.olean`
was reused. Only the pinned Mathlib build was reused.

- Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- All 35 compile commands exited 0.
- The 29 parent Lean sources are byte-identical to those in `ea0bc1d`.
- There were 117 axiom reports for 115 distinct declarations. Of these,
  19 distinct audited declarations belong to the new Phase 5 namespaces;
  the old 96 are included, not added a second time.
- Only `propext`, `Classical.choice`, and `Quot.sound` occur in those reports.
- The verifier strips nested comments and rejects proof-source occurrences
  of `sorry`, `admit`, or declarations of new axioms. No `sorryAx` occurred.
- The verifier requires named principal theorem reports, so an unrelated
  successful build cannot replace the requested interfaces.

The full record is `verification.json`, with one `*.check.log` per Lean
file. This is local kernel verification, not a claim of official desk
acceptance.

## 2. Six new Lean files and their actual conclusions

| File | Kernel-checked scope |
|---|---|
| `CompletePureFiveObstruction.lean` | The pure equation implies its exact five-adic divisibility and exponent divisibility; for b in {1,2,4} and positive even N the equation is impossible. |
| `CompleteQuotientPureObstruction.lean` | The complete quotient equality, odd p>1 and b in {1,2,4} rule out Q−1=2^h(2^R−1), without prime hypotheses or separately assumed valuation data. |
| `PureForestQuotientObstruction.lean` | Local pure edge/leaf relations in the actual descendant forest imply the normal form. The complete quotient, e=bp, and Ordinary Q yield actual membership and exclude such a component. |
| `MultiplierTwoSourceObstruction.lean` | Initially mixed terminal costs are eliminated by the inherited residue 1 modulo5. An actual descendant edge q→z with q+1≠2z exists. In a unary component this means an exceptional internal multiplier. |
| `DoublingSignedSums.lean` | Positive adjacent doubling implies strict prefix domination and nonvanishing of every nonempty signed subsum of the finite sequence. |
| `CunninghamRayObstruction.lean` | Fermat gives a composite later term and excludes an infinite sequence of odd primes satisfying f(n+1)+1=2f(n). |

The source-to-component wrapper assumes **Ordinary Q** and the exact
complete quotient equation. It does not conceal the separate reduction
from `L₅≤2` to that prime quotient as an already checked theorem.
In a branching component, a non-two edge may occur at a branch whose
smooth factor M is still2; the unconditional edge witness is not called
an unconditional M≠2 vertex theorem.

## 3. Paper theorems and external input

`bounded_exception_chains.md` proves finiteness of the entire unary chain
tuple for fixed positive b and fixed number K of internal multipliers
different from2. All five-costs, multiplier sizes, and pure run lengths
can vary. The full source identity proves nondegeneracy, and the vector
recovers the chain. The only external finiteness input is the published
Evertse–Schlickewei–Schmidt Theorem1.1; the correct chosen group has
rank4K+5 and there are2K+3 variables.

The ESS theorem is not introduced as a Lean axiom. The full finiteness
statement is M. Its elementary signed-sum lemma is K. The published
explicit estimate counts solutions; it does not give an exponent-height
bound here.

`BOTH_FORESTS_COMPACTNESS.md` proves a different conditional theorem:
for every L0,K0 there exists A(L0,K0) bounding a in **all** ExactBalance
solutions with a,e≥1, total leaf count≤L0, and at mostK0 internal
vertices whose smooth multiplier differs from2. This uses a uniform
product tail, diagonal support, exclusion of a finite limiting support
using exact balance, and finally the prime-ray obstruction.

The full compactness theorem is M, and its final ray obstruction is K.
It does not claim a uniform bound on L0 or K0 for original H2. Neither
the existence of a uniform a bound nor general L₅≥3 follows yet.

The source-arithmetic analysis and an independent audit were carried
out separately; the root also checked the exact expansion, ESS rank,
reconstruction formulas, finite-support limit cases, branch count, and
the ray's orientation. Prior tail and ray arguments are explicitly
credited in the reports instead of being presented as new discoveries.

## 4. Exact computation performed this time

The verifier executed exactly these new controls:

- `bounded_exception_check.py`: 9,330 finite integer chains; 116,544
  arbitrary signed subsums; seven complete quotient integer controls.
  These examples can have composite vertices. They are not H2 solutions.
- `auto_frontier_source_check.py`: 52 source labels for26 explicit primes;
  all primality and multiplicative orders certified by complete trial
  division and exact modular arithmetic. It also checks the conditional
  68-prime support's exact abundance, successor ownership, cutoff, and
  valuation weights.

Both exit codes were0. The Python scripts use only the standard library,
and the decision calculations use integers or rational numbers, not
floating-point approximations.

The no103 Graham forcing certificate is an explicitly preserved prior
dependency. Its SHA-256 is
`1e614496b1ed37e2a43501f0dce703f7511081aab64a92fe50fea144412de26a`.
The verifier checks that hash and that the exact rational bound quoted
in the new certificate equals its prior no103 row. The prior long
Graham search was not rerun; it was already checked in the parent.

## 5. Automatic-research reconciliation

`auto_integration_audit.md` documents the fetched primary repository
files. Their Git blob hashes and SHA-256 hashes were verified and their
original bytes retained. The52 root labels need only ExactBalance,
a≡2 mod4, positive odd e, and103∈P. The known parentless3 forcing then
extends this restriction to the whole odd-e H2 branch.

The 68-prime subset itself is not proved mandatory. Conclusions about
the cutoff227903678 and its26 outside parent incidences remain
conditional on that subset. They are not upper bounds on a or e.

The automatic report of69 remaining cases was not replayed or promoted:
the pinned owner-chain archive hash differs from the published file,
and the two required archive JSON files were not available among the
retrieved committed inputs. Those pins were not bypassed.

## 6. Unfinished goals preserved explicitly

- Original H2: no proof of ∃A applying to every solution.
- General L₅≥3: the reset-containing and mixed residual unary chains
  remain; K=0 alone is now excluded in Lean under the complete-quotient
  premises.
- No uniform bound on the total number of leaves or exceptional internal
  vertices has been proved.
- No finite global recursion depth or termination proof for all H2
  branches has been obtained.
- Full compactness, full ESS application, and the numerical small-prime
  forcing are not called Lean-checked.

The shared ledger is maintained on its dedicated branch, separately
from the proof package. Its ending update records this package's
immutable commit and verification result, and preserves other entries.
