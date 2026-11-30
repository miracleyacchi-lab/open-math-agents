# One-solution proof-route design for Erdős 1052 H2

2026-11-30. **H2 is not proved.** This package audits PR #40–#49 and designs a
single-solution mechanism for a uniform bound on the binary exponent.

Start with `single_solution_route.md` (Japanese). The exact original target is
in `target_H2.txt`. No new exponent filter is added to that target.

## Main mathematical separation

Already justified from one exact solution:

- For a≥24, the binary forest's weighted cost W=Σ(h+2t) satisfies a/2<W≤a.
- Its leaf count satisfies L³≤8a².
- Complete source-frontier expansion has exact integer defect recurrences.

Missing arithmetic theorem:

- An a,e,P-independent compression estimate W≤C(L+1)a^(1/4), or a concrete
  collision/branch-accounting theorem that proves it.
- In particular, constructing a source cofactor does not yet charge it to a
  fresh branch. Reusing the same cofactor in several paths must be controlled.

Verified closing implication:

- If that compression holds, then a<(6C)^12 for a≥24, uniformly in e and P.

No unbounded family of exact solutions is produced or ruled out by this package.

## Contents and verification scope

- `single_solution_route.md`: main route, quantitative threshold, exact source
  registers, explicit missing kernel, failure tests, finite-certificate alternative.
- `pr40_49_audit.md`: all ten research PRs, pinned heads and source hashes,
  mathematical scope, precision-loss audit, prior e67 provenance correction.
- `budget_route.md`, `cut_route.md`: detailed independent analyses.
- `source_completeness_probe.md`: complete binary sources and exact frontier controls.
- `ConditionalCompression.lean`: five elementary conditional arithmetic theorems.
- `InternalDefect.lean`: five integer-algebra frontier theorems.
- `source_completeness_probe.py`: finite source factorizations with recursive Lucas
  verification, path/cofactor controls, and three known exact-balance controls.
- `root_order_probe.py`: finite stress test of a stronger local order conjecture,
  which is not adopted as a theorem.
- `pr_snapshots/`: hash-preserving snapshots of the reviewed research sources.
- `external_source_check.md`: limited primary-source check of one proposed input.

The two new Lean files use only `propext`, `Classical.choice`, `Quot.sound`.
They do **not** formalize the entire forest construction or prove the compression
estimate. The earlier e67 Lean snapshot is source provenance, not a newly checked
file in this package. PR #40–#49's Python workflows are not Lean proof acceptance.

## Reproduce

Use Python 3 with SymPy, Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474` with the imported modules cached.
Put the corresponding `lake` on PATH, then run:

```bash
python verify.py --mathlib /absolute/path/to/mathlib
```

The verifier checks all 41 reviewed source blob hashes, compiles both new Lean
files to a fresh temporary directory, audits ten printed theorem axiom lists,
and runs the targeted exact Python checks. Logs and a scope-explicit JSON report
are written under `verification/`.

The previous research package remains at commit
`ebe161c2970596886fb7a447966d2365b0881808` in the same repository. This package
corrects the novelty attribution of the 67 exclusion: the mathematical result
already appeared at commit `46c6cf7ea41400edd8144bb96b24854e2cad57c4`.
