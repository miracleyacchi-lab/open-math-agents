# 7×9×9 finite tensor proof: exact dependency and verification ledger

Updated 2026-11-29 JST. This is a status ledger, **not** a claim that the
entire Friedland generic-rank conjecture has been proved.

## Exact target

`OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2.H1`
is the isolated 7×9×9 finite bounded tangent-spanning statement. Its
parent reduction [upstream #22061](https://github.com/lefttosolve2/open-math-agents/pull/22061)
merged 2026-11-28T13:55:41Z. That parent still has an unbounded H2 obligation;
even closing 7×9×9 does **not** prove the complete conjecture.

## Proof dependency tree

```text
R2.H1 (7×9×9 bounded tensor tangent spanning)
  <- R2.H1.R1.main [fork PR #8; official checker accepted]
       H1 (basis rows 0..161)
         <- R2.H1.R1.H1.R1.main [fork PR #13; official checker accepted]
              H1 (rows 0..80) [fork PR #14; official check pending]
              H2 (rows 81..161) [fork PR #15; official check pending]
       H2 (rows 162..323) [fork PR #10; official checker accepted]
       H3 (rows 324..485) [fork PR #11; official checker accepted]
       H4 (rows 486..566) [fork PR #12; official checker accepted]
```

Both reduction proofs preserve all original 567 tensor coefficients and
the same binary 25-point factor arrays. There are no omitted rows, and
the statement is not weakened in either reduction.

## Verification evidence

- [PR #8 official check](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46158346593)
- [PR #13 official check](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46167336899)
- [PR #10 official check](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46164041153)
- [PR #11 official check](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46164047391)
- [PR #12 official check](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46163942389)
- [PR #14 official check, pending when recorded](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46167431506)
- [PR #15 official check, pending when recorded](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46167436931)
- [Independent five-leaf exact GF(2) audit](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46168002225): independently reconstructs all 625 columns, checks all 567 right-inverse equalities, exact factor array match on both reductions, and full nonoverlapping row coverage. **Successful**.

All accepted official checks report the standard axioms
`[propext, Classical.choice, Quot.sound]` and no `sorryAx`.
The failed original 162-row H1 submission [PR #9](https://github.com/miracleyacchi-lab/open-math-agents/pull/9)
was rejected **for 30-minute timeout only**.

The additional independent Lean five-module linker
[workflow](../.github/workflows/seven-nine-five-proof-integration.yml)
is being checked in the branch `research/seven-nine-five-proof-chain-20261129`.
It compiles the five immutable original source files with only namespace /
final declaration alpha-renaming and then constructs the original target
using the two accepted reductions. Its run status must be checked before
claiming end-to-end Lean linkage.

## Upstream submission sequence

The current ChatGPT GitHub integration can change the user's fork but
**cannot open an upstream PR in lefttosolve2/open-math-agents** (403 permission).
Once all seven leaf/reduction checks are accepted, upstream submission must
be authorized and carried out by the user's GitHub account. Each PR must
contain exactly **one new reduction or proof file**. Target `main` in the
correct dependency order: #8 parent reduction, #13 nested reduction, then
#14/#15 and #10/#11/#12 leaf proofs. Do not bundle multiple files into one
upstream PR; a prerequisite reduction must be merged before upstream CI
will recognize its dependent step.

Before any final declaration that the 7×9×9 step is closed, confirm
(1) all five leaf proof verdicts accepted, (2) both reduction verdicts
accepted, (3) the formal composed Lean theorem has no `sorryAx`, and
(4) that its exact target is `R2.H1`. None of this resolves the remaining
unbounded R2.H2 of the entire Friedland conjecture.
