# Independent release scope and R2 source review

## Corrected R2 accepted after independent correction review

The one-line-corrected R2 passed the normal local official checker, including
the assembled `main` and its axiom audit. This acceptance belongs to corrected
SHA256 `7884d55d4077d0d2e571b88d20cf89cab99e91cba7583666d665aec996185c33`.
Both reduction children remain open. The rejected original source and the
exact correction are documented below.

After the original read-only review, the complete normal checker reached the
bridge and `main` and **rejected the original R2 source with a type mismatch**.
The record is
`r2_integrated/attempt_02_latest/verdict.json`, with `verdict: rejected` and
`reason: does not compile`. Its front-end `ok: true` field must not be read as
kernel acceptance. This outcome is a real source error, separate from the
earlier ancestor-build resource timeout. The earlier source-only review did
not detect this annotation mismatch.

The correction changes exactly one line in the declared conclusion of
`ForestCore.exact_balance_of_unitaryPerfect`:

```diff
-        (∏ p ∈ (n.primeFactors.erase 2).erase 5, p+1) =
+        (Finset.prod ((n.primeFactors.erase 2).erase 5) (fun p : ℕ => p + 1)) =
```

The explicit expression multiplies the individual factors `p+1` over the
complete actual ordinary support. That is the pointwise successor product
required by the actual ancestor's balance equation and the forest core's
`bounded_complexity` theorem. This is a correction to the bridge's stated
type, not merely a formatting change and not a new hypothesis.

The cause is confirmed by the pinned primary parser sources:
Mathlib's `Algebra/BigOperators/Group/Finset/Defs.lean` declares the product
body as `term:67`, whereas Lean's `Init/Notation.lean` gives `+` precedence 65.
Consequently the original unparenthesized body parses as
`(∏ p ∈ P, p) + 1`. The corrected explicit function puts `+1` inside every
factor. The source-review JSON records both parser-source hashes and the
relevant declarations.

[R2_BRIDGE_ANNOTATION_REVIEW.json](R2_BRIDGE_ANNOTATION_REVIEW.json) records an
independent byte comparison. The prepared submission and local upstream copy
are identical, with SHA256
`7884d55d4077d0d2e571b88d20cf89cab99e91cba7583666d665aec996185c33`.
Replacing exactly the displayed expression in the untouched raw source
reproduces each corrected file. The forest core before the bridge, the
bridge proof body, both child definitions, and `main` are byte-identical to
their original versions. The actual parent source is unchanged; the common
parent premise chain was independently compared again against each child and
matches after whitespace normalization.

The raw recovered `source/fork_recovery/r2.lean` remains unchanged at SHA256
`5237bdc89cc5594c9e5574d98a4fccb8d9d2acd9cf4ef0f8b3fed028fd9d76da`.
Statements below about its equality with the local submission copy describe
the **initial pre-correction snapshot** only. They are not claims about the
corrected prepared source.

The subsequent normal checker retry **accepted the corrected R2**:
`r2_integrated/attempt_03_bridge_fixed/verdict.json` reports `verdict: accepted`
and `kernel accepted; axioms within propext, Classical.choice, Quot.sound`.
The associated `run.json` records exit 0, the corrected source hash above,
and completion at `2026-12-01T03:11:16.401582+00:00` after 165.971 seconds.
The checker target is the actual parent `...H3_R3.H2`; its reduction still has
the two original open children. Its accepted `main` audit contains exactly
the three standard axioms. A module-documentation style warning remains in
the accepted log; no compilation error or unexpected axiom remains.

This is local acceptance by the normal official checker, with the actual
ancestor imports, assembled source, target guard, and final theorem audit.
It is not acceptance of the unchanged raw source, a proof of either open
child, or a claim that remote GitHub CI has run. This source reviewer read
the completed verdict and run records and did not run another compiler.
The separate frozen auxiliary total remains 20/73.

## Final frozen auxiliary package review

The final independently checked auxiliary total is **six packages, 20 proof
modules, and 73 distinct individually audited public declarations**.
[FRESH_RELEASE_SOURCE_AUDIT.json](FRESH_RELEASE_SOURCE_AUDIT.json) joins the
accepted records, checks every current proof-source SHA256 against its accepted
record, and lists all 73 fully qualified names. There are no duplicate names.
It also checks the original five-source audit driver's hash and the unchanged
four originals used by the extended-grid package. The audit driver is excluded
from the proof-module count. Reproduce this integrity/count check with:

```sh
python3 verification/check_fresh_release.py
```

This command performs no Lean compilation. The source hashes bind the current
files to the separate successful compilation and public-declaration audit
records below.

| Final unit | Proof modules | Audited public declarations | Accepted record |
|---|---:|---:|---|
| Prime ray, including ordered Euler product | 7 | 32 | `lean_new/verification/20261201T023927Z/verification.json` |
| Recovered Friedland auxiliaries | 5 | 10 | `lean_other/verification/20261201T020925Z/verification.json` |
| Original five-adic source | 1 | 9 | `verification/five_source_recheck/20261201T021851Z/verification.json` |
| Classical 5,8 coin arithmetic | 1 | 2 | `lean_portfolio/verification/20261201T022148Z/verification.json` |
| Additional grid coordinate/arithmetic lemmas | 2 | 5 | `lean_recovered_extra/verification/20261201T022436Z/verification.json` |
| Rectangular, circuit, and mixed elementary lemmas | 4 | 15 | `lean_extended/verification/20261201T025745Z/verification.json` |

The final four-module addition checks five rectangular `ArmSpan` constructions,
four combined-arm circuit lemmas, four dual/group-sum/arithmetic lemmas, and two
independent mixed-pencil statements. All 15 public statement headers match
the corresponding original source headers. Its README gives each scope and
records the proof compatibility changes. The complete
`MixedPencilBlocks.variable_blocks` integration, the original geometric rank
connection, the unfinished rectangular glue template, and the construction of
concrete bases satisfying the conditional circuit hypotheses are not covered.
The duplicate Vandermonde source is counted once. Already-upstream rank bands
and finite examples are not claimed as new rank results.

These 73 audited declarations are not 73 independent literature discoveries.
This auxiliary count excludes the assembled R2 submission and its ancestor
builds, and excludes the separately preserved 66-module historical phase9
record. The original review snapshots and the intervening 16/58 count below
are retained as dated records rather than added to the final total.

## Euler-product addition after the initial review

The subsequent ordered Euler-product addition passed a fresh **seven-module,
32-declaration** rebuild and axiom audit at
`lean_new/verification/20261201T023927Z/verification.json`. All six earlier
prime-ray source files remain byte-identical. Three theorems in
`PrimeRayEulerProduct.lean` prove finite telescoping and convergence of the
ordered partial products to a positive irrational limit.

At that intermediate checkpoint the package total was **16 proof modules and
58 distinct individually audited public declarations**, replacing the initial review's
15/55 total below. The original counts and snapshot comparison remain as a
dated record. The single-ray Euler-product corollary is now formally proved;
the multiple-ray forest connection and the off-ray-count forest corollary
are still not part of the Lean proof package. The added convergence statement
is for ordered finite partial products, not an extra `HasProd`/`tprod` theorem.

## Initial review

Review date: 2026-12-01 UTC. This review read the release summaries, inventories,
accepted source files and verification records, and the original R2 bridge/main
with their actual ancestor theorem statements. It ran no Lean build and did not
edit the root-owned release documents. The reviewed file hashes and mechanical
premise comparison are in [RELEASE_SCOPE_QA.json](RELEASE_SCOPE_QA.json).

## Findings requiring a release-text update

### 1. Explain the correct initial prime of a constant-gcd block

`release/RESEARCH_RESULTS.md` §2.1 has the correct endpoint theorem and cap, but
its proof sketch uses `p_i mod p_0` immediately after passing to a constant-gcd
block. In the actual proof, the block begins **after its prime labels exceed
`R`** and is reindexed at its own initial prime `b=p_s>R`. This ensures that
`b` is coprime to every block multiplier, because those multipliers are at most
`R`. The short initial part is controlled by `max(p_0,R²)`.

Suggested replacement for that part of the sketch:

> 素数ラベルが R を超えた後の gcd 一定区間を取り、その区間の初項
> b=p_s で再番号付けする。b>R なので、b は各倍率と互いに素である。
> 正規化した余りと p_i mod b の組には後退一意性があり、状態の衝突は
> より大きい素数が b で割れる矛盾を生む。この区間の長さは H b 未満
> である。R 以下の先行部分を越える最初のラベルは max(p₀,R²) 以下で、
> gcd 状態の有限帰納法と合わせて全体の B_Q を得る。

The separate `PrimeRayFiniteBlock.prime_block_length` is precisely a
smooth/free block theorem, or equivalently its sibling uses cross-coprimality
and coprimality of the initial prime with every multiplier. It is not an
unqualified `N<H*p_0` conclusion of every endpoint instance.

### 2. Correct the working directory in submission commands

At the reviewed tree, the script is `release/tools/submit_pr.py` and JSON
configurations belong to `submissions/` under `submission_preparation_20261201`.
`release/SUBMISSION_GUIDE.md` says to run `tools/submit_pr.py submissions/...`
from “this directory,” which combines the two different bases.

Use, from `submission_preparation_20261201`:

```sh
python3 release/tools/submit_pr.py submissions/erdos1052-r2.json
python3 release/tools/submit_pr.py submissions/erdos1052-r2.json --submit
```

Alternatively, from `release`, the configuration path must start with
`../submissions/`. Ensure the configuration has actually been generated before
listing the command as ready to execute.

### 3. Update the summary to include all five fresh verified units

The reviewed summary and guide name the six-module prime-ray unit and the
five-module Friedland auxiliary unit, but not all three later verified units.
The correct current total is **15 proof modules and 55 distinct individually
audited public declarations**, as follows:

| Unit | Proof modules | Audited public declarations | Accepted record |
|---|---:|---:|---|
| Prime ray | 6 | 29 | `lean_new/verification/20261201T020134Z/verification.json` |
| Recovered Friedland auxiliaries | 5 | 10 | `lean_other/verification/20261201T020925Z/verification.json` |
| Original five-adic source | 1 | 9 | `verification/five_source_recheck/20261201T021851Z/verification.json` |
| Classical 5,8 coin arithmetic | 1 | 2 | `lean_portfolio/verification/20261201T022148Z/verification.json` |
| Additional grid coordinate/arithmetic lemmas | 2 | 5 | `lean_recovered_extra/verification/20261201T022436Z/verification.json` |

The audit driver files are not additional proof modules. The nine entries in
the original five-adic audit are selected public declarations; “55 audited”
does not mean that these files contain only 55 public declarations altogether.
They are also not 55 independent literature discoveries. The 66 old phase9
modules and their 293 historical audited declarations are a separate historical
record, with overlap in results and names; these totals must not be added as
new independent achievements.

The top-level U02 update in `ERDOS_SUBMISSION_INVENTORY.md` should additionally
link the new fresh five-adic recheck rather than report recovery alone. Its
historical entries can remain marked as historical. The new recovered grid
modules add one explicit cross-coordinate action and arithmetic candidates
for every `a≥5`; neither completes all geometric bridges. The coin module
proves classical representability for `n≥28` and confines nonrepresentable
absolute values below 28; it proves no Collatz sequence assertion.

## Statement and edge-case checks: passed

The finite endpoint summary agrees with
`ExplicitEndpointBound.explicit_endpoint_bound`:

- `C,D,E,N` are natural; `C=0` is permitted, while `D,E` are strictly positive.
- Every label including both endpoints `0,…,N` is prime. There is no odd-prime
  restriction, so `p_0=2` is permitted.
- Every actual edge `i<N` has `m_i≥2` and both exact recurrences.
- `A_0` can be zero or any other natural number. `A_0=1` is not needed in
  this finite theorem.
- `N=0` is included; the edge hypotheses and edge-multiplier conclusion
  are then vacuous.
- The cap is independent of `C` and the multiplier word, but depends on
  `p_0,D,E`. No statement applies to `E=0` or arbitrary signed defects.
- The infinite normalized-limit theorem adds `A_0=1`, keeps primality at
  every index, and permits arbitrary natural multipliers at least two.
  It proves existence and irrationality of the limit of any such ray;
  it does not construct a ray under a prescribed multiplier restriction.

The full-five-quotient boundary is correctly stated in inventory U06:
`actual_complete_quotient_has_non_two_edge` can be witnessed by a branch
whose smooth multiplier equals 2. It must not be paraphrased as a theorem
that `Ktotal≥1`. The new exact theorem catalogue explicitly records this.

## Initial R2 snapshot: exact child quantifiers and parent hypotheses

Read source: `source/fork_recovery/r2.lean`, SHA256
`5237bdc89cc5594c9e5574d98a4fccb8d9d2acd9cf4ef0f8b3fed028fd9d76da`.
At the initial review it was byte-identical to the local submission copy in
`upstream/reductions/`. The one-line correction above supersedes that equality
for the current prepared copy.

The actual parent is
`OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3.H2`.
Its body has the form `∃ A, ∀ n, Ω(n) → padicValNat 2 n ≤ A`.
Whitespace-normalized source comparison confirms that the full premise
chain `Ω(n)` is exactly repeated in each new child:

```text
H1: ∃ L0, ∀ n, Ω(n) → L(n) ≤ L0
H2: ∀ L0, ∃ K0, ∀ n, Ω(n) → L(n) ≤ L0 → K(n) ≤ K0
```

In particular `Ω` includes the same unitary-perfect predicate, unique repeated
odd-prime condition, `e≥41`, conditional odd-exponent congruence, finite
congruence exclusions, `8∤e`, and exceptional-divisor exclusions as the parent.
`Odd e` itself has not been added as a premise. The parent's allowed even-e
cases are preserved. All count predicates use the full ordinary support.

The source order in `main` is correct: obtain `L0`, then `K0` for that `L0`,
then a uniform exponent witness `A`, and only then introduce `n` and its
premises. The final `le_max_left` extracts the required dyadic bound from
the core's stronger bound on `max(a,e)`. This is not a pointwise bound whose
witness can vary with `n`.

## Initial R2 snapshot: bridge to the actual ancestor

`ForestCore.exact_balance_of_unitaryPerfect` invokes the actual theorem
`OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one`.
Its imported statement accepts a unitary-perfect `n`, a prime factor `z≠2`,
and exponent one for every other prime factor except 2 and `z`.

The bridge sets `z=5`. The unique repeated odd-prime equivalence gives
`5²∣n`, hence `5∈n.primeFactors`. For every other ordinary prime divisor,
positivity of its factorization exponent and prohibition of exponent at
least two give exponent exactly one. The ancestor's filtered support
`(n.primeFactors.erase 2).filter (fun r => r∉{5})` is rewritten to
`(n.primeFactors.erase 2).erase 5`. Membership supplies the prime, not-2,
and not-5 conclusions. Finally `Nat.factorization_def` rewrites the binary
exponent to `padicValNat 2 n`, and commutativity rewrites `1+5^e` to `5^e+1`.

At the initial source-only review, no obvious namespace mismatch, missing
parent premise, or support substitution was found. The checker record then
available had stopped at its ancestor-build resource timeout and could not
validate the uncompiled bridge/main. The subsequent full check did find the
annotation error documented above. The source-only review should therefore
not be used as evidence that the original assembled source compiled.
