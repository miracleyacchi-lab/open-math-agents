# Original five-adic source theorem: fresh strict verification

The recovered `source/five_source_prior/Erdos1052FiveSourceBound.lean` and its
original `Erdos1052FiveSourceBoundAudit.lean` were compiled without source edits
on 2026-12-01. Both checks passed. The audit printed the dependencies of its
nine selected public theorems; only the usual Lean/Mathlib axioms `propext`,
`Classical.choice`, and `Quot.sound` occur. No conjectural axiom is added.

The source SHA256 remains
`61fddefd691b508de3149b6b4edb0aec421432321dd224fac824576ba75e6cae`.
This is a fresh local kernel check of the original standalone result, not a
claim of official CI acceptance of any pull request. No FormalConjectures
checkout or recovered source was modified. The historical checker was not used.

## Exact mathematical scope

For a finite set `P : Finset ℕ` whose members are prime, suppose

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.
\]

The module proves `¬ 125 ∣ 2^a + 1`, and hence
`(2^a + 1).factorization 5 ≤ 2` and `padicValNat 5 (2^a + 1) ≤ 2`.
The strongest versions require neither `a > 0` nor explicit exclusions
`p ≠ 2, 5`; the final compatibility wrapper retains those original hypotheses.
There is no bound on the number of primes in `P`. This is a bound on the
five-adic valuation of the binary source, not an absolute bound on `a` or `e`.

The argument shows that divisibility by 125 forces `a = 50 * u` for odd `u`.
Then 41 and 101 both divide the source, and their two successors each supply
a factor 3. The exact prime balance permits only one occurrence of 3.

## Evidence and reproduction

- Latest record: [verification.json](20261201T021851Z/verification.json)
- Original source log: [Erdos1052FiveSourceBound.log](20261201T021851Z/Erdos1052FiveSourceBound.log)
- Original audit log: [Erdos1052FiveSourceBoundAudit.log](20261201T021851Z/Erdos1052FiveSourceBoundAudit.log)
- Reproducible checker: [verify.py](verify.py)

From the enclosing `submission_preparation_20261201` directory:

```sh
python verification/five_source_recheck/verify.py
```

For another checkout, supply `--mathlib PATH`, `--lean-bin PATH`, and optionally
`--source PATH`. The checker verifies Lean 4.33.1, Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`, the original source hash, a new empty
output directory, the exact original audit list, and preservation of both
input files. Every compiler invocation uses:

```text
-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true
```

The full command lines and source/audit SHA256 values are recorded in the JSON.
