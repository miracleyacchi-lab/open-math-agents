# OEIS A153330 conjecture 3: arithmetic reduction, not a proof

**Exact formal target:** \`OeisA153330.conjecture3\` in
[FormalConjectures/OEIS/153330.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/153330.lean).

The sequence is
\[
a(n)=\mathrm{CollatzSteps}(n+1)-\mathrm{CollatzSteps}(n),
\]
defined as \`none\` when a stopping time is not known to exist. The goal asks
for \`|a(n)|=5x+8y\`, x,y≥0, with *positive signed terms* \`a(n)=1,3,6\`
exempted.

## Exact elementary reduction

The numerical semigroup \`5ℕ+8ℕ\` has Frobenius number 27.
For all v≥28, choose y from the residue table:

| v mod 5 | y | 8y |
|---|---:|---:|
| 0 | 0 | 0 |
| 1 | 2 | 16 |
| 2 | 4 | 32 |
| 3 | 1 | 8 |
| 4 | 3 | 24 |

If v≥28 and v mod 5=r, then v≥8y in each row, so
\`x=(v-8y)/5≥0\` is integral. Thus every v≥28 is representable.

For 0≤v<28 the **exact nonrepresentable list** is
\[
F=\{1,2,3,4,6,7,9,11,12,14,17,19,22,27\}.
\]
Consequently the entire open conjecture is logically equivalent to showing
the \`a(n)\` **never** takes any signed value \`v\` with \`|v|∈F\` and
\`v∉\{1,3,6\}\`. There are **25 forbidden signed values**; this is a
finite alphabet of possible obstructions but still infinitely many
possible indices n. Computing finitely many terms never proves this
unbounded avoidance property.

The arithmetic lemma is encoded (UNVERIFIED by Lean) in
[\`FiveEightCoinArithmetic.lean\`](./FiveEightCoinArithmetic.lean).
It does **not** establish the unbounded Collatz sequence property.

## Independent finite exploratory scan

[\`a153330_conjecture3_audit.py\`](./a153330_conjecture3_audit.py) computes
exact Collatz steps using integer arithmetic, memoization and cycle
detection, on all indices 1≤n≤100000. The only values with
\`|a(n)|∈F\` seen in the scan were:
- \`a(1)=1\`;
- \`a(2)=6\`;
- \`a(4)=a(5)=3\`.

No counterexample was found in the finite range. This is **not**
evidence of a universal proof, nor proof of Collatz termination in
general. The finite observation also agrees with the separate
\`conjecture2\` on positive exceptions.

## Exact-statement caveat

The source prose exempts absolute values \`|v|=1,3,6\`, whereas the
pinned Lean formalization assumes only \`v≠1, v≠3, v≠6\`. This makes
the Lean statement **strictly stronger at negative** \`v=-1,-3,-6\`.
A future discovery of such a negative value could refute the formal
statement without refuting the intended unsigned exclusion. This
possible mismatch must be reconciled with the formal-conjectures
maintainers before claiming mathematical resolution.

The resulting target is more concrete than a universal abstract
inequality but may still require new deep ideas about stopping-time
differences. It is an exploratory *third candidate*, not automatically
more solvable than the Erdős 151/556 options.

Reproduction:
\`\`\`sh
python3 -I -B -X utf8 diagnostics/a153330_conjecture3_audit.py --limit 100000
\`\`\`
Expected status: zero counterexamples in the chosen cutoff; no global
conclusion. To promote any proof, require the exact source target,
standard Lean axioms, all open proof obligations discharged, and an
accepted checker verdict.
