# Automatic-research integration audit and a source restriction for the odd-e branch

Date: 2026-11-30.

This audit began from the shared ledger at commit
4b5b869a7ba5c5808c65e5062f758fc3bcd189bb and inspected the cited automatic
research commits through cbe0f9b09b06e85f6acb49133e48c5ad27cd16ef.
All GitHub access was read-only. No ledger, PR, comment, or desk note was
changed by this task.

## 1. Main findings

There is a useful scope improvement that does not require extending the
77-branch search:

**Theorem A.** Let a finite ordinary-prime support \(P\) satisfy
\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]
Assume \(a\equiv2\pmod4\), positive odd \(e\), and \(103\in P\).
None of the following 26 primes divides either source \(2^a+1\) or
\(5^e+1\):
\[
\begin{aligned}
\mathcal Q=\{&
1249,1993,2917,4999,5077,15607,31981,79999,\\
&102259,160183,199999,204793,327619,409579,524287,\\
&635149,639949,655351,1249939,1249999,1310719,\\
&2499949,3276799,3291949,4095199,4194271\}.
\end{aligned}
\tag{1}
\]
Consequently, every \(q\in\mathcal Q\cap P\) has an ordinary parent.
This theorem does not assume \(1951\in P\), the 33-prime core, or the
68-prime set.

**Odd-H2 corollary.** The previously verified phase 4 Graham certificate
forces \(103\in P\) whenever \(3\) is parentless in the remaining H2
range. For odd \(e\), \(3\) is directly supplied by \(5^e+1\), and the
established parity result gives \(a\equiv2\pmod4\). Theorem A therefore
applies to every solution in the odd-\(e\) H2 branch. This does not
extend the conclusion to all even-\(e\) branches.

The 68-prime conditional result remains separate:

**Theorem B.** Suppose, in addition to the odd-\(e\) hypotheses, that
the explicit 68-prime set \(S\) from the automatic certificate is
contained in \(P\). Then
\[
P\cap[1,227903678]=S.
\]
All 26 elements of \(\mathcal Q\), now the frontier of \(S\), have
parents above \(227903678\). These are 26 parent incidences; they
need not be 26 different parents. Every ordinary source root other
than the five-source root \(3\) is above the same cutoff.

These are source restrictions and conditional structure theorems.
They do not prove that \(S\) is mandatory, eliminate the whole
68-prime branch, or bound \(a\) absolutely.

## 2. What the automatic commits actually establish or assume

| Commit | Content inspected | Exact scope |
|---|---|---|
| 90514cce0209bd3be190f6589796b12bb8002b01 | Rational LP dual checker | Conditional on the earlier 33-prime mandatory-core claim in odd \(e\), with \(1951\in P\). Gives lower bounds on weight/count, not an absolute upper bound. |
| 81ab975bac4135eff0d0cc6a25317e579fdd08eb | Root-source audit report and later committed checker | Tests 302 source labels for 151 possible frontier primes under the same core condition. The three unresolved source labels do not constitute an all-H2 root classification. |
| bbf713f9509b37ba6a1eccfed49b40efe1c00a54 | Fifty-prime prefix exclusion report | Assumes a specific exact prefix at \(5{,}000{,}000\), odd \(e\ge41\), \(a\equiv2\pmod4\). Excludes that prefix, not every support containing it. |
| a78b692e910a4d1025f244ec1fe4f4cdd53e1bb1 | Adaptive-cutoff report | The 68-prime set is a relaxation witness, not a proved universal support. Its product yields a larger exact-prefix cutoff if it is contained in an actual support. |
| 57ba9bbcc24498217344e696e736e2f8b2ebafeb | Disjoint-frontier checker and report | Assumes only \(S\subseteq P\), odd \(e\ge41\), \(a\equiv2\pmod4\). Reports 77 possible least outside primes. The exact-prefix property is derived, not an extra hypothesis. |
| 43f9df969adb01808235fb7aa75fd6eb2044852b | Two-step multiplier checker and report | Same conditional \(S\subseteq P\) scope. Reports five exclusions and 72 remaining first-prime cases. |
| cbe0f9b09b06e85f6acb49133e48c5ad27cd16ef | Pinned recursive prefix wrapper | Works only on prior remaining first-prime cases at least \(2.9\cdot10^9\). Reports three further closures, leaving 69; this audit has not replayed those closures. |

In particular, the latest work is not a reduction of every H2 solution
to 69 cases. The unproved passage from arbitrary support to this
particular 68-prime subset is material.

The reports explicitly preserve these limitations. The labels “all
sizes” or “global upper bound” refer to complete estimates beyond
the numerical cutoff within a conditional branch.

## 3. Reproduction gap at the latest pinned wrapper

The cbe0f9b wrapper requires three exact archive files:

| Required file | Required SHA-256 |
|---|---|
| owner_chain.py | faf7dece1d23986b8820ac7dc1e2d2a60d01a9cac9383468945c796e98909285 |
| prior_result.json | 2fe21772c2df064e05ea1cac76a21909d795602ee8a52f2cd9eb31f592d68fc1 |
| owner_result.json | 94660766f1aa70078b6a92929f3262214665880cc5820731b873620b843b6a2d |

The published dependency
diagnostics/erdos1052_owner_chain_20261130.py has Git blob
43d3d3857aeddedf22097aeb022049ce7ae8db4d and SHA-256
d92b0f54f3c2589e48c93a3ef3f9ac2b0f131b693f4346a4163f918a27159c3f.
The same blob is present at the latest cbe0f9b commit. Merely renaming
this published file to owner_chain.py does not satisfy the pin.

The two required result JSON files are absent from the inspected
diagnostics tree, which has 87 entries and no subdirectories. The
wrapper itself describes these inputs as coming from a previous ZIP.
That exact archive was not available in the retrieved material.

This discrepancy does not show that the mathematics is false. It
means the committed files alone do not reproduce the pinned
three-branch closure byte for byte. The pin was not removed or
substituted. The appropriate status is “reported conditional 69-case
remainder; exact pinned replay not performed here.”

The nonrecursive tree inventory and every retrieved blob's identity
are preserved in auto_sources. No large repository-wide recursive
tree was fetched.

## 4. The reusable source-ownership principle

Ordinary valuations of (E) imply that an ordinary prime can occur
exactly once across the two sources and all successors. In particular,
if \(r\mid p+1\) with \(p\in P\), then \(r\) cannot divide either
source.

Let \(q\) be an odd prime different from the source base \(b\), and put
\[
o=\operatorname{ord}_q(b).
\]
If \(q\mid b^h+1\), then \(o=2d\) and
\[
h=d\,t\quad\text{for an odd positive integer }t. \tag{2}
\]
Therefore
\[
b^d+1\mid b^h+1. \tag{3}
\]
Thus every prime divisor of the half-order source \(b^d+1\) must be
supplied by the same actual source. Finding one already-owned
ordinary prime in that smaller source excludes \(q\) as a root.
This principle has no bound on \(h,q\), or the support size.

The parity assumptions yield the exact order layers
\[
q\mid2^a+1\Longrightarrow \operatorname{ord}_q(2)\equiv4\pmod8,
\]
\[
q\mid5^e+1\Longrightarrow \operatorname{ord}_q(5)\equiv2\pmod4.
\tag{4}
\]
These follow from \(v_2(o)=v_2(h)+1\) in (2).

Under the weaker premise \(103\in P\), successor closure alone gives
\[
103+1=8\cdot13,\qquad13+1=2\cdot7.
\]
Hence \(13\) and \(7\) are already owned ordinary primes.
No other part of the 33- or 68-prime set is needed for this ownership
obstruction.

There is a second obstruction specific to positive odd \(e\).
The five source supplies \(3\). A source divisor \(r\equiv2\pmod3\)
would put \(r\) in \(P\), and its successor would supply another
factor \(3\), contradicting ordinary multiplicity one. The finite
certificate uses only \(r=23\) and \(r=29\) for this case.

## 5. All 52 source labels checked independently

The standalone checker auto_frontier_source_check.py uses complete
trial division and exact modular powers. For each of the 26 primes
it computes both multiplicative orders, verifies their minimality,
and classifies the corresponding source labels.

There are 38 wrong-order-layer exclusions. The 14 labels in the
correct order layer are excluded as follows:

| \(q\) | Source base | Half order \(d\) | Prime dividing \(b^d+1\) | Contradiction |
|---:|---:|---:|---:|---|
| 1249 | 2 | 78 | 13 | Already supplied by 103 |
| 1993 | 2 | 498 | 13 | Already supplied by 103 |
| 2917 | 2 | 486 | 13 | Already supplied by 103 |
| 5077 | 2 | 2538 | 13 | Already supplied by 103 |
| 15607 | 5 | 7803 | 7 | Already supplied by 13 |
| 31981 | 2 | 3198 | 13 | Already supplied by 103 |
| 160183 | 5 | 8899 | 23 | Successor duplicates source 3 |
| 204793 | 2 | 17066 | 29 | Successor duplicates source 3 |
| 524287 | 5 | 37449 | 7 | Already supplied by 13 |
| 635149 | 2 | 317574 | 13 | Already supplied by 103 |
| 639949 | 2 | 319974 | 13 | Already supplied by 103 |
| 2499949 | 2 | 113634 | 13 | Already supplied by 103 |
| 3291949 | 2 | 49878 | 13 | Already supplied by 103 |
| 3291949 | 5 | 91443 | 7 | Already supplied by 13 |

The resulting counts exactly match the prior report: 38 order-layer,
12 owned-prime, and 2 bad-prime obstructions. The JSON includes all
52 labels, not merely this shorter table: exact orders,
factorizations of \(q-1\) and the orders, modular minimality tests,
half-order residues, and the existing-parent or bad-prime witness.

This proves Theorem A by (2)–(4). It does not rely on the unformalized
claim that the 33-prime core is mandatory.

## 6. Integration with the previously verified Graham forcing

The phase 4 no-exception certificate, with parentless \(3\) and
\(103\) absent, gives
\[
F(P)\le U_{103}=1.984834627332416\ldots<R(14,41).
\]
That complete-tail certificate was already executed and audited;
it is not rerun here. Its full JSON has SHA-256
1e614496b1ed37e2a43501f0dce703f7511081aab64a92fe50fea144412de26a.
The standalone checker embeds the exact quoted rational value
and checks its comparison with \(R(14,41)\).

For an odd-\(e\) H2 solution, ordinary ownership makes \(3\)
parentless, and the established small-exponent result gives
\(a\ge14\). Thus \(103\in P\), and Theorem A applies without any
1951/33-core/68-prefix assumption. This is the scope improvement
obtained by integrating the two research streams.

The global source-ownership lemma itself is previously used in
the automatic research; it is not claimed as a new mathematical
idea. The additional conclusion here is the verified removal
of the large-core premise for these specific 26 source labels.

## 7. What follows if the 68-prime subset actually occurs

The checker independently verifies all 68 primes, their complete
successor closure, uniqueness of the internal owners, and the
26-element frontier. Let
\[
B=\prod_{p\in S}(1+1/p)<2.
\]
For any additional prime \(r\in P\setminus S\),
\[
B(1+1/r)\le F(P)<2,
\]
so
\[
r>\frac{B}{2-B},\qquad
\left\lfloor\frac{B}{2-B}\right\rfloor=227903678.
\tag{5}
\]
This proves the exact-prefix assertion from \(S\subseteq P\).

Every frontier prime is excluded from both sources by Theorem A
and has no parent within \(S\). Exact supply therefore gives a
unique parent outside \(S\), hence above the cutoff. Several
frontier primes can share one parent; the certificate counts
incidences, not distinct parent vertices.

Every nonfrontier vertex other than \(3\) is already owned by a
successor in \(S\). Thus every ordinary root at most the cutoff
is excluded, apart from the five-source root \(3\).
Equivalently, both
\[
\frac{2^a+1}{5^c},\qquad\frac{5^e+1}{6},
\quad c=v_5(2^a+1),
\]
have all their prime divisors above \(227903678\).
In this odd-\(e\) setting \(c=1\): the no-bad-prime sign modulo
3 makes \(c\) odd, and the previously proved source bound
\(c\le2\) leaves \(c=1\).

The exact support weights are
\[
\sum_{p\in S}v_2(p+1)=288,\qquad
1+\sum_{p\in S}v_5(p+1)=74.
\]
Hence \(a\ge290\) after the \(2\pmod4\) restriction, and odd
\(e\ge75\); the original H2 condition \(e\equiv1\pmod6\)
further gives \(e\ge79\). These are conditional lower bounds.
They supply no upper bound on either exponent.

## 8. Audit of the unbounded-tail and recursion logic

The inspected disjoint-packing and two-step reports have the
necessary all-size coverage mechanisms:

- The adaptive cutoff (5) is a deduction, not an assumed
  maximum prime or an arbitrary truncation.
- Below the first-parent window, another outside child is
  excluded by the explicit inequality
  \(2\min(\mathcal Q)(L+1)>M+1\).
- Above that window, complete ancestor-chain bounds are used.
- Smooth terminal chains outside the finite rectangle are
  covered by explicit geometric strips; upward rational
  rounding is used inside it.
- Distinct suppliers must consume disjoint frontier blocks,
  and the packing recursion enforces this necessary condition.
- The deep wrapper records budget, depth, or window stops as
  unresolved. It counts a branch closed only when every child
  has a proof-producing closed status.

I found no structural reason in these mechanisms to reject the
conditional mathematical approach. However, the current audit
does not certify the 69-branch numerical output: the pinned
inputs are missing/mismatched as described in Section 3, and
the large search was deliberately not repeated.

The all-odd-H2 source restriction does not automatically give a
better full-product upper bound. Large suppliers can still have
arbitrarily small abundance increments, and the root restrictions
alone impose no finite search depth. No stronger numerical gap
for all odd-\(e\) supports is asserted.

## 9. Verification and provenance

Run the standalone arithmetic certificate with:

    python -I -S research_phase5/auto_frontier_source_check.py

It requires only Python's standard library and writes its JSON
beside the script. The run completed with exit code 0. The
77-branch, 72-branch, and 69-branch searches were not rerun.
No new Lean kernel acceptance is claimed.

Retrieved files are preserved byte-for-byte in auto_sources.
retrieval_provenance.json records source commit URLs, Git blob
SHAs, SHA-256 hashes, and independent verification of each
Git blob hash. cbe0f9b_diagnostics_tree.json records the exact
nonrecursive directory inventory.

Primary repository references:

- [Shared ledger](https://github.com/miracleyacchi-lab/open-math-agents/blob/4b5b869a7ba5c5808c65e5062f758fc3bcd189bb/diagnostics/ERDOS1052_SHARED_LEDGER.md).
- [Disjoint frontier report](https://github.com/miracleyacchi-lab/open-math-agents/blob/cbe0f9b09b06e85f6acb49133e48c5ad27cd16ef/diagnostics/ERDOS1052_H2_DISJOINT_FRONTIER_20261130.md).
- [Two-step report](https://github.com/miracleyacchi-lab/open-math-agents/blob/cbe0f9b09b06e85f6acb49133e48c5ad27cd16ef/diagnostics/ERDOS1052_H2_OWNER_CHAIN_20261130.md).
- [Pinned recursive wrapper](https://github.com/miracleyacchi-lab/open-math-agents/blob/cbe0f9b09b06e85f6acb49133e48c5ad27cd16ef/diagnostics/erdos1052_pinned_prefix_tree_20261130.py).
- [Original root-source audit](https://github.com/miracleyacchi-lab/open-math-agents/blob/81ab975bac4135eff0d0cc6a25317e579fdd08eb/diagnostics/ROOT_SOURCE_AUDIT_20261130.md).

The proper integration status is M+C for Theorem A and its
odd-H2 corollary, with the previously verified Graham result
as an explicit dependency. Theorem B remains conditional on
the 68-prime subset. The original uniform H2 bound remains
unproved.
