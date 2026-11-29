# Erdős 1052 H2 research handoff after global 31/37 forcing — 2026-11-29

## Status: original Left to Solve H2 remains UNSOLVED

**Exact assigned target:** \`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2\`. The unchanged upstream H2 in \`lefttosolve2/open-math-agents/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean\` demands an absolute \(A\) so that \(v_2(n)\le A\) for **all** unitary-perfect n in the residual repeated-five class. No such A has been proved.

### New validated mathematical work (research-only draft PRs)

* PR #33: uniform bounded a iff uniform bound on number of ordinary odd primes for every actual solution family.
* PR #34: explicit elementary conditional \(a\le5\cdot2^k k!\), k=number of ordinary supported odd primes; this does NOT give a global K.
* PR #35: global 7-forcing on the H2 residual class, using complete small-prime/unique-parent forest and an infinite-tail geometric series; 7 uniquely parented.
* PR #36: if a≥7,e≥6 and a or e odd (3 sourced), global 13- and 19-forcing using 38/263 exact complete small candidate sets and infinite-tail rational bounds.
* PR #37 (THIS BRANCH): same sourced-3 class also forces 31 and 37. Two independent small-prime enumerations plus **8 and 342 exact parent-choice cases**, respectively, and infinite tails. Source-3 necessary support includes \(\{3,7,13,19,31,37\}\). The normalized product bounds for excluding 31,37 are respectively \(192/97\) and \(1953/986\), both less than \(2000000/1007877=F(7,6)\).

The last two PRs are computer-assisted proofs based on human-checkable graph/tail estimates and exact \`Fraction\` case checking. **Their new theorems have NOT been compiled by the user's pinned Lean kernel**. They are NOT published original H2 proof submissions.

### Genuine global precursor and limitation

For each arbitrary actual balanced support, ordinary primes have unique ownership across source factors and successors. Descending successor edges ensure every prime above cutoff B either charges to a unique external ancestor above a small q≤B or to a smooth terminal leaf \(2^h5^t-1\). The latter sum is an exactly summable double geometric series over ALL h,t with the mod-3 parity. This is a truly UNIFORM full-prime-tail bound, not merely a finite sieve.

But forcing any finite set of primes does **not** itself bound a or k. Forcing infinitely many primes at once would be sufficient (every actual support is finite), but the current method has no theorem forcing an unbounded family. The original even-even e≡4(mod8) H2 branch (3 not sourced, one special 3-parent b≡2mod3) does not fall within PRs #36–37; its source compatibility and 2/5-adic budgets remain open. Even in the sourced-3 branch, naïvely extending to prime61 does not work: a 30,000-prefix relaxation allowing unique parents of 7/19/31/37 still has a maximal normalized-prime-product upper estimate ≈2.018 after the tail, above the necessary bound. That is a **failure of this relaxation**, not a unitary-perfect counterexample.

### Next decisive mathematical step

Enforce **simultaneously** for one pair (a,e):
1. every ordinary prime factor of BOTH sources \(2^a+1,5^e+1\) (no omitted roots);
2. unique ordinary-prime ownership including source-source, source-successor and successor-successor;
3. exact \(2\)-adic budget \(a=\sum_{p\in P}v_2(p+1)\);
4. exact \(5\)-adic budget \(e=v_5(2^a+1)+\sum_{p\in P}v_5(p+1)\);
5. large external parents of small support primes.

The previous prefix-gap equivalence shows an absolute a-bound is equivalent to a uniform positive difference between the exact normalized support abundance \((1+5^{-e})\prod(1+1/p)\) and 2. A uniform component bound K is another logically equivalent route. **Neither missing global estimate has been proved.**

### Reproduce new code without merging any PR (Windows MSYS2 UCRT64 Git Bash)

\`\`\`bash
cd ~/open-math-agents
mkdir -p .oma/erdos1052-current
git fetch origin research/erdos1052-three-source-forces-31-37-20261129
git show FETCH_HEAD:diagnostics/erdos1052_force_13_19_three_source.py > .oma/erdos1052-current/erdos1052_force_13_19_three_source.py
git show FETCH_HEAD:diagnostics/erdos1052_force_31_37_three_source.py > .oma/erdos1052-current/erdos1052_force_31_37_three_source.py
python -I -X utf8 .oma/erdos1052-current/erdos1052_force_13_19_three_source.py
python -I -X utf8 .oma/erdos1052-current/erdos1052_force_31_37_three_source.py
\`\`\`

Expected markers:
\`\`\`text
THREE_SOURCED_GLOBAL_13_AND_19_FORCING_EXACT_AUDIT_ACCEPTED
THREE_SOURCED_GLOBAL_31_AND_37_FORCING_EXACT_AUDIT_ACCEPTED
\`\`\`

Do not infer from these markers that the H2 Lean proof is accepted, that the original H2 theorem was proved, or that GitHub Actions was executed. The scripts are exact mathematical regression/certification components only.

Source PRs: https://github.com/miracleyacchi-lab/open-math-agents/pull/33 through /37.
