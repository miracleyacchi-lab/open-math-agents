# Erdős 1052: PR #40–#49 audit for a proof inside one exact solution

Audit date: 2026-11-30.

## 1. Scope and verification status

The relevant repository is **miracleyacchi-lab/open-math-agents**, not the upstream repository with much larger PR numbers. The ten PRs are a stack of **open draft research PRs**; none is merged and none claims the original H2. Their heads are pinned below. The default branch main was observed at 2c51b93c40315f0d44015065a3363a1ce9b3503f. A root AGENTS.md request on main returned 404; the user's instructions still apply.

All changed Markdown notes and Python programs were fetched at their PR heads: **41 exact source snapshots**, including the corrected #40 note as changed by #41. Their Git blob hashes were independently recomputed locally and all match the GitHub changed-files metadata. The local manifest records PR, path, head, and blob SHA. The ten changed workflow files were also read: their checks are Python arithmetic audits, not Lean builds. No new Lean file is among the changed files of #40–#49.

This review checked the mathematical arguments most directly relevant to a single finite solution: source partition, bounded-size rational gaps, the uniform forest tail, cyclotomic packet budgets, the exact finite-precision bridge, and the relaxed counterexamples. The Python programs support finite controls and certificates; their success does not prove the infinite-range statements by itself. No Lean acceptance or successful remote CI run is inferred from a draft or a checked numerical example.

Two targeted scripts were rerun here with exit code 0:

- PR42 erdos1052_global_budget_audit.py: exact-budget negative control and its complete primality certificate.
- PR49 erdos1052_finite_precision_bridge_audit.py: actual balance controls, integer identity, and leaf-budget checks.

## 2. Exact invariant that must not be weakened

Let a,e≥1 and P be a finite set of distinct primes other than 2 and 5. Write

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Put u_p=v_2(p+1), v_p=v_5(p+1), τ=v_5(2^a+1), and F(S)=∏_{p∈S}(p+1)/p.

The exact identity gives ordinary-prime squarefreeness, unique supply, full successor closure, and

\[
\sum_{p\in P}u_p=a,\qquad
\tau+\sum_{p\in P}v_p=e,\qquad
F(P)=\frac{2}{(1+2^{-a})(1+5^{-e})}<2.
\]

Every ordinary prime belongs to exactly one complete tree rooted in a factor of the binary source 2^a+1 or of the five source 5^e+1. Denote their forests by S_2,S_5, and their total charges by U_i,V_i. Then

\[
P=S_2\sqcup S_5,\qquad U_2+U_5=a,\qquad V_2+V_5=e-\tau.
\]

The core single-solution exchange variables are

\[
m=U_5,\qquad k=e-V_5=\tau+V_2.
\]

PR43 proves

\[
F(S_2)=\frac{5^k/2^m}{1+2^{-a}},\qquad
F(S_5)=\frac{2^{m+1}/5^k}{1+5^{-e}},\qquad
2^m<5^k<2^{m+1}. \tag{B}
\]

Thus m=⌊k log₂5⌋ and k≥1. These quantities are not freely chosen: the whole actual source closures determine them.

The unchanged H2 has e≥41, the odd-e condition e≡1 mod6, twenty explicitly listed odd-multiple exclusions for e, binary-exponent exclusions including v₂(a) filters, 8∤e, and nondivisibility of e by 11497,18013,11071. The full literal statement is in the previous package's target_H2.txt. The new proof route must preserve all quantifiers and must conclude one constant A independent of both e and P.

## 3. PR-by-PR ledger

| PR | Single-solution material actually obtained | Main limitation relevant to a uniform bound |
|---|---|---|
| #40 | For even a,e with 3 present, the exceptional prime b≡2 mod3 has a precise source/parent classification. If 4∣a under the H2 binary filters, b is a binary-source root and b>10,485,761. | This is a lower bound on a required root. It explains why a finite prime scan can miss the parent of 3. It supplies no upper bound on a. Read #41's correction alongside it. |
| #41 | For a=2^t s, t≥2, the unique exceptional b is a factor of the fixed Fermat number 2^{2^t}+1. All its roots have order 2^{t+1}. Universally τ≤2. For even e all odd five-source roots are 1 mod12, and the unique exceptional parent relation is controlled by parity of v₅(q+1). | Fixing t fixes the exceptional Fermat factor but does not bound s. Large t is still unbounded. The false inference that 5^e+1≡2 mod3 forces an odd bad root is explicitly corrected: the factor 2 accounts for that residue. |
| #42 | Exact tree telescoping F(T_g)=2^{U_g}5^{V_g}/g; H2 requires Σv₅≥42. A fully certified three-leaf forest matches both local charges for (a,e)=(6,43) while missing source factors. | Neither the two valuation budgets nor a large 5-adic budget forces the full equation. Full source exhaustion cannot be omitted. |
| #43 | Formula (B); branch lower bounds k≥7,5,6 for e odd, 2 mod4, 4 mod8. A fixed k gives an explicit e bound independent of a, e≤3(k+1)(⌊k log₂5⌋)!. | This gives a lower growth requirement on k if e grows. It gives no uniform k bound and no a bound even at fixed e,k. |
| #44 | Uniform all-vertex abundance tail Δ(X)=O((log X)²/X), independent of root count, leaf count, and 5-budget. Complete one-binary-leaf classification leaves only the two small base examples. A single infinite pure binary prime chain has irrational abundance. | The tail controls real abundance, not source-factor height. Multiple chains or infinitely many finite components are not excluded by single-chain irrationality. |
| #45 | Exact source orders; very small mass bounds for restricted pure unbranched u=1 chains, and explicit bounds in a one-large-prime-factor special case. Certified source-compatible pure trees show branching/resets defeat naïve propagation of root order to all leaves. | A reset or branching component can carry substantial mass while its source root has enormous order. Whole-source closure and both budgets are absent from the negative controls. |
| #46 | Nontrivial residual abundance forces many vertices in components marked by a sufficiently large finite leaf cutoff. Bounded residual size yields an explicit rational-gap bound. | Quantifier is ∀M∃X_M,Q_M, not ∃X∀M. Small leaves can acquire large ancestors, and bounded-size components can have escaping labels. |
| #47 | For a=2s, the two coprime Aurifeuillean factors of 2^{2s}+1 give disjoint complete source groups, separate charges, and integer budget-split constraints. For large s both groups require positive charge and, in the fixed-e analysis, unbounded complexity. | This multiplies required components but does not cap their sizes. The finite two-tail certificate and periodic-digit obstructions do not prove arbitrary multi-tail irrationality. |
| #48 | For a=2s with s odd: J(s)=E(s)+Ω(s)−ω(s)≤k+1, hence Ω(s)≤k+1, with E(s) counting divisors with even ω. General t has E(s)≤k+1. These are genuinely finite-solution theorems. | Counts prime factors with multiplicity or packets, not the values of those prime factors. a=2q with q a large prime still has a bounded packet profile. |
| #49 | For odd a, every nontrivial binary cyclotomic packet consumes positive 5-budget, so d(a)≤k+1 and Ω(a)≤k. General t≥1 gives 2^{ω(s)}≤k+2. Crucially, the exact finite-stage precision bridge is 2^T E=DG+1. | A fixed-target residual does not inherit the full 2^{-a} accuracy after a moving component is removed. The packet count bounds still leave large prime values, large t, and large k. |

The source files and proof sections corresponding to these entries are linked in §8.

## 4. Strongest reusable one-solution estimates

### 4.1 Fixed exchange budget forces a bound on e

PR43 bounds the size of S_5 by m since every ordinary vertex costs at least one unit of U_5. Once the mandatory small five-source tree is removed, a set Q with |Q|≤H has

\[
F(Q)=\frac{C}{1+5^{-e}}, \qquad 1<C<2,
\]

where C has a nontrivial 5-power denominator while F(Q) does not. The bounded-size gap is proved recursively:

\[
\eta_0=C-1,\quad M_j=\left\lceil\frac{2C}{\eta_{j-1}}\right\rceil,\quad
\eta_j=\min\left(\frac{\eta_{j-1}}2,\frac{1}{5^K M_j^j}\right).
\]

Then |F(Q)−C|≥η_H, so e is explicitly bounded by k. This is a legitimate finite-solution argument with no limit assumption. It is not a uniform k bound.

The proof has the needed cardinality split: sets of size less than j use the previous induction stage. For exactly j factors the denominator bound applies. The source notes explicitly corrected an unsafe shorthand about the numerator always being divisible by 2^j for smaller sets.

### 4.2 Every tail can have tiny abundance even with huge integer charges

For X≥3 set R=⌊log₂(X+1)⌋ and J=⌊log₅((X+1)/2)⌋. PR44 proves for every complete finite successor forest

\[
\sum_{\substack{p\in S\\p>X}}\log(1+1/p)
<
\Delta(X):=
\frac{2R(J+1)}{X}+\frac{8(J+1)}{X+1}+5^{-J}. \tag{T}
\]

The proof selects one child of each internal vertex. The retained edges partition all vertices into disjoint chains, one per original leaf. Along a chain the ancestor is at least twice the child minus one. Leaves have the form 2^u5^v−1, and summing the possible smooth pairs gives (T).

This is particularly useful for finding where a positive abundance contribution must occur. It gives **no bound on the sum of u_p or v_p in the tail**. A huge smooth leaf has tiny abundance but may carry a large charge. Converting (T) into a height bound without a separate arithmetic lemma would be invalid.

### 4.3 Cyclotomic packet charges

For a=2^t s, s odd, put N_d=Φ_{2d}(2^{2^t}), d∣s. Exact balance, rather than a universal claim about cyclotomic values, makes their ordinary factors squarefree and disjoint. Their complete forests satisfy

\[
F_d=\frac{2^{U_d}5^{K_d}}{N_d},\qquad
\sum K_d=k,\qquad \prod F_d<2.
\]

Upward normalized factors with K_d=0 use more than 3/2 of the abundance product for t≥1, so at most one such packet is possible. Prime-power Aurifeuillean subpackets add the Ω(s)−ω(s) term at t=1.

PR49 strengthens the odd-a case: squarefree d>1 forces a source root 3 mod8 with positive 5-charge; nonsquarefree d uses a normalized cyclotomic estimate and the geometric leaf bound to rule out K_d=0. For t≥1, a zero-charge packet without 3 has a required leaf 2^{2^t h+1}−1 where h=d/rad(d); distinct packets cannot reuse it.

These are useful finite resource-allocation theorems. They count packets by **one or more units**. They do not yet charge the magnitude of a large prime divisor of s. A proposed weighted version must be a genuinely new theorem, not a restatement of these cardinality inequalities.

### 4.4 The exact precision bridge must be preserved

Partition S_2=\(\mathcal P\sqcup\mathcal R\) into unions of complete source components, with \(\mathcal P\) pure binary. Let U,W be their binary charges and G,H their root products. Then

\[
U+W=a-m,\quad \tau+V(\mathcal R)=k,\quad 5^\tau GH=2^a+1.
\]

For the actual moving target

\[
\rho_*=\frac{5^\tau H}{2^{m+W}},
\qquad
\rho_*-F(\mathcal P)=\frac{1}{2^{m+W}G}. \tag{P1}
\]

If \(\mathcal R_0\subseteq\mathcal R\) is a complete local core with charge U_0, V_0 and root product G_0, put

\[
A=5^{k-V_0}G_0,\quad \mu=m+U_0,\quad
T=W-U_0,\quad D=A2^T-5^\tau H,\quad E=AG-2^{\mu+U}.
\]

Then

\[
\boxed{2^T E=DG+1.} \tag{P2}
\]

If the remainder \(\mathcal R\setminus\mathcal R_0\) is nonempty, T≥1 and D is a positive odd integer. Consequently

\[
\frac A{2^\mu}-F(\mathcal P)
=\frac{D+1/G}{2^{m+W}}>2^{-(m+W)}.
\]

Its ratio to the complete binary-source error C_2/(2^a+1) is larger than 2^U/C_2. Thus ordinary convergence of the removed component is insufficient to retain exponential accuracy at a fixed target. This is not a negligible technical issue: the exact numerator 1 is spent in the coupled equation (P2).

The rerun uses genuine small balances:
(a,e)=(6,1) gives T=D=0,E=1; and (18,4) gives
T=2,D=735,E=2389,G=13, so 4·2389=735·13+1=9556.

### 4.5 Leaf count is still only a budget lower bound

For a pure binary forest without 3, distinct leaves have distinct odd prime exponents at least 3. If L is the leaf count and r is the root count, PR49 obtains

\[
L(L+2)+r\le U\le a-m.
\]

This permits L=O(√a) and r=O(a); it does not produce an absolute upper bound. It can be useful inside a contraction argument, but no contraction is proved by this inequality itself.

## 5. The negative controls are not counterexamples to H2

PR42's fully certified forest is

\[
\mathcal F=\{3,499,Q\},\quad Q=4\cdot5^{39}-1
=7275957614183425903320312499.
\]

It is closed, collision-free, and has U=6,V=42. For (a,e)=(6,43), τ=1, so both global valuation equations U=a and τ+V=e hold, and all literal exponent filters hold. Nevertheless 13∣2^6+1 is absent and the other source is not exhausted. F(\mathcal F)≈1.336, whereas the required value is approximately 1.969. This refutes “both budgets plus local closure suffice”; it is not a balanced solution.

The previous rigidity_attack.md gives an even stronger complementary obstruction: an abundant finite forest with all included roots source-eligible for one common pair (a,e), preserving the forced core and the literal exponent filters. It still misses source factors and fails the stopping charges. The missing factor 29 explicitly collides with the five source's occurrence of 3. Therefore root eligibility of included primes is strictly weaker than full source exhaustion.

PR45 has complete **components** with huge source-compatible root order and non-negligible abundance after branching/resets. This invalidates extending pure u=1-chain bounds to all forests, not the desired theorem.

A successful proof must use the complete factors of both sources, not merely an allowed root list, a locally closed partial forest, or matching two relaxed budgets.

## 6. What construction_attack.md does and does not supply

The two-solution argument is mathematically coherent at its stated scope. If both source factors of one exact solution divide those of a later exact solution, additivity of canonical ordinary visits and multiplicity ≤1 gives a disjoint extension. Its exchange ratio satisfies

\[
\frac1{1+2^{-a}}<\frac{5^x}{2^y}<1+5^{-e},\qquad x,y>0.
\]

The sign of 5^x/2^y−1 controls which previous exponent bounds the logarithmic-form coefficients. A logarithmic-form theorem then obstructs indefinitely repeating bounded proper odd multipliers in both exponents.

This depends on **two actual exact solutions**. One must not obtain a virtual smaller solution by deleting a cyclotomic packet: after deletion the stopping budgets generally do not equal the smaller source exponents. Its forest has a nonzero defect. To reuse the idea inside one actual solution, that defect must be tracked and controlled, for example through an integer identity of the kind (P2); it cannot be silently set to zero.

Source-divisibility antichains, unbounded multipliers, and an isolated huge solution are outside this result. No version of Matveev quoted in construction_attack.md already supplies the user's desired bound.

## 7. Provenance correction: the 67 result was already present

The branch research/erdos1052-h2-odd-exponent-dyadic-20261129 currently points to

46c6cf7ea41400edd8144bb96b24854e2cad57c4.

It already contains:

- diagnostics/Erdos1052SixtySevenExclusion.lean;
- diagnostics/ERDOS1052_H2_PRIME_CHAIN_67_94.md;
- the complete Lucas/Pratt certificate for Q=(5^67+1)/6;
- pinned e67 checker and generator scripts.

The mathematical theorem is Odd e and (E) imply 67∤e. It implies the same e mod134 ≠67 exclusion. Thus this is **not a new result of the previous turn**.

The historical note has stale and partly conflicting validation appendices. It records an e67 pinned failure, a subsequent fix, and no confirmed success at that snapshot. PR18 merely says the old 14 lemmas and 67/94 exclusions have separate verification verdicts. This audit does not upgrade e67 to kernel accepted without a decisive success log. The established older mathematical obstruction and existing formal candidate suffice to settle novelty.

Immutable sources:
[earlier theorem](https://github.com/miracleyacchi-lab/open-math-agents/blob/46c6cf7ea41400edd8144bb96b24854e2cad57c4/diagnostics/Erdos1052SixtySevenExclusion.lean);
[earlier research note](https://github.com/miracleyacchi-lab/open-math-agents/blob/46c6cf7ea41400edd8144bb96b24854e2cad57c4/diagnostics/ERDOS1052_H2_PRIME_CHAIN_67_94.md).

## 8. Immutable PR source index

- [PR40 note](https://github.com/miracleyacchi-lab/open-math-agents/blob/4feaaf3eb8361c05b621bda08bc0ca6178ac7385/diagnostics/ERDOS1052_H2_EVEN_EVEN_SOURCE_DICHOTOMY_20261129.md)
- [PR41 corrected theory](https://github.com/miracleyacchi-lab/open-math-agents/blob/bfc2fd920f63853362ead196373519b4b420a758/diagnostics/ERDOS1052_H2_FERMAT_ROOT_RIGIDITY_20261129.md)
- [PR42 budget countermodel](https://github.com/miracleyacchi-lab/open-math-agents/blob/543146cf50bb2dd9428bd44827482dff558fcbf0/diagnostics/ERDOS1052_GLOBAL_BUDGET_AND_LEAN_EXCLUSIONS_20261129.md)
- [PR43 full source partition](https://github.com/miracleyacchi-lab/open-math-agents/blob/e692ccfd547d2aa1983fc01176a23499d558fd40/diagnostics/ERDOS1052_SOURCE_PARTITION_AND_EXPLICIT_GAP_20261129.md)
- [PR44 all-budget tail](https://github.com/miracleyacchi-lab/open-math-agents/blob/b50ababc5707d0394eeafda885de4be5095709c0/diagnostics/ERDOS1052_FIXED_E_LEAVES_ROOTS_AND_CHAIN_LIMIT_20261129.md)
- [PR45 orders and resets](https://github.com/miracleyacchi-lab/open-math-agents/blob/7d23ebcfe9ccfe518c889e94a22b6c76c20929fb/diagnostics/ERDOS1052_PURE_DYADIC_ROOTS_AND_CUNNINGHAM_OBSTRUCTIONS_20261129.md)
- [PR46 concentration and escape](https://github.com/miracleyacchi-lab/open-math-agents/blob/e5e2cf642c0d17f4e449f796af4bd234fd28a63c/diagnostics/ERDOS1052_COMPONENT_CONCENTRATION_AND_ESCAPE_20261129.md)
- [PR47 Aurifeuillean groups](https://github.com/miracleyacchi-lab/open-math-agents/blob/1b3a6cf9a7a3c3390dc8d2fd9f3d341dc612b1c9/diagnostics/ERDOS1052_LIMIT_COMPONENTS_AND_MULTICHAIN_OBSTRUCTIONS_20261129.md)
- [PR48 finite packet budget](https://github.com/miracleyacchi-lab/open-math-agents/blob/4b8e0e9dedb6dad4d2d727b2a277b60ce9645a8b/diagnostics/ERDOS1052_LOCAL_DICHOTOMY_AND_CYCLOTOMIC_BUDGET_20261129.md)
- [PR49 exact precision bridge](https://github.com/miracleyacchi-lab/open-math-agents/blob/f1ad4c7976baa35c648aa2d7c91de525481b559d/diagnostics/ERDOS1052_FINITE_PRECISION_AND_ODD_SOURCE_BUDGET_20261129.md)

## 9. What a genuinely new single-solution route must add

All presently established bounds are compatible with large integer height: k may grow; at fixed k the binary charge a−m may grow; even bounded Ω(s) permits arbitrarily large prime divisors of s; small real tails may carry huge charges. No audit entry closes this gap.

The most faithful starting point is the complete finite two-source forest, retaining source root products and both stopping charges. A proposed new lemma must show a coercive loss there — for example a strict contraction of a height-weighted charge, or a finite cut with controlled denominator height and an error smaller than its nonzero integer gap. It must cover large leaves, unary resets, branching, and arbitrary allocation between the two sources.

A claim that simply assumes uniformly bounded k, bounded leaves, bounded root labels, or a fixed rational residual target would assume away precisely the cases the existing PRs leave open. No such assumption is justified by #40–#49.

