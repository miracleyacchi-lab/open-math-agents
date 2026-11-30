# Binary-source completeness and the proposed forest compression

Date: 2026-11-30. This is a stress test of the proposed route, not a proof or a counterexample to the original H2.

## 1. Question and verdict

Write H₂=Σ_{p∈S₂}v₂(p+1), T₂=Σ_{p∈S₂}v₅(p+1), L₂ for the number of leaves, and

\[
W=H_2+2T_2,\qquad W_3=H_2+3T_2.
\]

W is the cost used in the main design. W₃ is an auxiliary cost only; the checker uses the explicit fields `W` and `W3`. They satisfy W≤W₃≤3W/2, so their possible compression estimates differ only by an absolute constant.

The proposed missing estimate is

\[
W\le C L_2(\log(2+a))^d \tag{FC}
\]

with absolute C,d, assuming that S₂ is the **complete** ordinary-prime successor forest of 2^a+1, all ordinary visits are unique, and H₂+2T₂≤a.

No proof of (FC), and no family disproving it, was obtained. Complete-source information is genuinely stronger than local source eligibility. But the first attempted affine-block argument still leaves an uncontrolled **external cofactor**, and individual inequalities can repeatedly spend the same cofactor. The existing descendant half-exponent bound does not resolve this overlap.

A useful positive base case is already available in PR44: under these binary-source hypotheses, L₂≤1 implies a∈{2,6}. The proof of the a classification does not require an actual five source; the later classification of e does. Thus complete-source information can force a bound in a special leaf regime. Extending this mechanism uniformly to arbitrary L₂ is the substantive new task.

## 2. Exact source-only assumptions

Assume a≥1. Factor

\[
2^a+1=5^\tau G,\qquad G=\prod_{g\in\mathcal R}g,
\]

where the ordinary roots are distinct primes other than 2 and 5. Expand every ordinary root p into the ordinary prime factors of p+1, retaining multiplicities. Assume:

1. every encountered ordinary factor is a prime other than 2 and 5;
2. no ordinary prime is encountered more than once, whether as a source factor or a descendant;
3. S₂ is the entire resulting finite closure;
4. H₂+2T₂≤a.

These are necessary for an exact solution but do not assert that a matching five source exists. All controls below are complete binary-source controls, not solutions of the full balance unless separately stated.

Ordinary unique supply gives τ≤2: if τ≥3, LTE implies a is an odd multiple of 50, and the binary source contains both 41 and 101. Their successors each supply 3, a collision inside this one binary source.

The exact telescope is

\[
F(S_2)=\prod_{p\in S_2}\frac{p+1}{p}
=\frac{2^{H_2}5^{T_2}}G.
\]

## 3. W is already comparable to a

The target (FC) is not a small perturbation of an existing upper bound. It must compress a quantity already of size a.

Since F(S₂)≥1 and τ≤2,

\[
2^a<5^\tau G
\le5^\tau2^{H_2}5^{T_2}.
\]

Because log 2 < (log 5)/2, this implies

\[
a\log2<H_2\log2+(T_2+\tau)\log5
\le\frac{\log5}{2}W+\tau\log5.
\]

Thus, with κ=2 log 2/log 5, the main cost obeys

\[
\boxed{\kappa a-4<W\le a.} \tag{1}
\]

For the auxiliary integer-weight estimate, 5^τ≤25 and 5^{T₂}≤2^{3T₂} give

\[
2^a+1\le25\cdot2^{W_3}<2^{W_3+5},
\qquad
\boxed{a-4\le W_3\le3W/2\le3a/2.} \tag{2}
\]

Consequently (FC) would already prove

\[
\kappa a-4<C L_2(\log(2+a))^d.
\]

Combined with the separate sublinear leaf-budget estimate, this would close the desired coercivity. But (2) also makes the difficulty explicit: (FC) asserts a near-linear lower bound for leaf count, up to logarithmic factors. Existing packet-count and root-order estimates do not supply this.

## 4. Exact affine block, with all sibling factors retained

Consider a path from a leaf to a source root,

\[
p_0=\ell,\ p_1,\ldots,p_r=g.
\]

For each j≥1, write

\[
p_j+1=A_j p_{j-1},\qquad
A_j=2^{h_j}5^{t_j}M_j,
\]

where M_j is the product of the other ordinary children of p_j. It is essential to retain M_j: a branch is not a unary edge.

Define K₀=1,B₀=0 and

\[
K_j=A_jK_{j-1},\qquad B_j=A_jB_{j-1}+1.
\]

Then

\[
g=K\ell-B,\qquad K=\prod_{j=1}^r A_j,\qquad 0\le B<K.
\]

For the leaf write \(\ell+1=2^{h_0}5^{t_0}\). With

\[
H=\sum_{j=0}^r h_j,\quad T=\sum_{j=0}^r t_j,\quad
S=\prod_{j=1}^r M_j,\quad D=K+B,
\]

one obtains

\[
\boxed{g=2^H5^T S-D,\qquad K\le D<2K.} \tag{3}
\]

D is odd: for a nontrivial path K is even and B is odd, and for the zero-edge path D=1.

## 5. Full source divisibility does not remove the external cofactor

Let

\[
R=\prod_{\substack{g'\in\mathcal R\\g'\ne g}}g',
\qquad
C=5^\tau R.
\]

Full source completeness says

\[
Cg=2^a+1.
\]

Substituting (3) gives the exact relation

\[
\boxed{
2^H\bigl(5^{\tau+T}RS\bigr)-2^a=5^\tau RD+1.
} \tag{4}
\]

Since H≤H₂≤a, the right side is divisible by 2^H, so

\[
\boxed{
5^{\tau+T}RS-2^{a-H}
=J,\qquad
J=\frac{5^\tau RD+1}{2^H}\in\mathbb Z_{>0}.
} \tag{5}
\]

The residual numerator is **5^τ R D+1**, not 1. R is the product of all other binary-source roots. It can have large logarithmic height; source completeness does not say it is polynomial in a. S contains sibling root factors and D contains all internal edge multipliers. Neither is a bounded coefficient.

Equation (5) therefore is not a two-base small linear form with uniformly small coefficients. Treating RS, D, or J as fixed or bounded would add the missing height assumption. The exact numerator 1 of the whole source has been combined with the moving product RD.

For the original form g=Kℓ−B, equation Cg=2^a+1 likewise gives

\[
CK\ell-2^a=CB+1.
\]

A relative error derived from this equation is typically of order 1/ℓ, not 2^{-a}. The coefficient C also moves with a.

## 6. A true local payment lemma, and why summing it is not valid

For any descendant p, not necessarily a leaf, the standard path identity gives positive A,D with

\[
g+D=A(p+1),\qquad A\le D<2A.
\]

If 2^h∣p+1 and h≤a, multiplying by C gives

\[
2^a+CD+1=CA(p+1),
\]

so

\[
2^h\mid CD+1,\qquad
2^h\le CD+1\le2CA.
\]

Thus

\[
\boxed{CA\ge2^{h-1}.} \tag{6}
\]

This is a genuine consequence of source divisibility. A large binary valuation at p forces a large cofactor-times-ancestor-multiplier product.

However:

- C is the same for every descendant in one source component.
- A contains ancestor charges and sibling root factors already present elsewhere in the same forest.
- Different paths through one component reuse portions of A.
- For different source roots, each C contains the other source roots, giving circular payments.

Hence summing (6) over heavy vertices or leaves counts the same resource repeatedly. No bounded-overlap allocation follows from ordinary-prime unique supply: unique supply concerns prime occurrences in successor factors, whereas a cofactor R is being used as a whole integer in many different divisibility equations.

The already proved bound \(2h\le a\) for a≥4 is consistent with (6) and is useful per vertex. It does not yield a bound for Σh or a polylogarithmic cost per leaf.

## 7. Explicit complete binary-source controls

A finite scan with exact factorizations and recursively checked Lucas certificates found the following collision-free complete binary closures for 1≤a≤120:

| a | τ | H₂ | T₂ | W=H₂+2T₂ | W₃=H₂+3T₂ | L₂ | Ordinary source roots | W≤a |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| 1 | 0 | 2 | 0 | 2 | 2 | 1 | 3 | No |
| 2 | 1 | 0 | 0 | 0 | 0 | 0 | none | Yes |
| 6 | 1 | 4 | 0 | 4 | 4 | 1 | 13 | Yes |
| 10 | 2 | 6 | 0 | 6 | 6 | 2 | 41 | Yes |
| 18 | 1 | 12 | 2 | 16 | 18 | 3 | 13,37,109 | Yes |
| 22 | 1 | 13 | 3 | 19 | 22 | 3 | 397,2113 | Yes |

The scan is a finite control, not a complete classification for all a. It does not disprove (FC), nor prove it. Its useful role is to test exact identities on forests that satisfy the **whole binary source**, rather than on isolated source-eligible components.

### The a=22 control

The entire binary source is

\[
2^{22}+1=5\cdot397\cdot2113.
\]

Its complete closure is

\[
S_2=\{397,199,2113,151,19,7\}.
\]

All ordinary occurrences are unique:

| p | Exact p+1 | (h_p,t_p) |
|---:|---|---|
| 397 | 2·199 | (1,0) |
| 199 | 2³·5² | (3,2) |
| 2113 | 2·7·151 | (1,0) |
| 151 | 2³·19 | (3,0) |
| 19 | 2²·5 | (2,1) |
| 7 | 2³ | (3,0) |

The total cost is H₂=13,T₂=3, so W=19≤22 and W₃=22. A positive h=3 reset occurs at the unary vertex 151; it does not itself create a new leaf.

The three leaf-to-source paths give:

| Path | H | T | S | D | R | J=(5^τRD+1)/2^H |
|---|---:|---:|---:|---:|---:|---:|
| 199→397 | 4 | 2 | 1 | 3 | 2113 | 1981 |
| 19→151→2113 | 6 | 1 | 7 | 127 | 397 | 3939 |
| 7→2113 | 4 | 0 | 151 | 303 | 397 | 37591 |

The last two paths have the **same external cofactor R=397**. They also reuse parts of the same branching component. Source completeness holds exactly, but the supposed residual numerator is neither 1 nor uniformly small.

This does not contradict a sufficiently weak constant in (FC). It directly identifies the first flaw in a proof that assigns each path an independent supply of external height without establishing disjointness or bounded multiplicity.

### The a=18 control

Here

\[
2^{18}+1=5\cdot13\cdot37\cdot109,
\]

and the components are 13→7, 37→19, and 109→11→3. All are complete and disjoint. The binary forest has W=16 and W₃=18=a. The root cofactor for 13 is 37·109, for 37 it is 13·109, and for 109 it is 13·37. Charging each component against its external cofactor is circular, even without any branching in the binary forest.

This binary forest occurs inside the known genuine full balance with (a,e)=(18,4). That example is outside the H2 e≥41 range and is used only as a positive control.

## 8. Positive base theorem: at most one leaf

The binary-source part of PR44's argument proves the following independently of e.

**Proposition.** Under the source-only assumptions in §2, if L₂≤1 then a=2 or a=6.

**Proof.** There is at most one source root and no branching.

- If a is odd, τ=0 and 3 divides the source. Unique supply and at most one root force 2^a+1=3, hence a=1. But H₂≥v₂(3+1)=2 violates H₂≤a.
- If 4∣a, τ=0, so q=2^a+1 itself is prime. Its successor q+1 has v₂=1,v₅=0 and is divisible by 3. No branching and ordinary squarefreeness force q+1=2·3, incompatible with a≥4.
- Otherwise a=2s with s odd. The coprime Aurifeuillean factors are
  \[
  2^{2s}+1=(2^s+1-2^{(s+1)/2})(2^s+1+2^{(s+1)/2}).
  \]
  For s≥7 both factors exceed 25. Since τ≤2, neither factor can consist only of powers of 5, so both have ordinary roots, contradicting L₂≤1. Thus s=1,3,5. The s=5 source is 25·41, and 41 has two leaves 3,7, so it is excluded. The other cases give a=2 with an empty forest and a=6 with 13→7. □

This mechanism uses the **entire source factorization** to force additional components. It is a valid starting point. Its present proof only gives two roots when s grows; it does not make the root or leaf count grow nearly linearly with s. For s a large prime, the cyclotomic packet count remains bounded, which is exactly the remaining difficulty.

## 9. What further theorem is actually needed

A new charging proof must provide an allocation rule for the height in (4)–(6) such that:

1. each large h or t is charged to a specific arithmetic obstruction or to an independently bounded part of the forest;
2. source cofactors R and sibling products S cannot be spent an unbounded number of times;
3. unary paths with large reset exponents are covered;
4. the charged quantity is at most O(L₂ polylog a), not O(a) or O(L₂ a);
5. no deleted component is silently treated as a new exact solution.

The present audit yields no such allocation. Full source completeness is the right hypothesis to exploit, and the one-leaf theorem shows it can be powerful. But an asserted polylogarithmic unary-block bound, a small height for R, or a bounded multiplicity of cofactor payments would currently be an additional unproved lemma.

A formal proof route may name this precise lemma as its research target. It must not present it as already established by source divisibility, by the descendant half-exponent theorem, or by the finite tests above.

## 10. A global frontier defect that retains every branch

The local path analysis above should not be used to spend each cofactor R independently. A more faithful finite-state description keeps the **whole current frontier**.

Let Q be the set of unexpanded ordinary primes on the current frontier. Let x be the 5-exponent already stopped, including the source valuation τ, and H the binary charge already spent. Keep the invariant

\[
\boxed{5^x\prod_{q\in Q}q=2^{a-H}+D,\qquad D\in\mathbb Z_{>0}.} \tag{7}
\]

Initially

\[
Q=\mathcal R,\quad x=\tau,\quad H=0,\quad D=1,
\]

so (7) is exactly the entire binary source.

### Exact transition

Choose any p∈Q, for example the largest frontier prime, and write

\[
p+1=2^h5^t\prod_{q\in\operatorname{child}(p)}q.
\]

Define

\[
R=5^x\prod_{q\in Q\setminus\{p\}}q,
\]

and update

\[
Q'=(Q\setminus\{p\})\cup\operatorname{child}(p),\quad
x'=x+t,\quad H'=H+h,\quad
\boxed{D'=\frac{D+R}{2^h}.} \tag{8}
\]

Ordinary unique supply guarantees the disjoint union in Q'. Since the remaining unspent binary charge includes h and the total H₂≤a, one has h≤a−H. From (7),

\[
\begin{aligned}
5^{x'}\prod Q'
&=\frac{5^x\prod Q+R}{2^h}\\
&=2^{a-H-h}+\frac{D+R}{2^h}.
\end{aligned}
\]

The left side and the power of 2 are integers, so D' is a positive integer, and (7) is preserved. This works for any valid frontier expansion order. No source factor or sibling subtree is removed from the invariant.

At the end Q=∅, x=τ+T₂ and H=H₂. Thus

\[
\boxed{D_{\rm end}=5^{\tau+T_2}-2^{a-H_2}.} \tag{9}
\]

For an actual full solution, τ+T₂=k and a−H₂=m, so the terminal defect is 5^k−2^m. The upper inequality 5^k<2^{m+1} comes from the full two-source balance; it is not silently assumed for an arbitrary binary-only forest.

### Frontier width

At every stage, Q consists of the roots of disjoint unprocessed descendant subtrees. Each such subtree contains at least one original leaf. Assigning one leaf to each gives

\[
\boxed{|Q|\le L_2.} \tag{10}
\]

This is a width bound, not a bound on the heights of the frontier primes, x, or D.

### Complete a=22 trace, largest prime first

For the exact source 2^22+1=5·397·2113, the deterministic expansion order is
2113,397,199,151,19,7.

| Processed p | Remaining Q | H | x | D | R used in this transition |
|---:|---|---:|---:|---:|---:|
| initial | 397,2113 | 0 | 1 | 1 | — |
| 2113 | 7,151,397 | 1 | 1 | 993 | 1985 |
| 397 | 7,151,199 | 2 | 1 | 3139 | 5285 |
| 199 | 7,151 | 5 | 3 | 1053 | 5285 |
| 151 | 7,19 | 8 | 3 | 241 | 875 |
| 19 | 7 | 10 | 4 | 279 | 875 |
| 7 | empty | 13 | 4 | 113 | 625 |

Every row satisfies (7), every transition satisfies (8), and the frontier width never exceeds L₂=3. The terminal identity is

\[
625=512+113.
\]

The sequence D is not monotone. In particular, the transition at p=19 increases D from 241 to 279. Thus D by itself is not a decreasing rank function. Nevertheless, (7)–(10) give an exact implementation model for a future potential function and avoid the invalid independent-cofactor bookkeeping identified earlier.

The checker now records this global trace for every budget-passing complete binary source in the finite scan. This recurrence is an elementary reformulation of source expansion, not a novelty claim or a proof of compression. The missing theorem remains a coercive bound for the total transition cost W=Σ(h+2t) in terms of width L₂ and polylogarithmic source height.

## 11. Two-source deficit: an exact descending integer

For a genuine full balance E(a,e,P), let c=τ=v₅(2^a+1), and start the frontier Q with **all** ordinary roots from both sources. The two root sets are disjoint. Put

\[
A=a,\quad E=e-c,\quad
\boxed{\Delta=2^A5^E-\prod_{q\in Q}q.} \tag{11}
\]

Here E in the state means the remaining five-adic exponent, not the name of the balance predicate.

The exact complete-forest telescope identifies

\[
\frac{2^A5^E}{\prod Q}=F(\text{all unprocessed ordinary vertices}).
\]

Thus Δ is a positive integer whenever Q is nonempty. It is zero at the terminal empty frontier, where A=E=0.

### Transition, with no branch discarded

For p∈Q write

\[
p+1=M\prod\operatorname{child}(p),\qquad
M=2^h5^t,\quad R=\prod_{q\in Q\setminus\{p\}}q.
\]

Update Q by replacing p by all its ordinary children, and set A'=A−h, E'=E−t. Exact remaining budgets give A',E'≥0. The successor factorization gives

\[
\prod Q+R=M\prod Q'.
\]

Combining this with (11) yields

\[
\boxed{\Delta=M\Delta'+R,\qquad
\Delta'=\frac{\Delta-R}{2^h5^t}.} \tag{12}
\]

Every nonterminal Δ' is positive, and the final Δ' is zero. Thus the two-source deficit is strictly decreasing. This differs from the nonmonotone binary-source defect D; the notation distinguishes them.

Ordinary unique supply ensures each frontier is an antichain of disjoint unprocessed subtrees. Its size is at most the total number of original leaves. Formula (12) retains every source and every child, so it does not spend a local cofactor as if it were an independent budget.

### Exact controls

The checker verifies the full original balance, unique ordinary supply, both stopping budgets, every frontier identity, and the terminal A=E=Δ=0 for:

| (a,e) | P | Initial Δ |
|---|---|---:|
| (2,1) | {3} | 1 |
| (6,1) | {3,7,13} | 25 |
| (18,4) | {3,7,11,13,19,37,79,109,157,313} | 16,357,723 |

These are fixed known examples. None has e≥41, and none is a new H2 solution.

For (a,e)=(18,4), c=1 and the initial roots are {13,37,109,313}. Largest-first expansion gives:

| Processed p | A | E | Δ after processing | M | R |
|---:|---:|---:|---:|---:|---:|
| initial | 18 | 3 | 16,357,723 | — | — |
| 313 | 17 | 3 | 8,152,647 | 2 | 52,429 |
| 157 | 16 | 3 | 4,050,109 | 2 | 52,429 |
| 109 | 15 | 2 | 401,211 | 10 | 37,999 |
| 79 | 11 | 1 | 4,949 | 80 | 5,291 |
| 37 | 10 | 1 | 2,403 | 2 | 143 |
| 19 | 8 | 0 | 113 | 20 | 143 |
| 13 | 7 | 0 | 51 | 2 | 11 |
| 11 | 5 | 0 | 11 | 4 | 7 |
| 7 | 2 | 0 | 1 | 8 | 3 |
| 3 | 0 | 0 | 0 | 4 | 1 |

For example, 401211=80·4949+5291 and 113=2·51+11. Every displayed equality is checked as an integer identity.

### The final leaf and the remaining compression problem

The decrease of Δ is useful, but does not alone produce the needed height bound. At a last singleton leaf p, exact remaining budgets give 2^A5^E=p+1, so Δ=1 **regardless of the size of its final charges**. The final cost is invisible to log Δ. If the prescribed largest-first order ends at a forced prime 3, this last cost is h+2t=2.

For preceding transitions with Δ'>0,

\[
\Delta>2^{h+2t}\Delta',
\]

because M=2^h5^t≥2^{h+2t}. Summing yields a logarithmic potential bound by log₂Δ_initial, plus the final leaf cost. But log₂Δ_initial is of order a+e. This is not yet an O(L₂ polylog a) estimate.

Thus the global deficit is an exact implementation framework for the intended single-solution argument. A successful proof still needs an additional arithmetic estimate that turns its finite frontier width and the complete source initialization into a coercive bound on transition cost.

The full traces are saved in two_source_deficit_checks.json as well as in the main probe output.

## 12. Reproduction and sources

The companion source_completeness_probe.py performs the finite scan, uses SymPy to obtain candidate factorizations, and independently verifies factor products and primality by recursive complete n−1 Lucas certificates (trial division for primes at most 10000). Thus no probable-prime assertion is used as a proof of the displayed controls. It also checks each path identity, every quotient J, and the integer bounds a−4≤W₃≤3W/2≤3a/2 on the budget-passing rows. The main field W always means H₂+2T₂; W3 explicitly denotes the auxiliary H₂+3T₂.

The output is source_completeness_probe_results.json. This is exact arithmetic validation, not a Lean proof.

Relevant earlier sources:

- PR43, source partition: https://github.com/miracleyacchi-lab/open-math-agents/blob/e692ccfd547d2aa1983fc01176a23499d558fd40/diagnostics/ERDOS1052_SOURCE_PARTITION_AND_EXPLICIT_GAP_20261129.md
- PR44 §9.2, complete one-leaf classification: https://github.com/miracleyacchi-lab/open-math-agents/blob/b50ababc5707d0394eeafda885de4be5095709c0/diagnostics/ERDOS1052_FIXED_E_LEAVES_ROOTS_AND_CHAIN_LIMIT_20261129.md
- PR46, affine attachment identity: https://github.com/miracleyacchi-lab/open-math-agents/blob/e5e2cf642c0d17f4e449f796af4bd234fd28a63c/diagnostics/ERDOS1052_COMPONENT_CONCENTRATION_AND_ESCAPE_20261129.md
- PR49, finite precision loss: https://github.com/miracleyacchi-lab/open-math-agents/blob/f1ad4c7976baa35c648aa2d7c91de525481b559d/diagnostics/ERDOS1052_FINITE_PRECISION_AND_ODD_SOURCE_BUDGET_20261129.md
- Earlier local descendant proof and its scope: research_previous/descendant_budget.md.

