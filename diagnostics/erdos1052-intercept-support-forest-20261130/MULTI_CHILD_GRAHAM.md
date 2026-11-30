# Multi-child Graham charges and the remaining size obstruction

2026-11-30. New work is confined to research_phase6.

**Result.** An internal vertex can charge every child except one, with a
strictly positive residual penalty at every branch. Across the complete
forest these charges, together with the roots, form exactly L distinct
vertices. A second charge set has exactly as many vertices as there are
leaves, branches, and exceptional unary vertices together. Both give
rigorous weighted complexity budgets for one actual solution.

Neither budget bounds the number of charges without information about
their sizes. No unbounded family of ExactBalance solutions is constructed,
and no absolute H2 bound is claimed here.

## 1. Definitions and provenance

The exact input is a finite set P of distinct primes other than 2 and 5,
integers a>0 and e>=1, and

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
  =2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

These are precisely ExactData and ExactBalance in research_phase3/BalanceCore.lean.
The full forest is P=D2 disjoint-union D5. The children of p are all the
ordinary prime factors of p+1. Exact balance implies squarefreeness of
ordinary supply and uniqueness of the parent; no child may be used twice.
Write

\[
p+1=M_pQ_p,\quad
M_p=2^{h_p}5^{t_p},\quad h_p\ge1,\ t_p\ge0,\quad
Q_p=\prod_{q\in\operatorname{Ch}(p)}q.
\]

The root set is G, the leaf set is \(\mathcal L\), and their cardinalities
are r and L. An internal vertex has d_p>=1 children. A branch has d_p>=2;
write b for the number of branches. Write K for the number of internal
vertices with M_p!=2, and K_u for the number of those vertices that are
unary. Branches with M_p!=2 belong to K but are not counted again in K_u.

We use

\[
F(P)=\prod_{p\in P}\frac{p+1}{p},\qquad
\kappa(\ell)=\frac{\ell+1}{\ell-1},\qquad
\rho_p=\frac{M_p\prod_{q\in\operatorname{Ch}(p)}(q-1)}{M_pQ_p-2}.
\]

The full-forest identity, already established in PR44 and reproduced in
research_phase3/global_graham.md, is

\[
F(P)=\prod_{\ell\in\mathcal L}\kappa(\ell)
     \prod_{g\in G}(1-1/g)\prod_{p\text{ internal}}\rho_p. \tag{1}
\]

The terminal-chain approach originates in S. W. Graham, *Unitary Perfect
Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989),
317--322, https://www.fq.math.ca/Scanned/27-5/graham.pdf.
The present refinement starts from the already verified phase4 identity
and local penalties; it is not a new claim about the historical source.

## 2. The exact multi-child split

Fix an internal vertex, choose one child s, and set

\[
C=\prod_{q\ne s}q,\quad T=\prod_{q\ne s}(q-1),\quad A=MC.
\]

Then, without any approximation,

\[
\boxed{\quad
\rho=\frac TC\,\theta,\qquad
\theta=\frac{A(s-1)}{As-2},\qquad
1-\theta=\frac{A-2}{p-1}.
\quad} \tag{2}
\]

Thus the factor T/C contains the contribution of every child except s.
Since A>=2 and s>1, theta<=1. Equality holds for a unary vertex with
M=2. At a branch C>=3, so A>=6 and theta<1.

Consequently

\[
\rho<\prod_{q\ne s}(1-1/q)\qquad(d\ge2). \tag{3}
\]

Choosing s=max Ch(p) gives the smallest upper bound among all such
choices: the removed factor (1-1/s) is the largest. In particular,

\[
\boxed{\rho<1-\frac1{q_{\min}},\qquad
       1-\rho>\frac1{q_{\min}}.} \tag{4}
\]

This proves the requested strict claim, with no subtraction of
2/(p-1). The weaker expression involving that subtraction is unnecessary.
The q_min-only bound is sharp as an algebraic supremum: keep the minimum
child fixed and let the other child sizes tend to infinity in (2).
This sharpness statement does not assert that every resulting parent is
prime.

For a fixed complete child set, there is a sharper algebraic bound. Put
Q=product q and T_full=product(q-1). Monotonicity in M>=2 gives

\[
\rho\le\frac{T_{\rm full}}{Q-1},\qquad
1-\rho\ge1-\frac{T_{\rm full}}{Q-1}. \tag{5}
\]

Equality in (5) occurs at M=2. Given only the child set and M>=2, this
cannot be improved algebraically. Primality or congruence restrictions
on the parent can give additional information for specific child sets.

### The residual factor is useful

At a branch A>=6, monotonicity of (A-2)/(As-2) in A gives

\[
1-\theta\ge\frac{2}{3s-1}>\frac{2}{3s}. \tag{6}
\]

Thus charging all but one child does not discard the selected child
entirely. The remaining factor still pays a penalty depending on it.
If the other children or M are known, using the exact A in (2) is stronger.

The local identities, the M=2 envelope, the strict/weak unselected-child
bounds, (6), and a direct finite-product version of (2) are proved in
MultiChildGraham.lean. The proof does not assume d=2.

## 3. Logarithmic loss, not a sum of linear defects

Let H(q)=log(q/(q-1)). Taking logarithms in (2),

\[
-\log\rho
=\sum_{q\ne s}H(q)-\log\theta
\ge\sum_{q\ne s}\frac1q+\frac{A-2}{p-1}. \tag{7}
\]

For a branch, (6) strengthens this to

\[
-\log\rho>
\sum_{q\ne s}\frac1q+\frac{2}{3s}. \tag{8}
\]

One must not replace -log rho by the linear defect delta=1-rho in these
additive bounds. A complete prime forest already shows the error:

\[
1301+1=2\cdot3\cdot7\cdot31,\qquad
3+1=4,\quad7+1=8,\quad31+1=32.
\]

Its root has

\[
\rho=\frac{36}{65},\qquad
\delta=\frac{29}{65}
   <\frac13+\frac17=\frac{10}{21}. \tag{9}
\]

This is the same valid local prime tree used in the phase5 branching
S-unit audit, reused here for a different logical check. It is not an
ExactBalance solution. The rational comparison and all four primalities
are independently checked in multi_child_check.py.

A valid nonlinear lower bound for delta is available. For
\(S=\sum_{q\ne s}1/q\), (3) and
\(\prod(1-x)^{-1}\ge1+\sum x\) give

\[
\delta>1-\prod_{q\ne s}(1-1/q)\ge\frac{S}{1+S}. \tag{10}
\]

For increasing children q_1<...<q_d and s=q_d this yields

\[
\delta>\frac{d-1}{q_{d-1}+d-1}.
\]

The distinction matters for high degree: delta is always less than one,
whereas the logarithmic loss can accumulate the charges of many children.

## 4. Exactly one distinct charge per leaf

Choose s(p)=max Ch(p) for every internal vertex. Define

\[
\mathscr E=\bigcup_{p\text{ internal}}
       (\operatorname{Ch}(p)\setminus\{s(p)\}),\qquad
\mathscr C=G\cup\mathscr E.
\]

The child sets of different parents are disjoint by unique supply.
Roots occur in none of those child sets. Hence these unions do not
double-count any ordinary prime.
The charge sets need not be antichains in the original forest: a charged
vertex can be an ancestor of another charged vertex. No antichain property
is used in the count or the product identity.

Counting edges gives

\[
\sum_{p\text{ internal}}d_p=|P|-r,\qquad
|\{p\text{ internal}\}|=|P|-L.
\]

Subtracting,

\[
\boxed{\sum_{p\text{ internal}}(d_p-1)=L-r,\qquad
       |\mathscr E|=L-r,\qquad|\mathscr C|=L.} \tag{11}
\]

ForestCharges.lean proves these statements for an arbitrary finite
decreasing forest and arbitrary valid selected-child function. The
choice of the maximum is needed only to optimize the numerical envelope.

Combining (1) and (2) now yields the stronger exact global identity

\[
\boxed{
F(P)=\prod_{\ell\in\mathcal L}\kappa(\ell)
      \prod_{c\in\mathscr C}(1-1/c)
      \prod_{p\text{ internal}}\theta_p.
} \tag{12}
\]

This is a statement about the internal accounts of one solution. A
branch with many children contributes many distinct charges.

### Branch count is not branch excess

The exact equality in (11) implies

\[
b\le L-r.
\]

Its direction cannot be reversed. A star with L leaves has b=1 and
L-r=L-1. The prime star in (9) already has b=1 and L-r=2.
If an independent bound d_p<=D is known, then and only then one may infer

\[
b\ge\left\lceil\frac{L-r}{D-1}\right\rceil.
\]

No uniform degree bound is assumed in this note.

## 5. A one-solution budget and exact thresholds

Reuse the full smooth-terminal product cap from PR44 and phase4:

\[
\prod_{\ell\in\mathcal L}\kappa(\ell)
\le U_\kappa=\frac{1677721600}{493936569}. \tag{13}
\]

This cap separates the possible leaf 3, whose factor is kappa(3)=2,
the admissible pure-power-of-two terminal exponents, and the whole
infinite mixed smooth tail. Every other smooth prime leaf is 1 mod3,
so its parameter parity is h+t odd; a separate unique exceptional-beta
assumption is not used in this cap. It is the previously established
bound, not an estimate obtained by truncating the leaf list here.

In the remaining H2 range, phase4 proves a>=14, and e>=41 is an input.
Consequently

\[
F(P)=R(a,e)\ge R_0
 =\frac{2^{15}}{2^{14}+1}\frac{5^{41}}{5^{41}+1}.
\]

From (12),

\[
\begin{aligned}
\mathcal D
&=\sum_{c\in\mathscr C}H(c)+
  \sum_{p\text{ internal}}-\log\theta_p\\
&=\log\prod_{\ell\in\mathcal L}\kappa(\ell)-\log F(P)
\le\log(U_\kappa/R_0)<\frac{53}{100}. \tag{14}
\end{aligned}
\]

The final strict comparison is certified using the positive Taylor
polynomial of exp(53/100) through degree nine, with exact rational
arithmetic. In particular,

\[
\boxed{
\sum_{c\in\mathscr C}\frac1c+
\sum_{p\text{ internal}}\frac{A_p-2}{p-1}<0.53.
} \tag{15}
\]

Unlike counting just one small child per branch, this bound keeps every
extra child and the residual selected-child penalty.

### The requested sum of linear defects

There is also a valid, weaker global statement directly about delta.
If there is at least one branch, (4) gives

\[
\sum_{p\text{ branch}}(1-\rho_p)>
\sum_{p\text{ branch}}\frac1{q_{\min}(p)}. \tag{15a}
\]

The minima in this sum are distinct, because two parents cannot own
the same child. Let b_min(B) count branches whose minimum child is at
most B. When b_min(B)>0,

\[
\sum_{p\text{ branch}}(1-\rho_p)>
\frac{b_{\min}(B)}B. \tag{15b}
\]

If no branch exists, both sums in (15a) are zero; only the non-strict
version applies. Likewise a zero cutoff count should not be used to
claim a strict positive lower bound.

Under the additional hypotheses d_p<=D with D>=2, L>r, and every
branch minimum at most B, the corrected degree count yields

\[
\sum_{p\text{ branch}}(1-\rho_p)>
\frac bB\ge\frac{L-r}{(D-1)B}. \tag{15c}
\]

Since the left side is at most the total logarithmic loss, (14) then
requires \((L-r)/((D-1)B)<0.53\). This would give a contradiction if
its displayed lower bound reached 0.53. No such uniform D or B has
been proved from H2 here; (15c) is explicitly conditional.

### Weighted cutoff counts

For B>=3 put N_B=|\(\mathscr C\cap[1,B]\)|. If k_p(B) is the number of
children of p at most B, then exactly

\[
N_B=r_B+\sum_{p\text{ internal}}
  \left(k_p(B)-{\bf1}_{s(p)\le B}\right). \tag{16}
\]

For a branch with at least one child at most B, its contribution in (16)
is at least one; multiple small children can contribute more. Therefore
N_B is at least the old root-plus-branch-vertex count.

Let b_B^all count branches all of whose children are at most B; let u_B
count unary vertices with t=0,h>=2 and child at most B; let f_B count
unary vertices with t>=1 and child at most B. Then

\[
\boxed{
R_0\le U_\kappa
\left(\frac{B-1}{B}\right)^{N_B}
\left(\frac{3B-3}{3B-1}\right)^{b_B^{\rm all}}
\left(\frac{2B-2}{2B-1}\right)^{u_B}
\left(\frac{5B-5}{5B-1}\right)^{f_B}.
} \tag{17}
\]

The three residual classes are disjoint. The first factor is a separate
factor in the exact split, so a branch can contribute both extra-child
charges and its residual theta factor without double-counting.

All comparisons in (17) are rational. Setting the other counts to zero
gives the following individual ceilings:

| B | N_B | b_B^all | u_B | f_B |
|---:|---:|---:|---:|---:|
| 7 | 3 | 5 | 6 | 4 |
| 10 | 5 | 7 | 9 | 6 |
| 30 | 15 | 23 | 30 | 19 |
| 100 | 52 | 78 | 105 | 65 |
| 1000 | 529 | 794 | 1058 | 661 |

Some standalone ceilings are weaker than elementary prime counts.
The mixed product (17), and exact prime labels, retain more information.
Because the charges are distinct primes, among k unknown charges at
most B their product is maximized by choosing the k largest ordinary
primes at most B. Applying that exact envelope gives:

| B | Ordinary primes <=B | Upper bound on N_B | Additional charges <=B if 3 is charged |
|---:|---:|---:|---:|
| 7 | 2 | 1 | 0 |
| 10 | 2 | 1 | 0 |
| 30 | 8 | 7 | 2 |
| 100 | 23 | 19 | 9 |
| 1000 | 166 | 152 | 83 |

The last column excludes the known charge 3. It requires 3 in
\(\mathscr C\), not merely 3 in P.

For example, each of the following charged subsets makes
\(U_\kappa\prod_{c\in S}(1-1/c)<R_0\), and is therefore impossible:

\[
\{3,7\},\quad\{3,13,19\},\quad
\{3,13,31,61\},\quad\{3,13,31,79\}. \tag{18}
\]

These are constraints on the charge set. They do not exclude the same
sets from P: a vertex on an uncharged pure chain can belong to P without
being charged. The first case reproduces the prior root-3/branch-7
penalty mechanism in the new notation. The checker also records a set
\(\{3,19,31,61,79\}\) whose envelope exceeds R_0; passing this bound
does not imply any actual solution exists.

## 6. A charge set for all structural complexity

The selected-child refinement also controls exceptions, not just L.
For a branch, (8) implies

\[
-\log\rho_p>
\frac23\sum_{q\in\operatorname{Ch}(p)}\frac1q. \tag{19}
\]

Indeed every unselected child has coefficient one, and the selected
child has coefficient strictly greater than 2/3. For an exceptional
unary vertex, M!=2 implies M>=4, hence

\[
-\log\rho_p\ge1-\rho_p
\ge\frac1{2q-1}>\frac1{2q}. \tag{20}
\]

Let J consist of all branches and exceptional unary vertices, and let

\[
\mathscr R=G\ \cup\!
\bigcup_{p\in J}\operatorname{Ch}(p).
\]

All these child sets and roots are disjoint. Every unmarked internal
vertex is unary. Therefore

\[
\boxed{
|\mathscr R|=L+|J|=L+b+K_u.
} \tag{21}
\]

The right side is exactly the number of vertices that are a leaf, a
branch, or an internal vertex with M!=2. In particular it is at most
2L-r+K_u, and hence at most 2L+K.
If K_b counts exceptional branches, then K=K_b+K_u and K_b<=b.
Consequently

\[
L+K\le|\mathscr R|=L+K+(b-K_b)\le2L+K.
\]

ForestCharges.cutVertices_card formally proves the general marked-set
identity behind (21).

From the original root/internal log loss, rather than charging a factor
twice, (19)--(20) give

\[
\sum_{g\in G}\frac1g+
\frac23\sum_{\substack{p\text{ branch}\\q\in\operatorname{Ch}(p)}}\frac1q+
\frac12\sum_{\substack{p\text{ exceptional unary}\\q\in\operatorname{Ch}(p)}}\frac1q
<0.53. \tag{22}
\]

Thus

\[
\boxed{\sum_{q\in\mathscr R}\frac1q<\frac{53}{50}.} \tag{23}
\]

This gives a weighted structural-complexity budget for both forests
together. If every vertex of \(\mathscr R\) were at most B, it would give
L+b+K_u<53B/50, and hence L+K<53B/50.
Without that size hypothesis it gives no count bound.

## 7. What is and is not ruled out by L tending to infinity

Distinctness of the charged primes is insufficient to make their
reciprocal sum diverge. One can choose distinct primes q_i>2^(m+i);
their reciprocal sum converges. Isolated prime vertices give a forest
with arbitrarily many leaves and bounded root log loss. This last
example need not have smooth successors, so it is only a countermodel
to an argument using distinctness and forest counts alone.

A stronger, explicit integer-label relaxation retains all local
multiplicative identities and smooth terminal labels. Choose m>=5 with
m=1 mod4, define

\[
m_1=m,\qquad m_{i+1}=1+4\prod_{j\le i}m_j,\qquad
\ell_i=2^{m_i}-1.
\]

The exponents are pairwise coprime, all 1 mod4, and
m_i>=m+i-1. Therefore the odd labels \(\ell_i\) are pairwise coprime,
none is divisible by 5, and \(\ell_i+1\) is a power of two.
For each n use one root

\[
p_n=2\prod_{i=1}^{n}\ell_i-1
\]

with these n children. For n>=2 this is a complete integer-labelled star
with L=n, r=1, b=1, M_root=2, and no exceptional internal multipliers.
Here the children are factor blocks, not ordinary-prime factors; that
distinction is exactly the primality assumption relaxed in this model.
The exact total root/internal correction is

\[
\left(1-\frac1{p_n}\right)\rho_{p_n}
=\frac{\prod_{i=1}^{n}(1-1/\ell_i)}
       {1-1/(2\prod_{i=1}^{n}\ell_i)}.
\]

Its logarithmic loss is strictly below

\[
\sum_{i=1}^{n}H(\ell_i)
\le\sum_{i=1}^{n}\frac1{\ell_i-1}
\le\sum_{i\ge1}2^{1-m_i}\le2^{2-m}. \tag{24}
\]

Thus the local algebra and high-degree counts alone allow L to grow
without growing loss, even with all smooth-successor identities retained.
**This is not a prime forest or an ExactBalance counterexample.** At
m=5 the second leaf is explicitly
\(2^{21}-1=7^2\cdot127\cdot337\). The checker labels this failure and
records only three finite controls of the general paper construction.

There are also genuine finite prime forests with very small branch
loss. For example

\[
2147205121+1=2\cdot8191\cdot131071
\]

has prime root and two prime smooth leaves, with linear branch loss
about 0.000129713. Complete trial division certifies all three primes.
This finite example is not an infinite family and does not satisfy the
two complete source equations.

We therefore have not proved or disproved the implication

\[
(\text{ExactBalance and }L_j\to\infty)
\ \Longrightarrow\ \mathcal D_j\to\infty.
\]

What is disproved is the proposed inference from branch counts,
distinctness, and the local formula alone. Any proof of that implication
for actual solutions still needs an arithmetic restriction on how the
charges can escape to large primes.

## 8. Precise remaining theorem

The immediate sufficient bridge would be a uniform failure of escape:
for instance constants B,N_0 with enough actual charges in [1,B] to
violate (17), or a universal lower bound on the weighted sums in
(15)/(22) exceeding their budgets once L+K is large.

One cannot assume such a bridge from the existence of L distinct
charges. A useful exact formulation is the counting function
\(N_{\mathscr C}(t)=|\{c\in\mathscr C:c\le t\}|\), for which

\[
\sum_{c\in\mathscr C}\frac1c
 =\int_1^\infty \frac{N_{\mathscr C}(t)}{t^2}\,dt.
\]

A lower bound on this integral, supplied by actual source ownership
or valuation balance, would connect combinatorial complexity to a
contradiction in one solution. Merely knowing
\(N_{\mathscr C}(\infty)=L\) does not.

The phase5 both-forest compactness theorem shows that a sequence of
actual solutions with a tending to infinity must have L+K tending to
infinity. By (21), the critical-frontier cardinality then also tends to
infinity, whereas its reciprocal sum remains below 53/50 by (23).
This is the precise size-escape behavior a further arithmetic argument
would have to exclude. Its impossibility has not been assumed here.

## 9. Verification and scope

- ForestCharges.lean: six proved theorems, including the exact extra-child
  count, distinct charged-set cardinality L, and marked critical-frontier
  cardinality. This is a generic forest result, not an added hypothesis
  on ExactBalance.
- MultiChildGraham.lean: eight proved theorems for rational local
  expressions, including the direct finite-product split.
- Both files compile under Lean 4.33.1 and Mathlib
  0df444a360eaa60ab8c11dca51a86af692955474, using only propext,
  Classical.choice, and Quot.sound. No admitted theorem or new axiom.
- The complete global product/logarithm applications and the integer
  family (24) are paper proofs. They are not silently promoted to Lean
  results.
- multi_child_check.py uses only Python integers, Fraction, complete
  trial division, and a positive exponential Taylor lower bound for all
  certificate decisions. Its output is multi_child_certificates.json.
- The U_kappa constant, the H2 floor a>=14, and the two-child inequalities
  are reused from phase4; their prior proofs are not counted as new.
- No new congruence sieve, source-branch enumeration, external message,
  Git commit, PR, or official H2 submission was performed by this task.

Sources in this workspace: research_phase3/BalanceCore.lean,
research_phase3/ForestCore.lean, research_phase3/global_graham.md,
research_phase4/GrahamPenalties.lean, research_phase4/GRAHAM_PENALTIES.md,
research_phase4/penalty_check.py, and research_phase5/BRANCHING_S_UNIT_LIMIT.md.
The shared-ledger starting point was commit
5fd3f68773ad04f40ed2f524b1a99bd9ba339ff6.
