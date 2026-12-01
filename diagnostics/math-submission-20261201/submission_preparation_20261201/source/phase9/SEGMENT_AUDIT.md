# Bounded leaves, unary segments, and the remaining exception-count problem

2026-11-30. Phase 6, Task 1. The shared ledger at
`5fd3f68773ad04f40ed2f524b1a99bd9ba339ff6` was read, including M08 and
M09. Only new Phase 6 files are used here.

## 1. Result and unresolved statement

The suggested bound of at most \(2L-1\) unary segments is correct for
a nonempty finite forest, with the precise conventions in Section 2.
It bounds the number of path components after branching vertices are
removed. It does not bound the number of exceptional multiplier steps
inside any one of those paths.

I have not proved that bounded total leaves imply bounded total
exception count in actual ExactData. No counterexample to that
statement or to H2 is claimed. This note proves several exact
consequences, beyond the count of S-unit variables:

1. A precise segment-count formula, including root and branch-to-branch
   corrections, and a concentration bound for exceptional steps.
2. Exact affine and Graham-factor identities for every actual unary
   segment. In particular, all its unary reset losses have a bounded
   sum independent of its length or exception count.
3. An exponential lower bound for its *unnormalized* affine defect,
   explaining why that lower bound disappears after normalization by
   the segment's size.
4. For each fixed leaf bound, uniform boundedness of \(K\) is equivalent
   to uniform boundedness of \(a\), by the actual valuation budget and
   the explicit Phase 6 refinement of M09. With both structural bounds,
   that refinement bounds \(\max(a,e)\) by an explicitly defined finite
   integer. The requested implication is therefore exactly the remaining
   bounded-leaf exponent problem for this class.

The original exact balance, all ordinary-prime conditions, and both
complete source equations remain the target. The relaxed integer model
in Section 7 is explicitly separated from them.

Throughout the actual-solution statements, \(a,e\ge1\), and
\(P=D_2\sqcup D_5\) is the **whole** ordinary prime forest.
Write \(L,R,B\) for its numbers of terminal leaves, roots, and branching
vertices. Put

\[
M(p)=2^{v_2(p+1)}5^{v_5(p+1)},\qquad
K=\#\{p\in P:p\text{ internal},\ M(p)\ne2\}.
\]

The source partition, child closure, squarefreeness, and unique-parent
facts are those already proved for ExactData. No freely selected roots
or incomplete successor factorizations are substituted.

The actual forest is nonempty: if \(P=\varnothing\), exact balance would
give \((1+2^{-a})(1+5^{-e})=2\), whereas the left side is at most
\((3/2)(6/5)=9/5<2\). Abstract empty forests are treated separately
when discussing the combinatorial formulas.

## 2. What exactly is bounded by \(2L-1\)

Remove every branching vertex from the underlying finite forest. Each
remaining nonempty connected component is a path, because each retained
vertex has at most one ordinary child and at most one parent. Call
these components the **unary segments**, and let their number be \(S\).
They can include terminal leaves; a singleton leaf is a segment with
zero unary edges.

Let \(R_B\) be the number of roots which are branching vertices and
\(E_{BB}\) the number of edges from a branching vertex to a branching
child. A segment's top vertex is either a nonbranching original root
or a nonbranching child of a branching vertex. Hence

\[
S=(R-R_B)+\sum_{p\text{ branching}}\deg^+(p)-E_{BB}.
\]

The ordinary finite-forest identity

\[
L=R+\sum_{p\text{ branching}}(\deg^+(p)-1)
\]

therefore gives the exact formula

\[
\boxed{S=L+B-R_B-E_{BB}.}\tag{1}
\]

In particular,

\[
B\le L-R,\qquad
\boxed{S\le L+B\le2L-R\le2L-1.}\tag{2}
\]

The last inequality assumes a nonempty forest, so \(R\ge1\). The
empty case has \(L=R=B=S=0\) and is handled separately.

This convention also allocates every unary parent step exactly once.
If a segment ends at a leaf, that leaf is its lower endpoint. If its
lowest retained vertex has a branching child, include its edge to that
child and use the branching child as the lower endpoint. Branching
parent steps themselves are kept outside the unary segments.

At most \(B\) of the \(K\) exceptional internal vertices are branching.
Consequently some segment contains at least

\[
\frac{(K-B)_+}{S}
\ge\frac{(K-L+R)_+}{2L-R}
\tag{3}
\]

exceptional unary steps, whenever the right side is positive. Integer
ceilings can be added. Thus bounded \(L\) and increasing \(K\) force
increasing exception count inside at least one of a bounded number of
segments. They do not create more branching.

## 3. Exact affine data carried by a segment

Write the unary part of one segment, from top to bottom, as

\[
x=q_0,\ q_1,\ldots,q_n=z,
\qquad q_i+1=M_iq_{i+1}\quad(0\le i<n),
\tag{4}
\]

where \(M_i=2^{h_i}5^{t_i}\), \(h_i\ge1\), \(t_i\ge0\).
Both endpoints are actual ordinary primes; the bottom may be a leaf
or a branching vertex. The same identities hold for positive integer
chains with bottom \(z\ge3\), but those are not automatically prime
forests.

Define the prefix products and affine intercept by

\[
A_0=1,\qquad A_i=\prod_{j<i}M_j,\qquad
A=A_n,\qquad \beta=\sum_{i=0}^{n-1}A_i.
\]

Repeated substitution in (4) gives

\[
\boxed{x=Az-\beta.}\tag{5}
\]

Let

\[
\Delta=A-\beta-1.
\]

The identity \(\sum_i A_i(M_i-1)=A-1\) gives the more informative form

\[
\boxed{
\Delta=\sum_{i=0}^{n-1}A_i(M_i-2)\ge0,
\qquad x-1=A(z-1)+\Delta.
}\tag{6}
\]

Always \(0\le\Delta<A\). For an empty segment, \(A=1\),
\(\beta=\Delta=0\). For a nonempty one, \(\beta\ge1\) and
\(\Delta\le A-2\).

The multiplier \(A\) is a \(\{2,5\}\)-unit, but \(\beta\) generally
is not. The already certified complete local prime chain

\[
7933+1=2\cdot3967,\qquad3967+1=2^7\cdot31
\]

has \(A=256\) and \(\beta=3\):
\(7933=256\cdot31-3\). It is a concrete prime-chain example of a
nonsmooth intercept. As in PR45, this local chain is not presented as
a complete source forest or an ExactBalance solution.

Replacing an entire segment by one smooth multiplier and discarding
\(\beta\) would change its equation. Treating \(\beta\) as a fixed
coefficient while it varies between solutions would change the
quantifiers of a proposed S-unit application.

## 4. Exception count grows the defect, but all unary penalties remain summable

Let \(k\) be the number of \(M_i\ne2\) in this segment. Each such
multiplier is at least 4. At the \(j\)-th exceptional position, counted
from the top starting at \(j=0\), its prefix product is at least
\(4^j\), and its \(M_i-2\) is at least 2. Therefore

\[
\boxed{3\Delta\ge2(4^k-1).}\tag{7}
\]

Equality is attained algebraically when all multipliers are 4 and
there are no other steps. This is not a claim that all the resulting
integer vertices are prime.

However the actual Graham factor at a unary parent is

\[
\rho_i=\frac{M_i(q_{i+1}-1)}{q_i-1}
=1-\delta_i,
\qquad
\delta_i=\frac{M_i-2}{q_i-1}.
\]

Multiplying the factors cancels every interior endpoint:

\[
\boxed{
\prod_{i<n}\rho_i
=\frac{A(z-1)}{x-1}
=1-\frac{\Delta}{x-1}
>\frac{z-1}{z}.
}\tag{8}
\]

The strict last inequality follows from \(\Delta<A\), including the
empty-segment case. Thus even an arbitrarily long segment, if it is
admissible, cannot make the product of its unary factors arbitrarily
small while the bottom endpoint is fixed.

There is also an entirely rational telescoping bound. At one step,
\(q+1=Mz\), direct subtraction gives

\[
\left(\frac1{z-1}-\frac1{q-1}\right)
-\frac{M-2}{q-1}
=\frac{z+M-3}{(z-1)(q-1)}>0.
\]

Summing along (4),

\[
\boxed{
\sum_{i<n}\delta_i
\le\frac1{z-1}-\frac1{x-1}
<\frac1{z-1}.
}\tag{9}
\]

The first inequality is strict for a nonempty segment and equality
for an empty one. From (8) one may alternatively use
\(\sum_i\delta_i\le-\log\prod_i\rho_i
<\log(z/(z-1))\).

Applying (9) to every segment of the nonempty actual forest gives

\[
\boxed{
\sum_{p\text{ unary}}\frac{M(p)-2}{p-1}
<\sum_{s=1}^S\frac1{z_s-1}
\le\frac S2
\le L-\frac R2.
}\tag{10}
\]

The bottom endpoints \(z_s\) are ordinary primes, hence at least 3.
The sharper logarithmic version has final bound
\((2L-R)\log(3/2)\).

These are single-solution identities and inequalities for the actual
prime forest. They do not assume an unbounded family exists. They show
precisely why the exponential growth of the unnormalized defect in
(7) does not by itself yield a divergent normalized loss: the segment
size \(A\), and hence its top value, grows at the same time.

This does not rule out an arithmetic proof that large \(k\) is
impossible. For example a new source-specific lower bound on the sum
in (9), tending to infinity with \(k\), would contradict (9) and
would be useful. No such lower bound is currently established.

## 5. The valuation budgets and the exact equivalence for fixed L

Put \(c=v_5(2^a+1)\). The actual budgets are

\[
\sum_{p\in P}h_p=a,\qquad
\sum_{p\in P}t_p=e-c.
\tag{11}
\]

In particular \(|P|\le a\). Leaves and exceptional internal vertices
are disjoint, so

\[
\boxed{K+L\le|P|\le a.}\tag{12}
\]

For a more detailed accounting, let \(K_2\) count internal vertices
with \(h_p\ge2\), and let \(K_5\) count those with \(h_p=1,t_p\ge1\).
Then \(K=K_2+K_5\) and

\[
a\ge L+2K_2+K_5,\qquad e-c\ge K_5,
\qquad 2K\le a+e-c-L.
\tag{13}
\]

These are valid restrictions, but their right-hand sides contain the
unbounded exponents being studied. The available cap \(c\le2\) does
not cap \(e-c\). No bound in terms of \(L\) alone follows here.

Fix \(L_0\), and consider actual solutions with \(L\le L_0\) and
\(a,e\ge1\), retaining any extra original H2 hypotheses if desired.
Then the following two statements are equivalent:

\[
\begin{array}{ll}
\text{(i)}&\text{There is a uniform bound on }K.\\
\text{(ii)}&\text{There is a uniform bound on }a.
\end{array}
\tag{14}
\]

The implication (i) to (ii) follows from M09, now strengthened by the
elementary finite proof in `EXPLICIT_FINITE_BOUND.md`: under
\(L\le L_0\) and \(K\le K_0\), its explicitly defined integer
\(A(L_0,K_0)\) bounds \(\max(a,e)\). Its formula requires no bound
on either exponent as an input. Conversely (12) gives \(K\le a\).
Thus both statements in (14) are also equivalent to a uniform bound
on \(\max(a,e)\) in this fixed-leaf class. Proving bounded
\(L\Rightarrow\) bounded \(K\) would solve the bounded-leaf exponent
problem, rather than merely finish a routine combinatorial reduction.
It would not yet supply a uniform leaf bound for all H2 solutions.

## 6. Retaining both complete sources does not remove the affine intercepts

Let \(G_2,G_5\) be the actual source root sets, and write
\(H_i=\sum_{p\in D_i}h_p\), \(T_i=\sum_{p\in D_i}t_p\).
The full constraints are

\[
2^a+1=5^c\prod_{g\in G_2}g,
\qquad 5^e+1=2\prod_{g\in G_5}g,
\tag{15}
\]

\[
a=H_2+H_5,\qquad e=c+T_2+T_5.
\tag{16}
\]

Every root in (15) is the top of its actual component. Expressing it
through the bounded number of segments uses (5), while each branching
vertex uses \(p=M(p)\prod C(p)-1\). This keeps all endpoints coupled;
they are not free variables chosen independently of the source.

The remaining difficulty is the additive data \(\beta_s\), or
equivalently \(\Delta_s\), in those substitutions. One may retain
them as variables, but no fixed finite-prime-support group for them
has been proved. Or one may expand them into smooth terms, in which
case their number grows with the exception counts.

Already in a single complete quotient chain, M08's canonical signed
expansion has \(2k+2\) smooth terms and its fixed-coefficient unit
equation has \(2k+3\) variables. The direct-product group used there
has rank \(4k+5\). That canonical sum is nondegenerate, so deleting
vanishing subsums does not shorten it. This is **not** a proof that
every other representation must have that many terms: regrouping
into other smooth expressions might use additional arithmetic, and
has not been ruled out.

The theorem of Evertse--Schlickewei--Schmidt applies to a fixed number
of variables and a finite-rank multiplicative group, with a bound
depending on both. Its Theorem 1.1 was checked again at the primary
source, https://arxiv.org/pdf/math/0409604, printed page 808; see also
https://annals.math.princeton.edu/2002/155-3/p04. Counting segments
does not by itself check those parameters. Conversely, no statement
here asserts that S-unit or other Diophantine methods can never close
the problem.

Even after telescoping the Euler products, the exact coupling retains
a variable smooth ratio:

\[
(1+2^{-a})F(D_2)=\frac{5^{c+T_2}}{2^{H_5}},
\qquad
(1+5^{-e})F(D_5)=\frac{2^{H_5+1}}{5^{c+T_2}}.
\tag{17}
\]

Bounded leaf or segment counts have not bounded the exponents in this
ratio. Treating its limiting value as a fixed algebraic coefficient
would require another proof. This is the same coupled-limit issue
already identified in `multiple_rays.md`, not a new classification
with \(e\) held fixed.

## 7. A precise relaxed model showing what primality cannot be dropped

There is an unconditional integer construction retaining the **whole
numerical five-source quotient** but not its prime-factor forest.
Fix \(b\in\{1,2,4\}\), let odd primes \(p\) tend to infinity, and put

\[
Q_p=\frac{5^{bp}+1}{5^b+1}.
\]

Starting at \(Q_p\), repeatedly replace the current odd integer \(q>1\)
by

\[
\frac{q+1}{2^{v_2(q+1)}5^{v_5(q+1)}}.
\tag{18}
\]

This is a positive odd integer not divisible by 5 and is smaller than
\(q\). The process therefore terminates at 1. Record the previous
integer as the single terminal vertex. All the smooth multiplier and
terminal relations of M08 hold exactly, including maximal valuations
and strict decrease. There is just one integer chain.

M08 implies that the numbers of exceptional steps in these integer
chains tend to infinity: otherwise a fixed bound would allow only
finitely many exponents \(bp\), contradicting \(p\to\infty\).

This construction does **not** prove an unbounded family of actual
one-leaf prime components. Composite integers are treated as single
vertices; factoring them can reveal additional roots, branches, and
repeated ordinary supply. Nor does it impose the binary source or
ExactBalance. For example the exact quotient \(Q=521\), at \(b=1,p=5\),
is followed by 261, a composite integer, under (18).

Its role is limited and rigorous: the numerical quotient equation,
smooth local valuations, strict growth, and a single integer path do
not suffice for an exception-count bound without the missing prime
factorization and full-balance conditions. It is not a counterexample
to the desired implication in actual ExactData.

## 8. The genuine residual ray cannot be eventually periodic

M09's compactness argument also says what a hypothetical unbounded
\(a\) family with bounded total leaves would require. Its limiting
ordinary-prime support is infinite and has finitely many branching
vertices. It therefore contains an infinite unary ordinary-prime ray.
Every such ray must contain infinitely many exceptional steps, since
an eventual multiplier-2 tail is excluded by the checked Fermat lemma.

A slightly wider uniform restriction follows from the same elementary
method. An infinite ordinary-prime ray cannot have an eventually
periodic **full multiplier word** \(2^{h_i}5^{t_i}\). A repeated finite
block induces an affine map

\[
q\longmapsto Aq-\beta,
\qquad A=2^H5^T.
\]

Modulo the ordinary prime at the block's starting vertex, \(A\) is
invertible. The affine map is therefore a permutation of the finite
residue field. Its orbit starting at zero returns to zero after at
most that many block iterations. The corresponding vertex is strictly
larger than the starting prime and divisible by it, hence composite.

The pure-dyadic version of this periodic-block argument is already
in PR44, Section 8; the same proof covers mixed smooth multipliers
because the starting ordinary prime divides neither 2 nor 5. This is
an extension of that argument, not a new claim about periodicity.
Boundedly many states or multiplier residue classes do not make a
word eventually periodic. Aperiodic rays, if they exist with all the
necessary source constraints, remain to be controlled.

## 9. What would close the requested implication

The segment reduction isolates the missing statement to a bounded
number of **actual** unary prime segments with unbounded exceptional
complexity. A successful argument must use arithmetic omitted from
the relaxed model, for example:

- a uniform restriction on the attainable affine intercepts for the
  coupled complete sources (15), strong enough to bound exception
  counts through (7);
- a source-specific lower bound on the accumulated loss contradicting
  (9)--(10) when a segment has too many exceptions;
- an exclusion of the required aperiodic prime-ray limits with the
  coupled source products (17), without assuming individual limits
  algebraic or replacing full sources by selected factors.

These are identified proof obligations, not established hypotheses.
No finite congruence list or finite search is substituted for them.
The bounded-leaf implication for actual ExactData remains open in this
work.

## 10. Verification and provenance

Run `python3 research_phase6/segment_check.py` from the repository root.
It writes `research_phase6/segment_check.json`. The completed run passed
exact controls on 5,914 forests (including the empty forest), 5,317
choices of exceptional internal vertices, and 37,324 integer unary
segments built from 9,331 multiplier words. It checks (1)--(3) on those
forests and (5)--(9) on those segments. Equation (10) follows by summing
the universally proved segment inequality and using (2).

The affine identities and inequalities are proved above for all
parameters; finite tests are reproducibility controls, not an
enumeration proof. The local prime-chain example is checked by exact
trial division and credited to the already audited PR45 data. No new
prime candidate search is used.

Prior results inspected to avoid repetition:

- ledger M08 and M09, and their Phase 5 proof/audit files;
- `EXPLICIT_FINITE_BOUND.md` and its independent audit: the Phase 6
  explicit conditional bound on both source exponents;
- `research_previous/multiple_rays.md`, Sections 7--8;
- PR44, Section 8: periodic pure-prime-ray obstruction;
- PR47, Section 5: eventual modulo-5 types for pure tails, already
  proved there and not claimed as new here;
- PR45, Sections 8--9: exact order transport and the local reset
  example 7933 to 3967 to 31.

The new report is paper-level mathematics and exact finite controls.
It does not claim a new Lean proof of the bounded-leaf implication,
an external checker acceptance, or resolution of original H2.
