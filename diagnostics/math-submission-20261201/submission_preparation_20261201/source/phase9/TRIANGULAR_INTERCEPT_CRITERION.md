# A triangular positive-polynomial criterion for bounded-leaf finiteness

Research date: 2026-11-30. Phase 9, Task 1. This is a paper theorem built
on the fixed-support branching proof from phase 8. Its two new analytic
steps are separately checked in `TriangularPositiveCore.lean`; the
assembled arithmetic theorem and the external ESS theorem are not
claimed to be Lean formalized.

## 1. Result and unchanged definitions

For actual positive-exponent solutions, keep the original equation

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p,\qquad a,e\ge1. \tag{1}
\]

The set `P` consists of distinct ordinary primes, meaning primes other
than 2 and 5. The complete ordinary-prime divisor forest has an edge
`p -> q` for each ordinary prime divisor `q` of `p+1`. Supply uniqueness
gives unique parents, the full ordinary part of every `p+1` is
squarefree, and every child is smaller than its parent. Write

\[
p+1=M(p)\prod_{q\in C(p)}q,
\qquad M(p)=2^{v_2(p+1)}5^{v_5(p+1)}. \tag{2}
\]

`L(P)` counts all terminal leaves in both source forests. The unchanged
`K(P)` counts **internal** vertices with `M(p) != 2`; a branch whose
multiplier is 2 does not contribute to `K`.

The phase 8 theorem assumed that every compressed affine intercept
belongs to the same finitely generated group

\[
G=\langle 2,5,S\rangle\subset\mathbb Q_{>0}^{\times}, \tag{3}
\]

where `S` is one fixed finite set of ordinary primes. The theorem below
allows an intercept to have additional prime divisors, including large
actual forest vertices. The replacement hypothesis is a bounded
positive polynomial description in smaller retained labels. Those
labels are eliminated algebraically; they are not added as generators
of a solution-dependent S-unit group.

> **Theorem (triangular positive-polynomial intercept criterion).**
> Fix natural numbers `L0,R0,T0,D0`, with `T0 >= 1`, and one finite set
> `S` of ordinary primes. Consider actual solutions (1) with `L(P)<=L0`.
> Suppose each solution admits the following additional certificate.
>
> 1. Retain all branches and leaves, and at most `R0` additional unary
>    vertices. Contract the remaining unary paths.
> 2. For every nonempty contracted segment, write its exact identity
>    as `q_v=A_v z_v-beta_v`, where `q_v` and `z_v` are its top and
>    bottom labels. There is an expression
>
>    \[
>    \beta_v=\sum_{\nu=1}^{s_v}u_{v\nu}
>        \prod_{\ell\in\mathcal R}\ell^{d_{v\nu\ell}},
>    \quad 1\le s_v\le T_0,\quad u_{v\nu}\in G,
>    \quad d_{v\nu\ell}\in\mathbb N,
>    \quad\sum_\ell d_{v\nu\ell}\le D_0. \tag{4}
>    \]
>
>    Here `mathcal R` consists of the distinct retained top and bottom
>    labels. Every label appearing with positive degree in (4) is
>    **strictly smaller than `q_v` as an actual prime**.
>
> Then only finitely many actual triples `(a,e,P)` have such a
> certificate. In particular `K(P)` is uniformly bounded in this class.

The extra certificate is not known to follow from a leaf bound. This
theorem does not prove unrestricted `bounded L => bounded K` or H2.
It is stronger than the fixed-intercept-support criterion: set
`R0=0,T0=1,D0=0` and take `u_v=beta_v` to recover that criterion.

All coefficient values in (4) may vary between solutions. What stays
fixed is their common multiplicative group `G`, and the bounds on the
number of marks, terms, and degrees. A fixed set of coefficients, or a
bound on their heights, is not required.

## 2. The marked skeleton and its finite description

Let `B` and `R` denote the branch and root counts of the full forest.
The exact rooted-forest count gives

\[
B\le L-R. \tag{5}
\]

The actual forest is nonempty when `a,e>=1`: otherwise (1) would imply
`(1+2^(-a))(1+5^(-e))=2`, although the left side is at most `9/5`.
Thus `R>=1`.

After making the additional unary marks, the skeleton contains

\[
n=L+B+R_{\mathrm{extra}}
 \le 2L_0-1+R_0. \tag{6}
\]

Its nodes may have zero, one, or several children. For each node `v`,
let `z_v` be its marked bottom prime, and let `q_v` be the top of the
unary segment immediately above it. The segment may be empty. Its
internal multipliers in top-down order are `M_0,...,M_{h-1}`, and

\[
A_v=\prod_{i<h}M_i,
\qquad
\beta_v=\sum_{i=0}^{h-1}\prod_{j<i}M_j,
\qquad
q_v=A_vz_v-\beta_v. \tag{7}
\]

For an empty segment set `A_v=1,beta_v=0` and identify `q_v=z_v`.
For a nonempty segment `beta_v` is positive and odd. Since every
multiplier is at least 2, induction on (7) gives `beta_v<A_v`, so

\[
0<\beta_v<A_v<q_v,\qquad z_v<q_v. \tag{8}
\]

The bottom equations are

\[
z_v=W_v-1\quad(v\text{ a leaf}),\qquad
z_v=M_v\prod_{w\in C(v)}q_w-1\quad(v\text{ a marked nonleaf}). \tag{9}
\]

The second formula includes a marked unary vertex. Every `q_w` in
(9) is an actual immediate child of `z_v`, and hence `q_w<z_v`.
All `A_v,W_v,M_v` are positive `{2,5}`-units.

There are at most `2n` top/bottom labels. Their only possible
coincidences are `q_v=z_v` for empty segments: nonempty tops are
unmarked vertices in disjoint segments, while the bottoms are distinct
marked vertices. Identify those zero-segment coincidences before
specifying the order of the remaining labels.

For fixed bounds there are only finitely many discrete patterns:

- the temporarily labelled rooted skeleton and its root source colours;
- the empty/nonempty segment pattern;
- the increasing order of the distinct actual top/bottom labels;
- the term counts and degree vectors in (4);
- the source valuation `c=v5(2^a+1)`, whose previously proved possible
  values are `0,1,2`.

For clarity, if `n_* = 2L0-1+R0`, one can overcount parent maps by
`(n+1)^n`, source colours and zero patterns by `4^n`, and label orders
by `(2n)!`. For each segment there are at most

\[
\sum_{s=1}^{T_0}(D_0+1)^{2ns} \tag{10}
\]

ordered degree templates, before imposing the total-degree and
smaller-label restrictions. These crude finite bounds are sufficient.
For `L0=0` the actual positive-exponent class is empty and no skeleton
count is needed.

Fix one such discrete pattern. Declare the following positive
quantities to be independent formal coordinates: `X=2^a`, `Y=5^e`,
the nontrivial `A_v`, all `W_v,M_v`, and every coefficient `u_vnu` in
(4). All lie in the **one common group `G`**.

Every ordinary label is an integer polynomial in these coordinates.
Indeed, process the distinct actual labels in increasing order. A
bottom label uses only its smaller child tops in (9). A nonempty top
uses its smaller bottom and the strictly smaller labels of (4) in
(7). Empty tops have already been identified with their bottoms.
This proves strict acyclicity of the complete dependency graph,
including references across different branches or the two different
source forests. It is not enough to order only the marked bottoms.

In this elimination, no ordinary label is assumed to be an S-unit.
The minus signs in (7) and (9) are retained exactly.

## 3. ESS gives finitely many ratio templates

The full two source identities are unchanged:

\[
5^c\prod_{v\in R_2}q_v=X+1,
\qquad
2\prod_{v\in R_5}q_v=Y+1. \tag{11}
\]

These products include every actual root of its colour. Substitute the
polynomials just obtained into (11), move all terms to the left, and
remove formal zero terms. This gives two fixed polynomial equations
with rational coefficients in the fixed finite coordinate list.
Each equation has finitely many nonzero monomial terms, independently
of unary segment lengths or multiplier exponents. No explicit term
bound is needed here. The variables `X` and `Y` remain separate formal
coordinates, so the source polynomials are not identically zero.

At each actual solution partition the terms in each source equation
into minimal nonempty vanishing blocks. A block cannot be a singleton.
Dividing a block with `k` terms by one reference monomial gives an
equation

\[
\sum_{i=1}^{k-1}c_i\xi_i=1,\qquad
(\xi_1,\ldots,\xi_{k-1})\in G^{k-1}. \tag{12}
\]

The coefficients are fixed nonzero rational numbers. The equation is
nondegenerate because a proper vanishing subsum would contradict
minimality of the block. The ambient group has rank
`(2+|S|)(k-1)`. ESS Theorem 1.1 therefore gives finitely many possible
ratio vectors for this block; when `k=2` its single ratio is fixed
directly. There are finitely many partitions of each finite term list.

Consequently all actual coordinate points in the chosen pattern lie in
finitely many ratio templates. Each template fixes the two block
partitions and every monomial ratio within a block. The expanded source
equations themselves need not be nondegenerate.

The rank assertion concerns a group fixed across the entire pattern.
It is not a bound on the rank of a newly generated group for each
individual solution.

## 4. Interpolation preserves both sources, but positivity needs a new argument

Take any two actual coordinate points in one ratio template, denoted
`Z^(0)` and `Z^(1)`. Interpolate each base coordinate by

\[
Z_j(t)=Z_j^{(0)}\exp(\lambda_jt),
\qquad \lambda_j=\log(Z_j^{(1)}/Z_j^{(0)}),
\quad t\in\mathbb R. \tag{13}
\]

Equality of monomial ratios at both endpoints forces equality of the
corresponding exponential slopes. Therefore each ratio stays fixed
for every real `t`, and every minimal zero block remains zero. Both
full source identities (11) hold for all real `t`.

Define the ordinary labels by their eliminated polynomials. They are
continuous, and the identities (7), (9), and (4) hold for all `t`.
The interpolated labels need not be integers or primes. No assertion
is made that they satisfy the original valuation or supply conditions.

Unlike in phase 8, an interpolated intercept is not itself a positive
base coordinate: it is a polynomial in ordinary labels whose signs
are not yet known. Thus directly assuming `beta_v(t)>=0` would be
circular. The following boundary argument resolves this point.

### Positivity boundary lemma

Let `f_1,...,f_m` be continuous real functions on the real line, all
strictly positive at 0. Suppose that at every real `t`,

\[
\bigl(\forall i,\ f_i(t)\ge0\bigr)
\quad\Longrightarrow\quad
\bigl(\forall i,\ f_i(t)>0\bigr). \tag{14}
\]

Then all functions are strictly positive on the whole real line.
Indeed, the simultaneous strictly-positive region `U` is open because
the family is finite. The simultaneous nonnegative region `V` is
closed. Condition (14) gives `U=V`, and `0 in U`. Connectedness of
the real line therefore gives `U=R`. Equivalently, a first zero on any
finite interval would be a nonnegative configuration forbidden by
(14).

Apply this lemma to the distinct retained top and bottom labels.
To establish (14), fix a time at which all these labels are
nonnegative. Every expression (4) is then nonnegative: its coefficient
coordinates are strictly positive and all its powers have nonnegative
integer degree. Both products in (11) are positive; their root factors
are nonnegative, so every root top is strictly positive.

Descend the rooted skeleton. From a positive top and (7),

\[
A_vz_v=q_v+\beta_v>0
\]

gives a positive bottom, since `A_v>0`. For an empty segment this is
just `q_v=z_v`. For a marked nonleaf, (9) gives a positive product of
its child tops. All those factors are nonnegative, so each child top
is positive. Finite descent reaches every node and proves positivity
of all labels. This establishes (14) without presupposing positivity
away from the chosen nonnegative configuration.

At `t=0` the labels are actual positive primes. The boundary lemma now
proves

\[
q_v(t)>0,\quad z_v(t)>0
\quad\text{for every }v\text{ and every real }t. \tag{15}
\]

Empty root sets cause no problem: their products are 1, and there are
no corresponding root factors to check.

## 5. Triangular exponential rigidity fixes both source exponents

A positive exponential monomial means `C exp(u t)` with `C>0` and
real `u`. Two elementary facts are used.

First, if `C exp(u t)-1` is positive for every real `t`, then `u=0`:
otherwise the exponential tends to 0 in one of the two time
directions. The difference is therefore a positive constant.

Second, if

\[
C\exp(ut)-\sum_{i=1}^{s}D_i\exp(v_it)>0
\quad\text{for all }t,\qquad C,D_i>0, \tag{16}
\]

then every `v_i=u`, and the difference is the positive monomial
`(C-sum D_i) exp(u t)`. Each summand is bounded above by the positive
sum, hence `C exp(u t)>D_i exp(v_i t)` for all real `t`. Different
slopes would violate this inequality in one direction. The coefficient
of the difference is positive by evaluating at `t=0`. The empty-sum
case also holds directly.

Process the ordinary labels in the same increasing prime-value order
used for polynomial elimination.

- For a bottom label, all child tops are smaller and have already
  been proved to be positive exponential monomials. Its formula (9)
  is one positive monomial minus 1. By (15) and the first fact it is
  a positive **constant**. The leaf case uses `W_v` directly.
- For a nonempty top label, its smaller bottom is already a positive
  constant. All labels in its intercept description (4) are also
  smaller and already positive monomials. Each summand of that
  intercept is therefore a positive monomial. Formula (7) has the
  form (16), so the top is a positive monomial.
- An empty top is its bottom, already a positive constant.

Thus every root top is a positive exponential monomial. Each identity
(11) consequently has the form

\[
C\exp(ut)=D\exp(vt)+1\quad\text{for every real }t,
\qquad C,D>0. \tag{17}
\]

The positive difference of the two monomials first gives `u=v`, and
then its equality to 1 gives `u=v=0`. In the binary source `v` is the
slope of `X`; in the five source it is the slope of `Y`. Hence

\[
X^{(0)}=X^{(1)},\qquad Y^{(0)}=Y^{(1)}. \tag{18}
\]

One ratio template contains at most one exponent pair `(a,e)`. The
number of discrete patterns and templates is finite, so only finitely
many exponent pairs occur. For an actual solution the complete-source
reachability relation determines `P` uniquely from `(a,e)`; this is
checked separately in `SourceSupportUniqueness.lean`. Alternatively,
every vertex is smaller than its complete source value, so a fixed
pair admits only finitely many possible supports. Either argument
finishes the asserted finiteness of triples and of `K`.

## 6. Positive unit sums, binary digits, and retained-factor corollaries

### Bounded positive S-unit additive length

> **Corollary (bounded positive-unit sums).** Fix `L0,T0` and a finite
> ordinary prime set `S`. Consider actual positive-exponent solutions
> with `L<=L0`. If every positive intercept in the **canonical**
> decomposition is a sum of at most `T0` positive elements of
> `G=<2,5,S>`, then only finitely many actual triples occur.

This is the theorem with no additional marks and with degree zero:
`R0=D0=0`, using term cap `max(1,T0)` in the theorem. When `T0=0`,
there can be no positive intercept, so that convention covers the
boundary case as well. The intercept need not itself be in `G`; its ordinary
prime support is unrestricted. Positive summands, rather than a
signed S-unit representation, are essential to the proof.

For a positive rational number `b`, let `ell_G(b)` be the minimum
number of positive elements of `G` whose sum is `b`, when such a
representation exists. Set `ell_G(0)=0`. All nonnegative integer
intercepts have such a representation by binary expansion. Thus the
corollary bounds the class in which the maximum `ell_G(beta)` over
canonical segments is bounded, without bounding the intercepts'
prime divisors.

### A necessary binary digit-complexity escape

Let `wt_2(b)` be the number of 1-digits in the binary expansion of a
nonnegative integer `b`, with `wt_2(0)=0`, and define

\[
W_2(P)=\max_{\text{canonical segments }v}\operatorname{wt}_2(\beta_v),
\]

using maximum 0 if there are no positive intercepts. Binary expansion
writes each positive `beta` as exactly `wt_2(beta)` positive powers
of 2, all in `<2,5>`. Hence

\[
L(P)\le L_0,\quad W_2(P)\le T_0
\quad\Longrightarrow\quad
\text{only finitely many actual }(a,e,P).
\]

For an arbitrary actual class with fixed `L0`, this gives the exact
boundedness equivalence

\[
\boxed{\text{uniform bound on }K(P)
\quad\Longleftrightarrow\quad
\text{uniform bound on }W_2(P).}
\]

The reverse implication is the new finite-class corollary. For the
forward implication, a bound `K<=K0` gives the inherited explicit
`max(a,e)<=A(L0,K0)`. Every canonical intercept satisfies
`beta<q<=5^A+1`. Since `5^A+1<=2^(3A+1)`, its binary digit length,
and therefore its number of 1-digits, is at most `3A+1`; the coarser
integer bound `3A+3` is also available. Zero intercepts are already
covered by the convention above.

In particular, for a sequence of actual solutions with `L(P_j)<=L0`,

\[
K(P_j)\longrightarrow\infty
\quad\Longleftrightarrow\quad
W_2(P_j)\longrightarrow\infty.
\]

For the forward direction, each fixed digit cap admits only finitely
many triples and hence a finite maximum of `K`; eventually the
sequence exceeds that maximum. This proves full divergence, not just
unboundedness on a subsequence. The converse follows from the
explicit digit bound for each fixed `K0`. The same finite-class
argument shows that `K(P_j)->infinity` forces the maximum
`ell_G(beta_v)` to tend to infinity for **every fixed** group
`G=<2,5,S>`.

A bound on the number of binary *runs* is a different condition. Its
short power-of-two representation generally uses negative signs.
The positivity argument above does not prove finiteness from a
bounded number of runs, and no such assertion is made.

### Prime support through a bounded closed set of actual vertices

> **Corollary (bounded closed marking with bounded multiplicity).**
> Fix `L0,R0,D0` and a finite set `S` of ordinary primes. Suppose every
> actual solution in a class with `L<=L0` admits at most `R0` additional
> unary marks such that, for **every resulting nonempty segment**, all
> ordinary prime divisors of its intercept outside `S` occur among the
> resulting retained top/bottom labels, and their total multiplicity is
> at most `D0`. Then that class has only finitely many actual triples.

To prove it, factor each intercept as

\[
\beta_v=u_v\prod_{\ell\in\mathcal R}\ell^{d_{v\ell}},
\qquad u_v\in\langle2,5,S\rangle,
\qquad\sum_\ell d_{v\ell}\le D_0. \tag{19}
\]

Only its prime factors outside `S` need be displayed. They are smaller
than `q_v` by (8), so the strict dependency condition is automatic.
Apply the theorem with `T0=1`.

This corollary permits new, arbitrarily large ordinary intercept prime
divisors *in its hypothesis*: such a divisor may be an actual retained
vertex, rather than a member of the fixed set `S`. The theorem proves
that a whole actual positive-exponent class cannot exploit this
possibility indefinitely while keeping the marking and multiplicity
bounds.

The word “resulting” is essential. One cannot mark prime divisors of
the original intercepts and then assume the new intercepts satisfy
the same condition. Splitting a segment changes its intercepts. A
bounded, closed marking certificate must cover all segments after all
marks have been inserted.

In particular, none of the following unproved implications is used:

- all intercept factors outside `S` belong to the full `P` implies a
  bounded number of marks suffices;
- bounded number of distinct such factors implies their total
  multiplicity is bounded;
- splitting an intercept preserves its prime support.

For any hypothetical sequence with `L(P_j)<=L0` and `K(P_j)->infinity`,
the theorem implies that, for every fixed `S,R0,T0,D0`, eventually no
member can admit the corresponding triangular certificate. This is a
necessary escape condition for the full two-source problem, stronger
than requiring escape of the intercept prime support alone.

## 7. Two exact examples identifying the arithmetic obstruction

The first example is an inherited part of an already checked actual
even-`e` control solution. The second is a local prime-chain example
for which both full source equations (1) are not asserted. They
diagnose proposed shortcuts; neither is a new odd-`e` result or a
counterexample to the remaining H2 claim.

### An intercept can equal an actual intermediate vertex

All three numbers `109,11,3` are ordinary primes, and

\[
109+1=10\cdot11,\qquad11+1=4\cdot3,\qquad3+1=4.
\]

Compressing the two unary edges gives

\[
109=40\cdot3-11. \tag{20}
\]

Thus the intercept is the intermediate actual prime `11`. An argument
claiming that a compressed intercept is automatically coprime to every
prime in its own unary chain is false. Coprimality with selected
endpoints or source factors would not justify that stronger statement.

This is not a newly constructed control: the inherited
`InterceptSourceArithmetic.lean` already checks the actual solution
`a=18,e=4` (`control_exactData`) with

\[
P=\{3,7,11,13,19,37,79,109,157,313\},
\]

and the indicated intercept relation within that forest
(`actual_internal_intercept_control`). Here `109` is a binary-source
root, not a full fixed-divisor five-source quotient; the even exponent
`e=4` is outside the odd-`e` H2 target. Thus merely imposing the two
full source equations cannot justify the proposed coprimality
assertion for all positive exponents.

### Splitting can introduce ordinary intercept support

All of `63463,7933,3967,31` are ordinary primes. The relations are

\[
63463+1=8\cdot7933,\quad
7933+1=2\cdot3967,\quad
3967+1=128\cdot31,\quad31+1=32.
\]

The full three-edge segment has

\[
A=8\cdot2\cdot128=2048,\qquad
\beta=1+8+16=25,
\quad63463=2048\cdot31-25. \tag{21}
\]

Its intercept has no ordinary prime divisor. Marking the intermediate
vertex `7933` produces a lower segment with

\[
7933=256\cdot31-3, \tag{22}
\]

whose intercept has the ordinary prime divisor `3`. This proves that
ordinary intercept support need not be preserved under splitting. It
does not assert that this particular mark would be forced by a
factor-closure procedure. The displayed arithmetic and primality
checks are elementary; the primality assertions can all be verified
by trial division by the primes up to 251. These diagnostic numerical
examples are not part of the new Lean modules.

One can also form a local two-component forest with leaf `3` and the
chain `7933 -> 3967 -> 31`. In its canonical decomposition the latter
intercept `3` is a retained label of the other component. This is a
degree-one description (19) with `S` empty and no extra marks. It
illustrates a cross-component dependency allowed by the new theorem;
the actual source equations must still be imposed before drawing any
finiteness conclusion about (1).

## 8. Why several simpler weakenings do not yet suffice

### Normalizing by the multiplier does not change multiplicative support

For any positive intercept, `A` belongs to `<2,5>`, so for a group
`G=<2,5,S>` one has the exact equivalence

\[
\beta\in G\quad\Longleftrightarrow\quad\beta/A\in G. \tag{23}
\]

The numerical bound `0<beta/A<1` is already automatic from (8).
Consequently that bound alone, or replacing the fixed-support
condition by fixed multiplicative support of `beta/A`, does not
weaken the arithmetic hypothesis of phase 8.

The positive-unit additive length in Section 6 is likewise invariant
under this normalization, but gives a genuinely weaker sufficient
condition than group membership:

\[
\ell_G(\beta/A)=\ell_G(\beta)\qquad(A\in G).
\]

Multiply every summand by `A` or `A^(-1)` to prove the two inequalities.
Thus bounded positive S-unit additive length of the normalized data
`beta/A` is sufficient for the new finiteness conclusion. Its mere
numerical containment in `(0,1)` is not the needed hypothesis.

### A per-solution group-rank bound is not a common-group hypothesis

For a skeleton with `n` segments the group generated by
`2,5,beta_1,...,beta_n` has rank at most `2+n` for that one solution.
This says nothing about whether the union over a family is contained
in one finitely generated group. The ESS uniform bound controls the
number of solutions in each fixed group; taking an infinite union of
such groups is not a finiteness argument. The present theorem keeps
`G` fixed and eliminates the extra labels using bounded polynomial
descriptions instead.

### Actual support alone does not furnish a bounded description

The first example shows that intercept factors can genuinely be
ordinary forest vertices. However, a bounded number of leaves does
not bound the number of such vertices on unary paths. Their
multiplicities in intercepts are not bounded by the elementary
inequality `beta<q`. Moreover, the second example shows that splitting
creates further intercept obligations. A proof of bounded closed
marking, bounded degree, or a different finite family of triangular
positive descriptions would be an additional arithmetic result. It
has not been supplied by the current local identities or by ESS.

Thus the new result is a rigorously sufficient replacement for
fixed intercept support, together with a precise remaining task. It
does not convert any of those missing hypotheses into a conclusion.

## 9. Verification scope and sources

The dependency elimination, finite pattern enumeration, minimal-block
ESS reduction, positivity descent, and assembled forest finiteness
are paper proofs. Root's `TriangularPositiveCore.lean` checks the new
analytic ingredients without importing an S-unit axiom:

- `positive_everywhere_of_nonnegative_boundary`;
- `positive_monomial_minus_sum_slopes`;
- `positive_monomial_minus_sum_is_monomial`.

The inherited `PositiveMonomialRigidity.lean` checks the monomial
minus one and source rigidity steps. `SourceSupportUniqueness.lean`
checks uniqueness of the actual support for fixed source exponents.
The first example in Section 7 has an inherited Lean control in
`InterceptSourceArithmetic.lean`; the splitting example is an
elementary paper computation. Neither is being counted as a new Lean
theorem declaration.

Primary Diophantine source: J.-H. Evertse, H. P. Schlickewei and
W. M. Schmidt, *Linear equations in variables which lie in a
multiplicative group*, Annals of Mathematics **155** (2002), 807–836,
Theorem 1.1 (printed p. 808),
https://arxiv.org/pdf/math/0409604 . Its finite-rank, nondegenerate
solution theorem is applied only to (12), with the fixed group and
rank explicitly identified above.

Local antecedents: `BOUNDED_LEAF_INTERCEPT_SUPPORT.md` (phase 8) for
the full two-source fixed-support theorem; `InterceptPrimeCap.lean`
for the elementary intercept-height comparison; and the exact source
forest modules for (2), (5), and (11). The present note gives its new
steps in full, so no external torus theorem is being assumed.
