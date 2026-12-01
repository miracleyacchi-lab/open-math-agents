# A rational path potential for the odd-e full forests

2026-12-01. Research continuation for the original H2. This note proves an
unconditional inequality for every actual solution in the **odd-e** subfamily.
It does not prove the original H2, does not cover its even-e subfamily by itself,
and does not prove that bounded total leaf count forces bounded K.

The restored M22–24 and `erdos1052_mixed_ray_proof.md` were read before writing
this note. Before freezing it, the latest shared ledger through Section 17 was
also restored, and M22–26, the previous C09 path bounds, and K32/M17/C10 were
checked. The modulo-3/modulo-5 restrictions and the use of path upper envelopes
are inherited ideas; they are not claimed as first discoveries here. The
contribution of this note is the explicitly verified all-even-multiplier
potential and its exact full-forest formulas. No Lean compiler is present in
this resumed environment; no new Lean acceptance is claimed.

## 1. Exact setting and the odd-e restriction

Let a,e be positive integers, e odd, and P a finite set of distinct primes other
than 2 and 5 satisfying

\[
 (2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p.                         \tag{1}
\]

All ordinary prime factors of p+1 belong to P, occur there with exponent one,
and have at most one supplying ordinary parent or source. Write

\[
 C(p)=\{q\ne2,5:q\text{ prime},\ q\mid p+1\},\qquad
 p+1=M(p)\prod_{q\in C(p)}q,
\]

where M(p)=2^u5^v, u>=1, v>=0. A leaf means C(p) is empty. The count K is the
number of **nonleaves** with M(p) != 2; a branching vertex with M(p)=2 does not
contribute to K.

Because 3 divides 5^e+1, (1) forces 3 in P and all its one unit of ordinary
supply is used by that source. Consequently 3 divides no p+1 for p in P.
Every p in P other than 3 therefore satisfies p=1 mod 3. The vertex 3 is a
root and a leaf (3+1=4), so its component is the singleton {3}.

The proof below uses no bound on a, e, K, the multipliers, or the number of
branching vertices. The original H2 admits even e as well; the condition
`Odd e -> e % 6 = 1` is not an assumption that e is odd.

## 2. Four-state Bellman inequality

For c in {1,2,3,4}, put

\[
 T(1)=1,\quad T(2)=\frac47,\quad
 T(3)=\frac17,\quad T(4)=\frac{11}{14}.                 \tag{2}
\]

Suppose q,p are ordinary primes, both 1 mod 3, and

\[
 p=mq-1,\qquad m\ge2\text{ even}.
\]

There is no smoothness assumption on m. Put c=q mod 5, d=p mod 5. Then
m=2 mod 6, c,d are in {1,2,3,4}, and d=mc-1 mod 5. We claim

\[
 \frac{1+T(d)}m\le T(c).                              \tag{3}
\]

For c=1 this follows from T(d)<=1 and m>=2. For c=2, m=2 gives d=3 and
equality; m=8 would give d=0 and is impossible; every other possible m is at
least 14, and (1+T(d))/m<=1/7<4/7. For c=3, m=2 is impossible, m=8 gives
d=3 and equality, and m>=14 gives the bound 1/7. For c=4, m=2 gives d=2 and
equality; every other possible m is at least 8 and gives at most 1/4<11/14.

An exact finite certificate is the following matrix of the smallest allowed
m for each ordered pair (c,d). All other such multipliers add a nonnegative
multiple of 30, so only these sixteen cases need evaluation.

| c \\ d | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| 1 | 2 | 8 | 14 | 20 |
| 2 | 26 | 14 | 2 | 20 |
| 3 | 14 | 26 | 8 | 20 |
| 4 | 8 | 2 | 26 | 20 |

Define the nonnegative local slack

\[
 \sigma(c,m)=mT(c)-1-T(d),\quad d=mc-1\pmod5.          \tag{4}
\]

Its zero cases are precisely

\[
 (c,m,d)=(1,2,1),(2,2,3),(3,8,3),(3,14,1),(4,2,2).
                                                                    \tag{5}
\]

Every positive slack is at least 15/14. To verify this last assertion, evaluate
the sixteen minimum multipliers above; their smallest positive slack is 15/14
at (c,m,d)=(3,20,4). Increasing m by 30 increases the slack by 30T(c)>=30/7.

The bounds (2) are optimal for the congruence-only relaxation: repeated
m=2 from state 1, repeated m=8 from state 3, and the initial transitions
2->3 or 4->2->3 give finite-path sums tending to the stated values. These are
not infinite prime chains: eventual composite values obstruct constant prime
rays. Optimality in this relaxed class is not a counterexample to H2.

## 3. Variable-multiplier paths and exact telescoping

Consider a finite upward path of ordinary primes

\[
 q_0=\ell,\quad q_i=m_iq_{i-1}-1\quad(1\le i\le n),
\]

all 1 mod 3, with arbitrary even integer m_i. Define

\[
 A_i=\prod_{j=1}^i m_j,\quad A_0=1,\qquad
 \theta_i=\sum_{j=1}^i\frac1{A_j},\quad\theta_0=0.
\]

Then q_i=A_i(ell-theta_i), and direct cancellation gives

\[
 \prod_{i=0}^n\frac{q_i+1}{q_i}
 =\frac{\ell+1}{\ell-\theta_n}.                       \tag{6}
\]

Put h(q)=q-T(q mod 5), w(q)=q/h(q), and
sigma_i=sigma(q_(i-1) mod 5,m_i). Equation (4) gives the exact identity

\[
 h(q_i)=m_ih(q_{i-1})+\sigma_i.
\]

After dividing by A_i and summing,

\[
 \theta_n=T(\ell\bmod5)-\frac{T(q_n\bmod5)}{A_n}
               -\sum_{i=1}^n\frac{\sigma_i}{A_i}.
                                                               \tag{7}
\]

In particular theta_n<T(ell mod 5), including the empty path n=0. Equivalently,
the single-edge inequality is

\[
 \frac{p+1}p\le\frac{w(q)}{w(p)},\qquad p=mq-1.        \tag{8}
\]

Combining (8) over the path produces the useful finite top correction

\[
 \prod_{i=0}^n\frac{q_i+1}{q_i}
 \le \frac{\ell+1}{\ell-T(\ell\bmod5)}
             \left(1-\frac{T(q_n\bmod5)}{q_n}\right).
                                                               \tag{9}
\]

The correction cannot in general be discarded when trying to obtain a sharp
global contradiction. Equality in (9) holds exactly when every edge on this
path has zero slack (the empty path included).

For the leaf 7, (2) gives theta<4/7 and the simpler strict path bound

\[
 \prod_{i=0}^n\frac{q_i+1}{q_i}<\frac{56}{45}.
\]

## 4. Transfer to every branching forest

Choose one child of every nonleaf. In the selected-edge graph every vertex has
at most one incoming edge (supply uniqueness) and every nonleaf exactly one
outgoing edge. Edges decrease the prime value, so there are no cycles. Thus
the selected graph partitions all vertices into disjoint finite paths, one
ending at each leaf. There are exactly L paths.

If p selects child q, its effective multiplier is

\[
 m=\frac{p+1}{q}=M(p)\prod_{r\in C(p)\setminus\{q\}}r.       \tag{10}
\]

This multiplier is an even integer >=2. It need not be {2,5}-smooth, so it is
essential that Section 2 allowed **all** even multipliers. Both labels are
1 mod 3 except for the isolated path {3}, which has no edges. Thus all paths
other than {3} satisfy Sections 2–3.

Let Lambda be the set of leaves other than 3, and let R_sel be the top labels
of their selected paths. These top labels comprise the original roots other
than 3 together with all children left unselected at branching vertices.
They are all distinct. Applying (9) path by path proves

\[
 F(P)\le\frac43
 \prod_{\ell\in\Lambda}\frac{\ell+1}{\ell-T(\ell\bmod5)}
 \prod_{r\in R_{\rm sel}}
          \left(1-\frac{T(r\bmod5)}r\right).             \tag{11}
\]

Consequently

\[
 F(P)\le\frac43
 \prod_{\ell\in\Lambda}\frac{\ell+1}{\ell-T(\ell\bmod5)}.
                                                               \tag{12}
\]

Inequality (12) is strict if Lambda is nonempty. Its universal version must
allow equality: the actual balance a=2,e=1,P={3} has F(P)=4/3. This example
is outside the original H2 cutoff e>=41.

Each actual leaf ell has ell+1=2^u5^v. Thus the leaf product can be bounded
using a subset of distinct smooth-minus-one primes. No finite cutoff on the
actual support or multipliers has been assumed.

For comparison with branching penalties, direct cancellation also yields

\[
 F(P)=\frac43\,
 \frac{\displaystyle\prod_{\ell\in\Lambda}
           \frac{\ell+1}{\ell-T(\ell)}
       \displaystyle\prod_{p\ {\rm internal}}\eta_p}
      {\displaystyle\prod_{r\ {\rm original\ root},\,r\ne3}w(r)},
\qquad
 \eta_p=\frac{M(p)\prod_{q\in C(p)}(q-T(q))}{p-T(p)}.     \tag{13}
\]

Here T(q) abbreviates T(q mod 5). For any chosen child q, (8) shows
eta_p <= product over other children r of (1-T(r)/r). This is a weighted
analogue of the ordinary branch loss. It remains valid when M(p)=2, which
is important because such branches are excluded from K.

## 5. A finite, exact primality refinement

Let H>=7. Define U_H(q) for primes q>=7, q=1 mod 3 as follows. For q>H set
U_H(q)=T(q mod 5). For q<=H, process the primes in decreasing order and take
the maximum of zero and the following finite collection:

1. (1+U_H(p))/m for every prime p<=H of the form p=mq-1 with m=2 mod 6.
2. For each d in {1,2,3,4}, (1+T(d))/m_d, where m_d is the smallest integer
   m>=2 satisfying m=2 mod 6, mq-1=d mod 5, and mq-1>H.

There is one such congruence class modulo 30 for each d, so each m_d is found
by a single ceiling operation. For the first collection p>q automatically,
and its U_H(p) has therefore already been calculated. This is a finite
descending recursion, not an assumption of convergence of value iteration.

**Claim.** Every finite actual upward path starting at q has theta<=U_H(q).
Indeed, its first parent p<=H is one of the checked prime transitions, while
a parent p>H has a state d, multiplier m>=m_d, and its remaining theta<T(d).
Induction on the number of remaining vertices below H proves the claim.
Empty paths have theta=0. Section 2 likewise shows 0<=U_H(q)<=T(q mod 5).

Hence the full-forest inequality (12) remains valid when each T(ell mod 5)
is replaced by U_H(ell). A finite certificate may give all U_H(q) as exact
rational upper bounds and verify the listed finitely many inequalities;
there is no need to enumerate large primes or trust a floating-point optimizer.

This version deliberately accepts composite putative parents beyond H. It is
an upper bound, so this relaxation is safe. Actual primality is used only for
the finite set p<=H, with a deterministic certificate or direct division.

## 6. What this does and does not establish

The four-state potential supplies a rigorous upper envelope for arbitrary
variable multipliers, and the selected-child decomposition transfers that
envelope to all branching forests. It also exposes the exact nonnegative
weighted loss in (7), and the finite top-root loss in (11).

It does **not** bound K from L. Positive slack has a uniform arithmetic lower
bound, but its contribution in (7) is divided by A_i, which may be very large.
Arbitrarily many late positive-slack edges are therefore not excluded by this
identity alone. The analogous dilution is the obstacle already present in
the unary exception penalties. Nothing here treats varying ESS groups as one
fixed group, and no bounded-term S-unit equation is inferred from a long chain.

The root investigation is evaluating (12) with the refinement in Section 5
and smooth-leaf tail estimates. Any numerical result belongs to that separate
certificate; this note does not claim that the resulting upper bound is <2.

## 7. Independent exact arithmetic audit

`mod15_potential_audit.py` checks all sixteen minimal residue transitions,
all zero-slack cases, the 15/14 positive-slack floor, and a finite collection
of variable even-multiplier paths using exact fractions. The finite checks
illustrate the elementary proofs above; they are not a Lean kernel check and
are not a proof that an unsearched prime chain cannot occur.

Source scope: the exact equation and graph consequences are inherited from
the unchanged original H2 and the restored source notes in
`../source/LEDGER_PENDING.md` and `../source/erdos1052_mixed_ray_proof.md`.
The old mixed-ray note uses L for maximum chain length and K for off-chain
vertices; neither notation is imported here. In this note L and K retain the
full-forest leaf / internal-M!=2 meanings throughout.

Latest comparison source: `../source/ERDOS1052_SHARED_LEDGER_20261201.md`,
SHA256 `209572ac2326c514184ec89067586e516ad79187e7cb9176b81843310ac2a699`.
In particular M25–26 concern selected exponent representatives and labelled
congruence SCCs, while C09 already contains finite-depth smooth-path envelopes.
Their hypotheses and claimed scope are preserved; they are not counted again
as new results here. No claim of novelty in the full published literature is
made by this note.
