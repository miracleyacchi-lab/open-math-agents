# A single-solution budget route for an absolute bound on a

2026-11-30. This document distinguishes proved reductions from the missing
arithmetic theorem. **It does not prove the original H2.** No new congruence
filter, comparison of two solutions, or fixed-e limiting argument is used.

## 1. Exact state and the quantity that must contract

Assume one actual solution

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p,                 \tag{E}
\]

where a,e are positive integers and P is a finite set of distinct primes
different from 2 and 5. Retain the literal original H2 hypotheses in
`../research_construct/target_H2.txt`.

Write h(p)=v₂(p+1), t(p)=v₅(p+1), and c=v₅(2^a+1). Exact ordinary-prime
valuations give the complete, disjoint source forests D₂,D₅: ordinary
successors are squarefree and every ordinary prime has exactly one supplier,
which is a source or a larger ordinary prime. Every edge decreases the prime.

Set

\[
H=\sum_{D_2}h(p),\quad T=\sum_{D_2}t(p),\quad
Y=\sum_{D_5}h(p),\quad X=c+T.
\]

The audited exact source identities imply

\[
a=H+Y,\qquad 2^Y<5^X<2^{Y+1},\qquad 2X\le Y<3X.
\tag{1}
\]

Use the integer weight

\[
\boxed{W=H+2T.}\tag{2}
\]

It satisfies W≤a. Conversely a<H+3T+3c≤(3/2)W+3c. The boundary term c is
small without using the exclusion of 41 or any new finite filter:

\[
c=0\quad\text{unless }a=2u\text{ with }u\text{ odd};\qquad
c=1+v_5(u)\quad\text{in that case}.                 \tag{3}
\]

The second equality is the elementary lifting identity
v₅(4^u+1)=v₅(4+1)+v₅(u), for odd u. In particular a≥2·5^(c−1) when c>0.
For a≥24 and c≤2 we have c≤a/12. For c≥3, induction starting with
5²≥6·3 gives 5^(c−1)≥6c; hence a≥12c. Therefore

\[
\boxed{a\ge24\quad\Longrightarrow\quad a/2<W\le a.}\tag{4}
\]

This is the useful internal contradiction target: a hypothetical huge
solution needs a binary forest carrying weight comparable to a.

Let L be its number of terminal leaves. The proved lattice argument gives

\[
\boxed{L^3\le8a^2,\qquad L\le2a^{2/3}.}\tag{5}
\]

References for (1), closure, and (5):
`../research_previous/source_budget_audit.md`,
`../research_previous/branching_budget.md`, and
`../research_previous/descendant_budget.md`.

## 2. The actual threshold for a successful new theorem

It is enough to prove, with absolute C and some fixed θ<1/3,

\[
\boxed{W\le C(L+1)a^\theta.}\tag{6}
\]

Indeed (4),(5), and a≥1 imply

\[
a/2<W\le3C a^{2/3+\theta},\qquad
a<(6C)^{1/(1/3-\theta)}.                            \tag{7}
\]

The endpoint θ=1/3 does not give a contradiction. The convenient target
θ=1/4 already suffices:

\[
W\le C(L+1)a^{1/4}\quad\Longrightarrow\quad
a<(6C)^{12}\quad(a\ge24).                          \tag{8}
\]

Consequently an absolute integer bound is
max(23,ceil((6C)^12)). Polylogarithmic control would be considerably stronger
than necessary. The open issue is to prove (6) from arithmetic, rather than
to announce (6) as though it had been established.

## 3. How to isolate the missing local arithmetic

### 3.1 Exact decomposition, including a single very heavy vertex

For a≥24, (4) implies that D₂ is nonempty and L≥1. At every nonleaf choose one child edge. The selected edges partition all
vertices of D₂ into exactly L vertex-disjoint directed paths: there are
|D₂| vertices and |D₂|−L selected edges, and each selected component is a
path. Every unit of W occurs on one path, once.

For an integer B≥1, mark the h(p)+2t(p) cost units at each vertex, and cut
each path into full blocks of B units and a final remainder. A block may
begin or end inside the valuation charge at a vertex; this is only a
bookkeeping convention, and the actual integer p+1 remains available.
If M is the number of full blocks, then

\[
W<B(M+L).                                          \tag{9}
\]

Allowing cuts inside charges is essential: a proposed argument that controls
the number of vertices but leaves one arbitrarily large h(p) or t(p)
uncontrolled cannot establish (6).

Let the boundary vertices be roots, leaves, and vertices with at least two
ordinary children. If there are R roots, the branching excess is L−R, so
the number of these boundary vertices is at most 2L. Add one source marker
if desired, giving a set of size at most 2L+1.

### 3.2 A falsifiable full-source block-collision target

Here is a concrete form of the missing theorem, stated as a research target,
not a proved lemma. Set B=ceil(a^(1/4)). Start with the **complete**
factorizations of both sources and all their ordinary successors, with the
original exponent hypotheses and binary budget W≤a. For any family of
disjoint B-unit blocks as above, prove either:

1. an ordinary prime q occurs twice among the actual source/successor
   factors, or with exponent at least two in one such factor; or
2. every block has an arithmetically defined witness among the boundary
   vertices/source marker, and each witness is used at most an absolute K
   times.

The output in item 1 is an explicit valuation contradiction to (E). The
output in item 2 is an actual map with a uniform bound on each fibre, not
merely the statement that every block has *some* witness. It gives
M≤K(2L+1). Since B≤2a^(1/4), (9) then gives

\[
W<2(2K+1)(L+1)a^{1/4},                             \tag{10}
\]

and (8) closes the absolute bound with C=2(2K+1).

**The no-reuse clause is indispensable.** A proof that sends every long
piece to the same root, small prime, or branch vertex does not bound M.
Nor may one split a heavy valuation into many blocks and charge all of them
to that same valuation occurrence without proving a uniform multiplicity
bound.

This is a protocol for the needed local theorem, not a proof of its witness
construction. Merely postulating that construction would still leave the
main mathematics undone. The next subsection identifies the precise
integer equations that such a construction has to exploit.

### 3.3 Exact path equations and the missing bridge to a collision

For an upward path p₀,p₁,…,pₘ, with p₀ terminal, write

\[
p_0+1=2^{h_0}5^{t_0},\qquad
p_i+1=M_i p_{i-1},\quad
M_i=2^{h_i}5^{t_i}S_i\quad(i\ge1),                 \tag{11}
\]

where Sᵢ is the product of the off-path ordinary children. Put

\[
A_0=D_0=1,\quad A_i=M_iA_{i-1},\quad D_i=M_iD_{i-1}+1.
\]

Then, exactly,

\[
p_i+D_i=A_i(p_0+1),\qquad A_i\le D_i<2A_i.         \tag{12}
\]

At the source root r=pₘ, put Hγ=Σhᵢ, Tγ=Σtᵢ, Sγ=∏Sᵢ. Let R be the
product of **all other** ordinary binary-source roots and C₀=5^cR. Full
source completeness gives

\[
r+D=2^{H_\gamma}5^{T_\gamma}S_\gamma,\qquad
C_0r=2^a+1.                                       \tag{13}
\]

Because Hγ≤a, this yields the positive integer

\[
\boxed{
J_\gamma=\frac{C_0D+1}{2^{H_\gamma}}
=5^{c+T_\gamma}RS_\gamma-2^{a-H_\gamma}.}\tag{14}
\]

Thus a heavy path gives unusually high simultaneous valuation demands on
a specific source complement R and an explicit affine path quantity D.
The side branches Sγ and the other roots R are not free parameters: their
complete descendant forests must be disjoint from the path and from the
complete five-source forest. This is the place where a one-solution
collision theorem would have to act.

Two errors must be avoided here:

- Discarding R, Sγ, or their unprocessed factors loses source completeness.
- Jγ is an integer, but it is **not automatically a source or a successor**.
  A prime factor of Jγ is not therefore known to belong to P. Declaring it
  a new required prime, without a separate divisibility bridge to an actual
  source/successor, would be invalid.

An effective local proof must produce that bridge, or construct the
bounded-overlap witnesses of §3.2 from (13)–(14). At present this bridge is
missing. Ordinary linear logarithmic mass conservation is exactly critical,
and a direct linear-forms estimate includes unknown heights from R,Sγ,D;
these heights can grow with a. A fixed-height S-unit theorem cannot simply
be substituted.

## 4. Exact frontier defect: a register that retains every source factor

There is a useful exact integer state for attacking that missing bridge.
Start with both complete sources, remove their factors 2·5^c, and process
ordinary primes from roots toward their descendants. Let U be the processed
vertices and let F be the multiset of current ordinary frontier obligations.
For an actual solution each obligation occurs once. Define

\[
Q=\prod_{q\in F}q,\quad
A=a-\sum_{p\in U}h(p),\quad
E=e-c-\sum_{p\in U}t(p),\quad
\Delta=2^A5^E-Q.                                  \tag{15}
\]

Cancellation over all unprocessed vertices gives

\[
\prod_{p\in P\setminus U}(1+1/p)=\frac{2^A5^E}{Q}.
\]

Hence Δ is a nonnegative integer, and is strictly positive while any
ordinary vertex remains. When a frontier prime q is processed, with
q+1=2^h5^tC, the transition is

\[
Q'=QC/q,\quad A'=A-h,\quad E'=E-t,\qquad
\boxed{\Delta=2^h5^t\Delta'+Q/q.}                 \tag{16}
\]

At the end Q=1,A=E=0,Δ=0. Initially
Q=(2^a+1)(5^e+1)/(2·5^c). The formula also gives the exact congruence
Δ≡Q/q (mod 2^h5^t), so a heavy valuation must be supplied by an actual
frontier state rather than an invented reservoir.

This recurrence is not itself a strict contraction proof: Δ initially is
exponentially large. Its normalized form is the familiar abundance
recurrence δ'=(qδ−1)/(q+1), where δ=Δ/Q. The useful new inequality would
have to control many terms Q/q together, while retaining the integer state,
source completeness, and nonreuse of ordinary primes. This is a precise
future register for testing such an inequality.

## 5. Why a separate root-order conjecture is not presently adopted

An attractive stronger shortcut would assert the following for every
collision-free complete successor tree T rooted at a prime r≠2,5 whose
order ordᵣ(2) is even:

\[
w(T)\le C\ell(T)(\operatorname{ord}_r(2)/2)^{1/4}.
\tag{17}
\]

Each binary root has ordᵣ(2)|2a, so summing (17) would imply the required
quarter-power compression. A logarithmic version would be stronger still.
There is a modest proved root restriction: h(r)≤2 for every binary-source
root. Indeed h(r)≥3 gives r≡7 (mod 8); the quadratic-residue supplement for
2 then gives 2^((r−1)/2)≡1 (mod r), where (r−1)/2 is odd. The order of 2
would be odd, contrary to 2^a≡−1 (mod r). This restriction applies to roots,
not to their descendants, and does not bound a high t(r).

Statement (17) is independent of ExactBalance and finite instances are
checkable, but no proof is available here. Even the one-leaf case asks for
a strong lower bound on the multiplicative order of 2 at primes with
highly restricted successors.

There is a useful explicit stress family. Suppose h≥3 and all numbers

\[
q_j=2^j(2^h-2)+1,\qquad 0\le j\le h-1,
\tag{18}
\]

were prime. They would form a one-leaf pure dyadic successor tree with
weight 2h−1. Its root is

\[
r=2^{2h-1}-2^h+1,
\]

and the exact Aurifeuille identity

\[
(2^{2h-1}-2^h+1)(2^{2h-1}+2^h+1)=2^{4h-2}+1
\tag{19}
\]

gives ordᵣ(2)≤8h−4. Arbitrarily large prime chains of this shape would
contradict (17). This document does **not** claim that such chains exist.
For example h=3,5,7 already fail at intermediate composite terms. More
generally q_(h−2)=Φ₆(2^(h−1)); if a prime ℓ other than 2 or 3 divides h−1,
put x=2^((h−1)/ℓ). Then Φ₆(x^ℓ)=Φ₆(x)Φ_(6ℓ)(x) has two factors greater
than one, making this term composite. This leaves, rather than settles, a much thinner potential
stress family.

The point is methodological: a general root-order bound would have to
exclude such prime chains. The full-source route may instead exploit the
other factor in (19), whose descendants must coexist with the chain. That
is precisely the arithmetic information omitted by a one-root conjecture.

The finite control `root_order_probe.py` exhaustively checks all primes up
to 10^6 using a smallest-prime-factor sieve, constructs collision-free
successor trees, and computes orders by modular exponentiation. It found
4377 admissible roots of even order. The largest sampled ratio in (17)
was about 4.31318, for r=17539, ordᵣ(2)=222, w=14, ℓ=1. This is a
falsification control only: it does not support a claimed universal C.
Results are in `root_order_probe_results.json`.

## 6. Controls against earlier insufficient arguments

The PR audit in `pr40_49_audit.md` records a particularly strong relaxed
countermodel from PR #42:

\[
a=6,\quad e=43,\quad P=\{3,499,4\cdot5^{39}-1\}.
\]

The last number is prime, both total stopping budgets match a,e, ordinary
closure is collision-free, and the literal exponent filters hold. But 13,
an actual factor of the binary source, is missing. Its ordinary abundance
is about 1.336 rather than the required 1.969. This is **not** a solution
of (E); it rules out using total budgets plus a self-contained forest as
a substitute for complete sources. The larger relaxed forests in
`../research_resolution/rigidity_attack.md` separately rule out source-free
abundance caps and inference from eligibility of just selected roots.

Known exact finite solutions and the completed-source samples in
`source_completeness_probe_results.json` are useful controls, but cannot
prove an asymptotic compression theorem. The existing pointwise bounds
2h(p)≤a in D₂ and 2t(p)<e in D₅ permit many charges on one path; they do
not prove (6) or bounded witness reuse.

## 7. Status of the design

The absolute-bound implication is now explicit and uses one solution only:

\[
\text{full-source local collision/charging theorem}
\Longrightarrow W\le C(L+1)a^{1/4}
\Longrightarrow a<(6C)^{12}.
\]

Equations (1)–(16), the threshold θ<1/3, the forest decomposition, and the
frontier recurrence are established deductions from the stated hypotheses.
The unproved content is the arithmetic production of collision witnesses
or a bounded-overlap charging map in §3.2, with the divisibility bridge
explained after (14). Neither a congruence list nor a new name for that
missing theorem supplies its proof. No unconditional H2 proof or unbounded
family of exact solutions has been obtained here.
