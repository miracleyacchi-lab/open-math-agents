# Uniform smooth-leaf tails and localization of all branching loss

Date: 2026-11-30 JST. Continuation from phase7 commit `1cce877`.

## Result and exact scope

For every actual `ExactData a e P` and every natural m, the following
finite estimates are now proved in Lean:

\[
\boxed{
\sum_{\substack{p\in P\\p>2^m}}\frac1p
 \le \frac{2(m+1)^2+4}{2^m}.
}\tag{1}
\]

\[
\boxed{
F(P)-F(P\cap[1,2^m])
 \le \frac{4(m+1)^2+8}{2^m}.
}\tag{2}

There is no hypothesis bounding L, K, the source exponents, the number
of supported primes, or the largest prime. Both source forests are
already present in the actual support P. The leaf smoothness and
injectivity used in the proof are derived from exact balance.

For any set J of internal vertices all of whose children exceed 2^m,

\[
\boxed{
\sum_{p\in J}(1-\rho_p)
 \le\frac{2(m+1)^2+4}{2^m}.
}\tag{3}

In particular J can be all branches whose minimum child exceeds 2^m.
Their total loss is uniformly small, even if their number is large.

An elementary explicit modulus, also proved in Lean, is

\[
\boxed{
T_n=2^{2n+8}\quad\Longrightarrow\quad
\sum_{p\in P,\ p>T_n}\frac1p\le2^{-n},\qquad
\sum_{p\in J,\ \min\operatorname{Ch}(p)>T_n}(1-\rho_p)\le2^{-n}.
}\tag{4}

The conceptual smooth-tail control was already present in phase3
`global_graham.md`, Section 4, and the shared ledger's M05. It is not
being renamed a new discovery. The new work is the explicit dyadic
modulus, the complete finite Lean proof starting from actual `ExactData`,
and the corresponding uniform upper bound on all high-child defects.

These statements do not give an upper bound on L or K. They quantify
why a large number of branches with very large children can have a
small total penalty; source arithmetic beyond these local properties is
still needed to rule out that type of escape in a hypothetical sequence
of actual solutions.

## 1. A finite boundary-leaf argument

Consider the complete decreasing forest F, and a positive integer
cutoff T. Its lower prefix has vertex set P intersect [1,T]. Because
children are smaller than parents, this prefix is descendant-closed.
Its leaves are exactly the original leaves at or below T.

The upper forest has the vertices p>T and retains only edges between
such vertices. Its leaves are of two kinds:

1. original leaves greater than T;
2. new boundary leaves p>T whose original children are all at most T.

For a new boundary leaf choose any original child q. This child is a
root of the lower prefix: its only possible original parent is p>T.
Different boundary leaves choose different children, by unique supply.
Consequently

\[
\#\{\text{new upper leaves}\}
 \le r(P_{\le T})\le L(P_{\le T})
 =\#\{\ell\text{ original leaf}:\ell\le T\}.
\tag{5}
\]

This handles the point that large vertices may terminate at small
leaves. It would be incorrect simply to discard those upward paths.
No unproved injection from all upper vertices into all leaves is used.

At every actual edge p to q,

\[
p-1\ge2(q-1).
\]

The weight w(p)=1/(p-1) therefore at least doubles on descent. Choose
one child of each nonleaf. Unique parenthood makes the chosen-child map
injective, so

\[
2\sum_{p\text{ nonleaf}}w(p)
 \le\sum_{p\text{ vertex}}w(p),\qquad
\sum_{p\text{ vertex}}w(p)\le2\sum_{p\text{ leaf}}w(p).
\tag{6}
\]

Apply (6) to the upper forest. Each new upper leaf has weight at most
1/T, while an original large leaf keeps its exact weight. Since 1/p
is at most w(p), equations (5)-(6) give

\[
\boxed{
\sum_{p>T}\frac1p
 \le2\left[
  \frac{\#\{\ell\le T\}}T+
  \sum_{\ell>T}\frac1{\ell-1}
 \right]
 =2\sum_{\ell\text{ leaf}}
    \min\left(\frac1T,\frac1{\ell-1}\right).
}\tag{7}

All counts and sums in this proof are finite.

## 2. Bound the smooth grid by a rectangle and two finite geometric tails

An actual leaf has

\[
\ell+1=2^h5^t,\quad h\ge1,\quad t\ge0,\quad\ell\ge3.
\]

The pair (h,t) is obtained from the factorization of ell+1. Distinct
leaf values give distinct pairs, since the displayed value recovers
ell. In Lean this injectivity is proved directly; it is not an extra
assumption about the support.

For T=2^m,

\[
\min\left(2^{-m},\frac1{\ell-1}\right)
 \le\min\left(2^{-m},\frac2{2^h5^t}\right),
\tag{8}
\]

because ell>=3 implies 1/(ell-1)<=2/(ell+1).

Let S be the finite set of actual exponent pairs. Partition it into
the following three regions, enlarging the two tails when convenient:

| Region | Defining bounds | Contribution to the sum in (8) |
|---|---|---:|
| Rectangle | 1<=h<=m+1, 0<=t<=m | at most (m+1)^2 / 2^m |
| Horizontal tail | h>=m+2, t>=0 | at most 5/(4*2^m) |
| Vertical tail | 1<=h<=m+1, t>=m+1 | at most 1/(2*5^m)<=1/(2*2^m) |

The tail computations use the finite inequality

\[
\sum_{i\in A}r^i\le\frac{r^k}{1-r}
\quad(0\le r<1,\ i\ge k\text{ for }i\in A),
\tag{9}
\]

proved by embedding A into one finite interval and using the finite
geometric-sum identity. Thus no infinite series is a formal dependency.
The double sum is bounded by the product of the two projection sums.

The total bound is

\[
\sum_{(h,t)\in S}\min\left(2^{-m},2^{1-h}5^{-t}\right)
 \le\frac{(m+1)^2+7/4}{2^m}
 \le\frac{(m+1)^2+2}{2^m}.
\tag{10}
\]

Combining (7)-(10) proves (1). Parity restrictions on (h,t), primality
restrictions within the smooth grid, and the source valuation budgets
could improve the constant, but none is needed for this universal bound.

## 3. The abundance product and both complete sources

The already formalized finite product estimate is

\[
F(P)-F(S)\le2\sum_{p\in P\setminus S}\frac1p,
\qquad S\subseteq P.
\tag{11}
\]

Its input F(P)<2 is derived from the exact balance

\[
F(P)=\frac2{(1+2^{-a})(1+5^{-e})}.
\tag{12}
\]

Taking S=P intersect [1,2^m] in (11), then applying (1), proves (2).
Thus the full source equations and the numerical source target are
connected to an effective finite prefix without any bounded-complexity
hypothesis.

A simple paper consequence that uses both exponent sizes is: if
a>=m and e>=m, then

\[
F(P\cap[1,2^m])\ge
2-\frac{4(m+1)^2+12}{2^m}.
\tag{13}
\]

Indeed 2-F(P)<=2*2^(-a)+2*5^(-e)<=4*2^(-m), and (2) supplies the
remaining error. Equation (13) is recorded as a paper corollary here;
the root agent's phase8 prefix-gap work separately handles source
targets when only one exponent is large.

The mechanism is already meaningful for validating finite prefix
certificates: an upper envelope for every allowed prefix, plus the
explicit tail, can be compared with the exact source target. It does
not assert that some finite cutoff must automatically yield a strict
enough envelope for every remaining H2 case.

## 4. Large-child branching defects have a uniform upper tail

Write

\[
U_p=\prod_{q\in\operatorname{Ch}(p)}(1-1/q).
\]

The actual smooth factorization p+1=M_p product(q) gives exactly

\[
\rho_p=\frac{p+1}{p-1}U_p.
\tag{14}
\]

This identity has a separate Lean theorem equating the new notation
with the earlier expression M_p product(q-1)/(p-1). There is no change
of penalty definition.

Because (p+1)/(p-1)>1 and U_p>0,

\[
\delta_p=1-\rho_p<1-U_p\le
\sum_{q\in\operatorname{Ch}(p)}\frac1q.
\tag{15}
\]

The final inequality is the finite product union bound. For J a set
of internal vertices with every child greater than T, disjointness of
the child sets gives

\[
\sum_{p\in J}\delta_p
 \le\sum_{q\in\bigcup_{p\in J}\operatorname{Ch}(p)}\frac1q
 \le\sum_{q\in P,\ q>T}\frac1q.
\tag{16}
\]

Equations (1) and (16) prove (3).

The formal inequality accepts any J subset P, since (15) is also a
valid upper inequality at a leaf. However a leaf's displayed defect is
negative. Whenever this result is described as a sum of nonnegative
internal or branching losses, J is restricted to nonleaves or branches.
No absolute-value bound for arbitrary J is claimed.

## 5. A completely explicit modulus

For n>=0,

\[
2(2n+9)^2+4\le2^{n+8}.
\tag{17}
\]

The base case is 166<=256. If N(n)=2(2n+9)^2+4, then

\[
2N(n)-N(n+1)=8n^2+56n+86\ge0,
\]

which proves (17) by finite induction. Substitute m=2n+8 into (1)
or (3): the numerator is at most 2^(n+8) while the denominator is
2^(2n+8). This proves (4) with no asymptotic shorthand.

For example n=10 makes the total contribution at labels greater than
2^28 at most 1/1024, irrespective of how many such supported labels or
high-child branches occur. This is a uniform upper bound, not evidence
that a particular solution or source family exists.

## 6. Why a uniform tail does not prove H2

Uniform summable tails prevent a positive amount of reciprocal mass
from escaping to infinity. They do not prevent arbitrarily many
vertices from escaping while their combined mass tends to zero.
The distinction is decisive for Task2: a count of distinct minimum
children cannot be substituted for a uniform positive mass per child.

Likewise, a sequence of actual supports may stabilize on each finite
prefix while the limiting support is infinite. Equations (1)-(2)
then permit a limiting abundance product, but do not show that the
limit is different from the rational source target. The earlier
bounded-(L,K) proof controls this additional issue through finite
structural complexity and prime-ray obstruction.

At a cutoff T a generic rational-prefix gap can be as small as the
reciprocal of a product of prefix primes (or its square). Such a
quantity can be much smaller than O((log T)^2/T). Therefore one cannot
increase T and claim that the new tail must beat every possible
denominator gap. A separate arithmetic or structural restriction on
the allowed prefixes remains necessary.

### A precise weakened-model warning: a rational limiting product 2

The following integer-block forests show that smooth terminal labels,
unique block parenthood, the doubling inequality, and uniform tails do
not by themselves exclude an infinite limiting product equal to 2.
They are **not prime forests and do not satisfy the complete sources**.

For N>=0 use two components:

\[
A_N=\{3\}\cup\{10\cdot2^i+1:0\le i\le N\},
\qquad
B_N=\{8\cdot2^i+1:0\le i\le N\}.
\]

In the first component 11+1=4*3; thereafter every parent has successor
twice its preceding vertex. The second component also uses only
multiplier-two edges and ends at the smooth terminal label 9, with
9+1=2*5. The other leaf is 3, with 3+1=4. All labels are distinct odd
integers at least 3, none equals 5, and the two component label sets
are disjoint. This is block-label uniqueness, not ordinary-prime supply.
In particular the leaf 9 is composite, as are many internal labels.

There are exactly two leaves and exactly one **displayed block-edge
multiplier** different from 2. Write this as `K_block=1`; it is not the
actual-prime-forest count `K` defined using maximal 2- and 5-adic smooth
multipliers. For example, for `N>=4` the second component contains the
edge `129 -> 65`. Its block identity is `129+1=2*65`, while the maximal
smooth factor of 130 is 10 because the composite child block 65 already
contains a factor 5. Thus the block-edge coefficient 2 cannot be
substituted for `smoothMultiplier 129`. This clarification corrects the
phase8 wording; the actual-forest Lean theorems and the displayed
telescoping products are unchanged. The original phase8 text is retained
in `PRIOR_PHASE8_UNIFORM_SMOOTH_TAIL.md` for provenance.

Direct finite telescoping gives

\[
F(A_N)=\frac{16\cdot2^N}{10\cdot2^N+1},\qquad
F(B_N)=\frac{10\cdot2^N}{8\cdot2^N+1},
\]

and hence

\[
F(A_N\cup B_N)
=\frac{160\cdot4^N}{80\cdot4^N+18\cdot2^N+1}<2,
\]

\[
2-F(A_N\cup B_N)
=\frac{36\cdot2^N+2}{80\cdot4^N+18\cdot2^N+1}
\longrightarrow0.
\tag{18}
\]

All the local ingredients of the new uniform-tail argument hold in
this weakened model. Equation (18) is only a warning against inferring
irrationality or a positive rational gap from uniform tails. It is not
a counterexample to the bounded-complexity theorem for actual prime
supports, to the original exact balance, or to H2.

## 7. Formal status and files

| File | Verified content |
|---|---|
| `SmoothLeafTail.lean` | Lower-prefix leaves, boundary-leaf injection, finite actual-leaf split |
| `SmoothGridTail.lean` | Finite geometric tail, double-grid estimate, capped rectangle bound |
| `ActualSmoothTail.lean` | Actual smooth leaf pairs, their injectivity, uniform reciprocal and abundance tails |
| `GrahamPenaltyTail.lean` | All-child local upper bound, unique-supply aggregation, equality with the existing multiplier defect, actual high-child tail |
| `SmoothTailModulus.lean` | Finite polynomial-power induction and the explicit 2^(2n+8) modulus |

All five files compile with Lean 4.33.1 and mathlib
0df444a360eaa60ab8c11dca51a86af692955474. Their 22 printed axiom reports
use only propext, Classical.choice, and Quot.sound. They add no axiom,
admitted proof, unproved smooth-leaf representation, or externally
supplied tail estimate.

The conceptual chain cover and complete smooth-tail bounds are inherited
from `global_graham.md`, Sections 3-4. `ForestReciprocalTail.lean` and
`ExactProductTail.lean` in the parent package supply the earlier finite
weight and abundance-product lemmas. The new numerical source corollary
(13) and the weakened-model discussion (18) are paper deductions in
this note. No assertion of a new bound on L, K, a, or e is made.
