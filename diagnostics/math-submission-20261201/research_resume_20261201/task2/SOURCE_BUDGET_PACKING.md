# Two-source valuation budgets and distinct smooth-leaf costs

Date: 2026-12-01. Research theorem; no claim of a complete proof of original H2.

## 1. Definitions and scope

Assume positive integers `a,e`, with `e` odd, and a finite set `P` of distinct
odd primes other than 5 satisfying the unchanged exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]

Put `u_p=v_2(p+1)`, `v_p=v_5(p+1)`,
`M_p=2^{u_p}5^{v_p}`. The ordinary children `C(p)` are the prime factors of
`p+1` other than 2 and 5. Balance (E) implies that these factors have
multiplicity one, belong to P, and have at most one supplier among the two
sources and all ordinary parents. Thus

\[
p+1=M_p\prod_{q\in C(p)}q.
\]

Write `N=|P|`, `L=#{p:C(p)=empty}`, `I=N-L`, and
`K=#{p:C(p) nonempty and M_p != 2}`. In particular, a leaf with multiplier
different from 2 is not counted in K; a branch with multiplier 2 is not counted
in K. Put `t=v_5(2^a+1)` and `S=a+e-t`.

This note uses the actual source exponents and ordinary prime forest.
It does not use the different off-ray quantity also called K in the older
mixed-ray note.

## 2. Exact budgets and the mod-3 obstruction

Taking 2- and 5-adic valuations in (E) gives

\[
\sum_{p\in P}u_p=a,\qquad
\sum_{p\in P}v_p=e-t,\qquad
\sum_{p\in P}(u_p+v_p)=S.\tag{1}
\]

Here `v_2(5^e+1)=1`, because `5^e+1=2 mod 4`, and `2^a+1` is odd.

Since e is odd, 3 divides the 5-source. The right side of (E) contains an
ordinary prime at most once, so 3 belongs to P, its source valuation is exactly
one, and no other source or parent can supply 3. Consequently:

* 3 is a root and a leaf, with `(u_3,v_3)=(2,0)`;
* every `p in P` other than 3 is `1 mod 3`;
* `a` is even, since `3` does not divide `2^a+1`;
* every ordinary factor of `2^a+1` is `1 mod 3`. Reducing its factorization
  modulo 3 gives `(-1)^t=2 mod 3`, so t is odd;
* for every `p != 3`, reduction of its child factorization modulo 3 gives
  `u_p+v_p` odd.

Every internal vertex differs from 3. Its cost `u_p+v_p` is at least 1;
if `M_p != 2`, this positive odd cost is at least 3. Hence

\[
\sum_{p\text{ internal}}(u_p+v_p)\ge I+2K.\tag{2}
\]

The same parity calculation gives the useful consistency checks
`S` even, `N` odd, and `e-t` even. These assertions require e odd.

## 3. An exact finite packing function

For n>=0, let W(n) be the sum of the first n entries of the ordered multiset

\[
\underbrace{3,3,3}_{3\text{ entries}},\quad
\underbrace{5,\ldots,5}_{5\text{ entries}},\quad
\underbrace{7,\ldots,7}_{7\text{ entries}},\quad\ldots
\]

This definition is finite and explicit: choose the unique integer m>=0 such that

\[
m(m+2)\le n<(m+1)(m+3),
\quad r=n-m(m+2).
\]

Then

\[
W(n)=\frac{m(4m^2+12m+11)}3+(2m+3)r.\tag{3}
\]

The quotient in (3) is integral because it equals
`sum_{j=1}^m (2j+1)^2`. In particular, W(0)=0.

If Q is any n-element set of pairs `(u,v)` with `u>=1`, `v>=0`, and
`u+v` odd and at least 3, then

\[
\sum_{(u,v)\in Q}(u+v)\ge W(n).\tag{4}
\]

Proof: there are exactly `2j+1` such pairs of weight `2j+1`; filling the
available smaller weights first minimizes the total. An equivalent proof,
avoiding an informal greedy argument, is the finite deficit inequality

\[
\sum_Q(u+v)\ge (2m+3)n-
\sum_{j=1}^m 2(m-j+1)(2j+1)
=(2m+3)n-\frac{m(m+1)(2m+7)}3.\tag{5}
\]

For each member of Q of weight below `2m+3`, its deficit from this threshold
is bounded by the sum of all available deficits at that weight; members at or
above the threshold have nonnegative surplus. This proves (5) for every m,
and choosing m from (3) gives (4).

## 4. Main theorem

Under (E) with e odd,

\[
\boxed{\quad a+e-v_5(2^a+1)\ge I+2K+W(L)-1.\quad}\tag{6}
\]

Equivalently, for every integer m>=0,

\[
\boxed{\quad
3(S-I-2K+1)\ge
3(2m+3)L-m(m+1)(2m+7).
\quad}\tag{7}
\]

Proof: every leaf except 3 has a distinct pair `(u,v)` of odd weight at least
3. The pair `(1,2)` is absent, because its associated number is
`2*5^2-1=49`, which is not prime. Adjoin this one artificial pair to the
`L-1` actual pairs. There are now L distinct pairs satisfying (4), and their
total weight is the actual total leaf cost plus 1: the artificial weight 3
replaces the weight 2 of the leaf 3. Thus actual leaf cost is at least W(L)-1.
Add (2) and use (1).

For example, m=0 and m=1 give the completely integral corollaries

\[
S\ge I+2K+3L-1=N+2K+2L-1,\qquad
S\ge I+2K+5L-7.
\]

The bound is attained by the genuine exact balances
`(a,e,P)=(2,1,{3})` and `(6,1,{3,7,13})`.
These examples establish sharpness in small cases; they are not in the
original H2 range `e>=41` and are not used to certify any H2 candidate.

Formula (3) also gives `W(L)=(4/3)L^(3/2)+O(L)` as L grows.
The exact finite formulas (6)-(7), rather than this asymptotic notation,
are the usable certificates. In particular an unbounded leaf sequence forces
the combined source valuation cost to grow at least on this scale, with the
additional internal cost I and exception cost 2K.

## 5. Relation to branch counts and the remaining obstacle

For a forest with r roots,
`sum_{p internal} (|C(p)|-1)=L-r`. Therefore the number B of branches
satisfies `B<=L-r`; there is no lower bound B>=L-r. If branch degree is
bounded by Delta>=2, then `B>=ceil((L-r)/(Delta-1))`, and this quantity
can replace the lower bound on I in (6). Without a degree bound no such
replacement is valid.

Theorem (6) does not bound L or K independently of a and e. Their source
budgets may grow. It also does not prove bounded L implies bounded K.
Its new content is an explicit packing obstruction that simultaneously uses
the two source valuation budgets, distinct smooth leaf labels, the forced
3-source, and the original internal-exception definition of K. No logarithmic
penalty sum or reciprocal-tail estimate is needed for this obstruction.

### A root-denominator consequence for every complete prefix

Let Q be any downward-closed subset of an actual odd-e support P, with 3 in Q.
Use the same complete child sets, and let `L_Q,I_Q,K_Q` be its counts. Downward
closure is essential: a leaf of Q is then an actual leaf, rather than an
artificially truncated internal vertex. Put

\[
D_Q=\prod_{r\text{ root of }Q}r,\qquad
N_Q=\prod_{p\in Q}M_p.
\]

Ordinary factor cancellation gives `N_Q=D_Q F(Q)`, and `F(Q)<=F(P)<2`.
The packing proof applies to Q with its own total smooth cost S_Q, regardless
of whether Q has the original two sources. Since `2^u5^v>=2^(u+v)`,

\[
\boxed{\quad
D_Q>2^{I_Q+2K_Q+W(L_Q)-2}.
\quad}\tag{8}
\]

Indeed `N_Q>=2^(S_Q)>=2^(I_Q+2K_Q+W(L_Q)-1)`, while `N_Q<2D_Q`.
This connects the finite packing cost to the previously established reduced
prefix root denominator. It is a necessary lower bound on D_Q, not an upper
bound: unbounded leaf counts are still allowed to make that denominator grow.

## 6. Verification status and provenance

The argument above is an elementary proof from (E), with all finite packing
steps supplied. `budget_packing_check.py` checks the closed forms, the finite
deficit identities, and the two displayed exact examples by integer arithmetic.
Those calculations audit the formulas; they do not replace the general proof.

No Lean kernel check is claimed for this note. Its declarations have not been
added to an existing verified-source count. Older restored research source:
`../source/LEDGER_PENDING.md` (M22-M24) and
`../source/erdos1052_mixed_ray_proof.md`.

**Provenance update, 2026-12-01:** the restored full ledger
`../source/ERDOS1052_SHARED_LEDGER_20261201.md` has now been read, including
M03 and M25-M26. M03 already proves a leaf packing estimate of order L^(3/2)
for the weight `h+2t`; neither the growth exponent 3/2 nor the corresponding
2/3 inversion is new here. The extra statement in (6)-(7) uses the different
weight `u+v` and its exact combined budget `a+e-v_5(2^a+1)`, the odd-e parity
restriction, the original internal exception count contributing `I+2K`, and
the excluded label 49 to obtain the finite shift `W(L)-1`. M25-M26 address
periodic residue labels and representative-exponent restrictions, and are not
being reproved or superseded by this note.
