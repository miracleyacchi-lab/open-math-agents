# What the local compression route does and does not prove

2026-11-30. This is an audit of the proposed proof route, not an
impossibility theorem for elementary number theory and not a proof or
disproof of the original H2.

## 1. The quantified statement under investigation

For one exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\tag{E}
\]

the ordinary support consists of distinct primes different from 2 and 5.
Let \(D_2\) be the entire descendant forest of all ordinary factors of
\(2^a+1\), and let \(L_2\) be its number of terminal leaves. Put

\[
h_p=v_2(p+1),\quad t_p=v_5(p+1),\qquad
W_2=\sum_{p\in D_2}(h_p+2t_p).
\]

The previous source-budget argument proves, for \(a\ge24\),

\[
\frac a2<W_2\le a.
\tag{1}
\]

The elementary distinct smooth-leaf count gives
\(L_2=O(a^{2/3})\). Therefore an absolute-constant estimate

\[
W_2\le C(L_2+1)a^\theta,\qquad \theta<\frac13
\tag{2}
\]

would imply an absolute upper bound on \(a\). The choice \(\theta=1/4\)
is sufficient, not intrinsically singled out by the arithmetic. The
strict threshold follows by comparing the powers \(1\) and
\(2/3+\theta\). At \(\theta=1/3\), this comparison gives no bound.

The previous proved implications are in budget_route.md and
ConditionalCompression.lean, under
diagnostics/erdos1052-single-solution-design-20261130 in parent commit
082df12d6fe3fd5da4499e059466fda963c3548e.
No result in this note changes the original exponent hypotheses.

## 2. Targets I and II are sufficient, not logically necessary

The suggested route asks, with the same absolute scale \(B=C_0a^\theta\),
for

1. every individual cost \(h_p+2t_p\) to be at most \(B\);
2. every maximal chain of unary vertices to have total cost at most \(B\).

These estimates do imply (2). If a forest has \(r\) roots, \(L_2\) leaves,
and \(b\) branching vertices, then \(b\le L_2-r\). Separate the leaves
and branching vertices, and partition the remaining unary vertices into
maximal chains. There are at most \(L_2+b\le2L_2-r\) such chains and at
most \(L_2+b\) separated vertices. The two targets thus give

\[
W_2\le 4C_0L_2a^\theta.
\tag{3}
\]

This does not make them necessary. The aggregate estimate (2) can allow
one chain to use a fraction of the whole \(L_2\)-dependent budget.
An estimate which controls how many heavy chains occur, or assigns their
costs to distinct branches, need not give the same bound to every chain.
Failure to prove I and II is not a disproof of (2).

## 3. What the previously checked half-exponent bound actually says

The theorem in research_previous/DescendantValuationBound.lean is

\[
r\mid2^a+1,\quad p\text{ is an odd successor descendant of }r,\quad a\ge4
\quad\Longrightarrow\quad
2v_2(p+1)\le a.
\tag{4}
\]

It applies even to odd integer paths which are not prime paths. The
proof retains

\[
r+D=A(p+1),\qquad 1\le A\le D<2A,
\tag{5}
\]

and the fact that a nontrivial path has even \(A\). There is a related
five-source theorem \(2v_5(p+1)<e\).

Equation (4) is an **individual** two-adic bound. It is not a theorem
that the sum \(H_\gamma=\sum_{p\in\gamma}h_p\) on a path is at most
\(a/2+O(1)\). It also does not by itself bound the mixed quantity
\(h_p+2t_p\) on a binary-source descendant by \(a/2\).
These distinctions are material to the proposed compression.

## 4. An infinite countermodel to the weaker algebraic inference

Here is a precise obstruction for the abstraction which keeps the full
integer source identity, one affine successor path, parity, exclusion
of factors 5 along that path, and the linear source budget, but drops
prime factorization and complete expansion of the companion packet.

For every positive \(k\) divisible by 4 set

\[
a=3k,\quad x=2^k,\quad g=x^2-x+1,\qquad
q_j=\frac{x^2-x}{2^j}+1\quad(0\le j\le k-1).
\tag{6}
\]

The following statements are identities or elementary divisibility facts
for every such \(k\):

\[
2^a+1=(x+1)g,\qquad g=q_0,
\tag{7}
\]

\[
q_j+1=2q_{j+1}\quad(0\le j<k-1),\qquad
q_{k-1}+1=2^{k+1}.
\tag{8}
\]

Every \(q_j\) is odd, greater than 1, and the sequence strictly decreases.
Since \(4\mid k\), \(x\equiv1\pmod5\), so all \(q_j\equiv1\pmod5\).
Thus no \(q_j\) is divisible by 5 and all displayed successors have
five-adic valuation zero.

Every preterminal cost is exactly 1 and the terminal cost is exactly
\(k+1\). Consequently

\[
\max_j v_2(q_j+1)=k+1=\frac a3+1,\qquad
\sum_{j=0}^{k-1}v_2(q_j+1)=2k=\frac{2a}{3}\le a.
\tag{9}
\]

The individual half-exponent bound is respected, since
\(k+1\le3k/2\) for \(k\ge4\). The cumulative cost exceeds
\(a/2+C\) for every fixed \(C\) once \(k\) is sufficiently large.
The path data in (5) are exactly

\[
A=2^{k-1},\quad D=2^k-1=2A-1,\quad
g+D=A(q_{k-1}+1).
\tag{10}
\]

The full-source path equation of the earlier design is also retained:

\[
g=2^{2k}-(2^k-1),\qquad
\frac{(x+1)(2^k-1)+1}{2^{2k}}=1.
\tag{11}
\]

In particular, the auxiliary integer \(J_\gamma\) from that equation
equals 1 throughout this family. Integrality and positivity of
\(J_\gamma\) do not themselves impose a sublinear path cost.

The maximal unary chain in the convention of Section 2 excludes the
terminal leaf. It consists of \(q_0,\ldots,q_{k-2}\), has \(k-1\)
vertices, and has cost \(k-1\). The value \(2k\) in (9) is the cost
of the entire root-to-leaf path, including its heavy endpoint.

For every fixed \(C_0\) and \(\theta<1\),
\((k+1)/(3k)^\theta\) and \((k-1)/(3k)^\theta\) grow without bound.
Thus targets I and II, respectively, do not follow from the weaker
assumptions just listed. The full-path value \(2k\) separately disproves
a cumulative \(a/2+O(1)\) bound in that abstraction.

**The scope of the countermodel is essential.** The \(q_j\) are not all
claimed prime, and the other packet \(x+1\) has not been expanded as a
complete ordinary-prime component. For \(k=4\), the actual integer path is

\[
241\longrightarrow121\longrightarrow61\longrightarrow31,
\qquad x+1=17.
\]

The vertex 121 is composite, and \(17+1=2\cdot3^2\). Thus the complete
prime-source conditions reject this example. It is not a counterexample
to the new two-leaf classification, to a complete-prime compression
theorem, or to H2. The single path's endpoint count is not the leaf
count of a complete source forest.

The accompanying compression_limits_check.py performs exact controls on
(6)--(11) and on the \(k=4\) failures. The universal proof is the
displayed algebra, not extrapolation from those finite controls.

## 5. What can rigorously be concluded about the proposed barrier

The conclusions have three different scopes.

**Established:** the affine odd-path/source-divisibility abstraction
cannot give any sublinear version of targets I and II. The infinite
family above proves non-implication for that specified abstraction.
For an individual two-adic valuation, the existing theorem remains
linear in \(a\). This note does not prove that its coefficient \(1/2\)
is asymptotically optimal under full prime-source assumptions.

**Established:** complete source factorization gives additional
information that the abstraction discards. The integrated two-leaf
classification is an example: it uses both Aurifeuillean packets,
their complete ordinary factors, prime squarefreeness, and unique supply.
Its bounded-depth forks exclude a source forest with at most two leaves
outside four small exponents. Its hypotheses do not automatically
propagate to a descendant, as the earlier exact \(a=22\) audit shows.

**Not established:** that no elementary or purely arithmetic mechanism
can prove (2) from all the actual source conditions. “All elementary
mechanisms” is not a specified mathematical class in this problem, and
no independence or impossibility theorem has been proved. Nor has a
reduction from (2) to a known unresolved Cunningham or exponential
Diophantine conjecture been proved. A resemblance to those problems is
not such a reduction.

Thus neither of the categorical claims “the quarter-power estimate has
been justified” or “full source arithmetic can never beat \(a/2\)” is
warranted. The defensible decision is to retire I and II as presumed
available local lemmas. They may be retained only as unproved research
targets, and the quarter-power estimate only as a conditional criterion.

There is also a useful logical check. If absolute boundedness \(a\le A\)
for all H2 solutions were proved by some other route, \(W_2\le a\) would
immediately imply both targets with \(C_0=A^{3/4}\), because a vertex
or subpath costs at most \(W_2\). Consequently a proof that the targets
are false on actual H2 solutions would itself have strong implications;
it cannot be inferred from current lack of a proof or from a relaxed
integer-path family.

## 6. Which information a successful replacement must retain

For a heavy path, the companion source product and off-path children
must remain actual factors with completely disjoint descendant support.
Their prime-factorization constraints are the information lost in
Section 4. Factoring an auxiliary integer such as \(D\), a deficit, or
\(J_\gamma\) does not supply a new vertex unless its divisibility into an
actual source or successor is proved.

The new five-source and Graham analysis supplies identities and global
product bounds without assuming (2). Its exact root/branch corrections
depend on prime sizes and may tend to zero; a positive uniform cost
per root or branch has not been obtained. Those results are therefore
usable unconditional assets, but not a hidden proof of compression.

References within this research lineage:

- Parent commit 1240573cecc64fea7897f0b0afe40b85d368b75e:
  source_arithmetic.md, iteration_barrier.md, and defect_attack.md.
- Commit 082df12d6fe3fd5da4499e059466fda963c3548e:
  budget_route.md and the audit of PR40--49.
- research_previous/descendant_budget.md and its checked Lean proof
  for the precise scope of (4)--(5).
- This package's H2BinaryLeaves.lean, five_source.md, and
  global_graham.md for the newly completed consequences.
