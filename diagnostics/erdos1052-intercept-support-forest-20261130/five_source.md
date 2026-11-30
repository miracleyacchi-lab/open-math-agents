# The complete five source: leaf classification and divisor packets

2026-11-30. Phase 3 of the one-solution investigation.

## Scope

The source in this note is the **entire** integer \(5^e+1\), not a chosen
prime factor or a selected chain. Stop at the primes 2 and 5, and expand
every other prime occurrence \(p\) by factoring \(p+1\). A closure is
called collision-free when every ordinary prime is visited at most once,
including multiplicity in the original source and in every successor.
Its roots and terminal leaves are counted by \(r_5\) and \(L_5\).

The original H2 retains \(e\ge41\), \(8\nmid e\), and all its other
hypotheses. Some results below hold under weaker hypotheses, explicitly
stated. No exponent is held fixed in the theorems.

The exact conclusions are:

\[
\boxed{8\nmid e\quad\Longrightarrow\quad
 L_5=1\ \Longleftrightarrow\ e\in\{1,2,4\}}
\tag{1}
\]

for collision-free complete five sources, and, writing
\(e=2^s v\), \(s\in\{0,1,2\}\), \(v\) odd,

\[
\boxed{L_5\ge r_5\ge\tau(v).}\tag{2}
\]

Consequently every original H2 solution has \(L_5\ge2\). Together with
the complete binary-source two-leaf theorem from Phase 2, it has

\[
\boxed{L_2+L_5\ge3+\tau(v)\ge5.}\tag{3}
\]

The case \(L_5=2\) is reduced below to an explicit prime quotient with an
unbranched complete component. We do **not** prove that this case is
impossible for every exponent, nor claim \(L_5\ge3\) for all H2 solutions.
The lower bound of five total leaves was already obtained by the earlier
leaf-bound research; (3) gives a direct source-wise explanation and a
divisor-count refinement.

## 1. Source multiplicities and the three forced components

For \(e\ge1\),

\[
v_2(5^e+1)=1,\qquad v_5(5^e+1)=0.
\]

The source has at least one ordinary prime. In a collision-free closure
its ordinary part is squarefree, all these primes are distinct roots, and
each root contributes at least one leaf.

Write \(b=2^s\in\{1,2,4\}\), \(e=bv\) with \(v\) odd. Odd-power
factorization gives \(5^b+1\mid5^e+1\), so the following whole components
are forced:

| Exponent class | Base source | Complete forced component | Leaf | Total \(v_2(p+1)\) | Total \(v_5(p+1)\) |
|---|---|---|---|---:|---:|
| \(e\) odd | \(5+1=2\cdot3\) | \(3\) | \(3\) | 2 | 0 |
| \(e\equiv2\pmod4\) | \(5^2+1=2\cdot13\) | \(13\to7\) | \(7\) | 4 | 0 |
| \(e\equiv4\pmod8\) | \(5^4+1=2\cdot313\) | \(313\to157\to79\) | \(79\) | 6 | 1 |

The factorizations are

\[
3+1=2^2,\quad13+1=2\cdot7,\quad7+1=2^3,
\]

\[
313+1=2\cdot157,\quad157+1=2\cdot79,\quad
79+1=2^4\cdot5.
\]

If an extra source packet repeats any vertex of the displayed component,
that is a collision, not a second component whose leaf may be identified
with the first one. This distinction is essential to every counting
argument below.

## 2. Exact one-leaf classification

Let

\[
Q=\frac{5^{bv}+1}{5^b+1}.
\]

For \(v>1\), \(Q>1\). It is odd, because both numerator and denominator
have 2-adic valuation one, and is not divisible by 5. Thus it has an
ordinary prime factor. If that factor also divides the base source, the
full source is not squarefree and there is no collision-free closure.
Otherwise it is an additional ordinary root. In a collision-free source
its descendant component is disjoint from the forced base component.
Hence \(r_5\ge2\) and \(L_5\ge2\).

For \(v=1\), the three components in Section 1 are the complete closures,
and each has exactly one leaf. This proves (1), without a bound on the
length, size, or five-adic cost of other components.

Since \(e\ge41\) and \(b\le4\) imply \(v>1\), it proves the asserted
H2 consequence in all three exponent classes simultaneously.

## 3. Every divisor of the odd exponent supplies a separate packet

The cyclotomic factorization for \(B=5^b\) and odd \(v\) is

\[
B^v+1=\prod_{d\mid v}\Phi_{2d}(B).\tag{4}
\]

The \(d=1\) factor is \(B+1=2q_s\), where
\(q_0=3,q_1=13,q_2=313\). For every \(d>1\) dividing \(v\),
\(N_d=\Phi_{2d}(B)\) is an odd integer greater than 1, and \(5\nmid N_d\).

Here are proofs of these facts, so no primitive-divisor theorem is needed.
Cyclotomic integrality gives \(N_d\in\mathbb Z\). Its primitive complex
roots \(\zeta\) occur in conjugate pairs; each
\(|B-\zeta|\ge B-1\ge4\). Therefore
\(N_d=\prod_{\zeta}(B-\zeta)>1\). Equivalently, positivity follows by
pairing conjugates. By Möbius inversion,

\[
N_d=\prod_{c\mid d}(B^c+1)^{\mu(d/c)}.
\]

All \(c\) are odd and \(B\equiv1\pmod4\), so
\(v_2(B^c+1)=1\). Since \(\sum_{c\mid d}\mu(d/c)=0\) for \(d>1\),
we have \(v_2(N_d)=0\). Every factor \(B^c+1\) has 5-adic valuation
zero, hence so does \(N_d\).

Every one of the \(\tau(v)\) packets in (4) therefore has an ordinary
prime factor. Their values are **not claimed to be pairwise coprime for
general \(v\)**. Instead, in a collision-free complete source any common
ordinary factor would occur twice in (4), which is forbidden. Thus their
ordinary roots are distinct. A second overlap in their descendant
components is likewise forbidden by unique ordinary supply. This proves
(2).

The simpler factor-chain argument gives
\(r_5\ge1+\Omega(v)\). Indeed a chain of divisors obtained by inserting
one prime factor at a time gives \(1+\Omega(v)\) strict odd quotients,
each carrying a new ordinary root. The divisor-packet statement (2) is at
least as strong because \(\tau(v)\ge1+\Omega(v)\).

### Explicit leaf thresholds

The following table states certified thresholds, not an assertion that
the lower bound is attained for every exponent in a row.

| Odd part \(v\) of \(e\) | Certified conclusion for the full five source |
|---|---|
| \(v=1\) | Exactly \(L_5=1\), at \(e=1,2,4\) |
| \(v\) prime | \(r_5\ge2\), hence \(L_5\ge2\) |
| \(v\) composite | \(r_5\ge3\), hence \(L_5\ge3\) |
| \(\tau(v)\ge4\) | \(r_5\ge4\), hence \(L_5\ge4\) |
| \(v=p^k\), \(p\) odd prime | \(r_5,L_5\ge k+1\) |
| \(v\) has \(k\) distinct prime factors | \(r_5,L_5\ge2^k\) |

For original H2, the first row is unavailable. Composite \(v\) already
gives \(L_2+L_5\ge6\); the potentially two-leaf five source lies only in
the prime-\(v\) row. The exact minimum has not been determined for every
exponent, and some exponents have no collision-free closure at all.

## 4. What exactly remains if there are two leaves

Suppose \(v>1\), the closure is collision-free, and \(L_5=2\). By (2),
\(\tau(v)\le2\), so \(v=p\) is an odd prime. There are exactly two
roots and no branching: for a finite forest,

\[
L_5-r_5=\sum_{x:\,\deg^+(x)\ge2}(\deg^+(x)-1).
\]

Thus

\[
5^{bp}+1=2q_s Q,\qquad
Q=\Phi_{2p}(5^b)\text{ is prime},\quad Q\ne q_s.\tag{5}
\]

The base component is the one in Section 1, and the full component of
\(Q\) is a single chain, disjoint from that component. Conversely, (5)
plus such a disjoint, collision-free unary closure gives exactly two
leaves. This is an exact structural characterization, not an explicit
classification of all the exponents satisfying it.

The first top-down step is uniform:

\[
Q\equiv1\pmod4,\qquad Q\equiv1\pmod5,
\]

because \(Q=B^{p-1}-B^{p-2}+\cdots-B+1\), with \(B=5^b\equiv1\pmod4\)
and \(B\equiv0\pmod5\). Hence

\[
v_2(Q+1)=1,\quad v_5(Q+1)=0,
\quad Q+1=2Q_1,
\]

and the unary hypothesis forces \(Q_1\) itself to be an ordinary prime.
An ordinary part that is composite forces either an additional branch or
a repeated prime; it cannot be replaced by one chosen factor.

No uniform contradiction has been established for the entire family (5).
The two-leaf binary-source proof depends on two specific Aurifeuillean
halves. Those same identities do not apply to the unrestricted
\(\Phi_{2p}(5^b)\) quotient, so the binary proof cannot simply be
transferred to this step.

Two small controls illustrate distinct failure modes, without being used
as a list of exponent exclusions:

- \(5^3+1=2\cdot3^2\cdot7\) already fails source squarefreeness.
- \(5^6+1=2\cdot13\cdot601\) is squarefree, but
  \(601+1=2\cdot7\cdot43\) supplies 7 a second time, since \(13+1=2\cdot7\).

### Checking the relevant base-five Aurifeuillean identity

The familiar base-five identity is

\[
\Phi_5(x)=(x^2+3x+1)^2-5x(x+1)^2.
\tag{A}
\]

For \(x=5^{2j+1}=5u^2\), it is a difference of integer squares and
splits \(\Phi_5(x)\), a packet of \(x^5-1\), into
\(x^2+3x+1\pm5u(x+1)\). This identity is stated explicitly in Brent,
*Computing Aurifeuillian Factors*, Section 1, equation (6):
<https://maths-people.anu.edu.au/brent/pd/rpb127.pdf>.

For an odd exponent \(e\) divisible by 5, the relevant plus-source packet
is instead \(\Phi_{10}(x)\), where \(x=5^{e/5}\). Substituting \(-x\)
in (A) gives the exact identity

\[
\Phi_{10}(x)=(x^2-3x+1)^2+5x(x-1)^2.
\tag{B}
\]

When \(x=5u^2\), this is a sum of two integer squares. It does not yield
two nontrivial integer factor packets. For example,
\(\Phi_{10}(5)=521=11^2+20^2\) is prime, whereas
\(\Phi_5(5)=781=11\cdot71\). Therefore the base-five difference-of-squares
splitting cannot be used to strengthen the plus-source root count by
changing its sign. This verifies the common proposed transfer; it is not
a claim to have exhausted all possible identities or all possible source
factorizations. No additional universal packet count is obtained here.

## 5. Consequences inside one exact balance

For the unchanged identity

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\]

ordinary-prime valuations imply that the complete source forests
\(D_2,D_5\) are disjoint and partition \(P\). Put

\[
H=\sum_{p\in D_2}v_2(p+1),\qquad
Y=\sum_{p\in D_5}v_2(p+1).
\]

Then \(a=H+Y\). If \(y_s\) denotes 2, 4, or 6 from the table, each
additional source component requires at least one further vertex, so

\[
Y\ge y_s+r_5-1\ge y_s+\tau(v)-1.\tag{6}
\]

For original H2, Phase 2 gives \(L_2\ge3\), and hence \(H\ge3\).
In addition to (3), this proves

\[
a\ge y_s+\tau(v)+2,\qquad
r_2+r_5\ge r_2+\tau(v),\qquad
r_2+r_5\le L_2+L_5\le |P|\le a.\tag{7}
\]

These are inequalities for a single complete solution. They do not compare
different solutions and do not omit the unused factors of either source.
They restrict the multiplicative complexity of \(e\), but do not bound
its large prime factors: if \(v\) is prime, \(\tau(v)=2\) independently
of its size. They therefore do not establish the desired absolute bound
on \(a\).

## Verification and provenance

`five_source_check.py` checks the three entire base closures, the two
different collision mechanisms, the two Aurifeuillean identities
coefficientwise, the factor packets for all odd
\(v\le65\) and \(b\in\{1,2,4\}\), and exact root/leaf identities on
the known balances at \((a,e)=(2,1),(6,1),(18,4)\). The finite controls
are not substituted for the universal arguments above. The script uses
only Python's standard library and performs no probable-prime tests.

The total five-leaf lower bound and earlier source-root estimates are in
`research_resolution/recovered_tail_archives/erdos1052_leaf_bound_research/erdos1052_leaf_bound_proof.md`.
The two-leaf binary classification is in
`research_internal_next/source_arithmetic.md`. The statement here for the
five-side divisor packets uses elementary cyclotomic factorization instead
of invoking the Bang–Zsigmondy input used by the older combined source
count.

**Formal status update.** `ExactFiveForest.lean` now constructs the actual
five-source forest from `ExactData`, proves that \(L_5\le1\) forces
\(e\in\{1,2,4\}\), proves \(L_5\ge2\) for \(e\ge5\), \(8\nmid e\),
and proves the two source forests disjoint. It combines the binary bound
with this result to prove at least five actual leaves. The final
`UnitaryNormalization.lean` bridge derives the exact data from the literal
upstream `Erdos1052.IsUnitaryPerfect n` definition and exports the same
three-, two-, and five-leaf consequences directly for the original n.
The stronger cyclotomic \(\tau(v)\) refinement, the full source-only
converse at the three small exponents, and the detailed two-leaf quotient
description in this note remain paper proofs with exact computational
controls; they are not all claimed as Lean theorems.
