# Exact source reconstruction and finite-support rigidity

2026-11-30. Research note for Erdős 1052.

**Status:** no boundedness or nonboundedness theorem is claimed. This note
identifies exact construction conditions, proves finite-support rigidity, and
quantifies why a matching exponent budget can still fail to produce a unitary
perfect number. The generic closure algorithm itself is already represented in
merged upstream PR #45166; the contribution here is its two-source
multiplicity formulation, the exact defect identity, and their use in auditing
possible constructions.

## 1. The unchanged equation

Let $a,e\ge1$, and let $P$ be a finite set of distinct odd primes other than 5.
The required equation is

$$
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
$$

Write $S=(2^a+1)(5^e+1)$, and call primes other than 2 and 5 ordinary.
The original H2 also retains $e\ge41$, $8\nmid e$, and its stated residue and
divisibility restrictions. No example below is presented as a solution of H2.

## 2. Unique normal coordinates for a positive rational number

For an odd prime $p$, write

$$
f_p=\frac{p+1}{p}.
$$

The positive rational numbers $2$, $5$, and $f_p$ for all ordinary primes $p$
are multiplicatively independent. More precisely, if finitely supported
integers $u,v,z_p$ satisfy

$$
2^u5^v\prod_{p\ne2,5}f_p^{z_p}=1,
$$

then all the exponents vanish.

**Proof.** If any $z_p$ is nonzero, let $q$ be the largest such ordinary prime.
For every odd prime $p\le q$, the prime $q$ does not divide $p+1$: otherwise,
because $p+1$ is even and $q$ is odd, $2q\mid p+1$, contradicting
$p+1\le q+1<2q$. It also does not divide $p$ for $p<q$.
Taking the $q$-adic valuation of the displayed identity therefore gives
$-z_q=0$, a contradiction. Only $2^u5^v=1$ remains, so $u=v=0$.

These generators also span all positive rationals. Each ordinary prime $p$
satisfies $p=(p+1)/f_p$, and every ordinary prime factor of $p+1$ is less
than $p$. Strong induction on $p$, followed by ordinary prime factorization,
therefore gives a finite expression in these generators. No infinite
product, limiting valuation, or unproved prime-distribution statement is used.

Thus they form a multiplicative free basis of the positive rational numbers.
This elementary normal-form observation is not claimed to be new in the
literature.

## 3. Canonical expansion, including multiplicities

Given a positive integer $N$, factor it into primes. Keep factors 2 and 5.
Replace every occurrence of an ordinary prime $p$ by the prime factors of
$p+1$, keeping their multiplicities, and repeat.

This process terminates: an ordinary child of an ordinary prime $p$ is
strictly smaller than $p$. Let

- $A(N)$ be the total exponent of 2 when the expansion terminates;
- $B(N)$ be the total exponent of 5;
- $m_N(p)$ be the total number of visits to ordinary prime $p$, including
  its occurrences in the original factorization.

These quantities are independent of processing order. This follows either
by strong recursion on the starting prime or by the normal-form uniqueness
proved above. If $\psi(N)=2^{A(N)}5^{B(N)}$, then $\psi$ is multiplicative and

$$
\psi(2)=2,\qquad \psi(5)=5,\qquad
\psi(p)=\psi(p+1)\quad(p\ne2,5\text{ prime}).
$$

Each replacement multiplies the current number by $f_p$. Therefore

$$
\boxed{
N\prod_{p\ne2,5}f_p^{m_N(p)}
=2^{A(N)}5^{B(N)}.
} \tag{1}
$$

Equivalently, for every ordinary prime $q$,

$$
m_N(q)=v_q(N)+
\sum_{p>q}m_N(p)v_q(p+1). \tag{2}
$$

Equation (2) is triangular: larger ordinary primes determine smaller ones.
It is the explicit prime-valuation form of the same unique reconstruction.

### Exact equivalence to the desired balance

Apply this construction to $S=(2^a+1)(5^e+1)$. There exists a finite ordinary
prime set $P$ satisfying (E) **if and only if**

$$
\boxed{
A(S)=a+1,\qquad B(S)=e,\qquad
m_S(p)\in\{0,1\}\text{ for every ordinary prime }p.
} \tag{3}
$$

When these conditions hold, the set is uniquely determined:

$$
P=\{p:m_S(p)=1\}.
$$

**Necessity.** Divide (E) by $\prod_{p\in P}p$ and compare its expression

$$
S=2^{a+1}5^e\prod_{p\in P}f_p^{-1}
$$

with (1). Uniqueness of the finite normal coordinates gives all three
conditions in (3), as well as the equality of supports.

**Sufficiency.** If (3) holds, substitute the indicator values $m_S(p)=1_P(p)$
into (1) and multiply by $\prod_{p\in P}p$. This is exactly (E).

This is an exact finite decision criterion for each specified pair $(a,e)$.
Its execution requires complete integer factorizations. Termination does
not imply a practical running time for very large exponents, and a finite
run does not decide boundedness of the whole family.

### Relation to existing work

[PR #45166](https://github.com/lefttosolve2/open-math-agents/pull/45166),
head 866a4427504122c8c5f6f606e91368654277161a, is merged. Its theorem
canonical already proves that a single binary seed and fixed denominator
determine the eligible prime tail after at most $a$ rounds. Its proof uses
the bound $(p-1)2^t\le2^a$ for an unreached prime after $t$ rounds.
Its two remaining finiteness statements remain hypotheses.

The current note does not claim priority for canonical closure. It makes
the two-source visit multiplicities and the exact if-and-only-if criterion
explicit, so a candidate construction can be checked against the full
balance rather than merely against two exponent totals.

## 4. Exact defect caused by repeated ordinary primes

For the canonical expansion of $S$, put

$$
P_*=\{p:m_S(p)>0\},\qquad
n_*=2^a5^e\prod_{p\in P_*}p.
$$

The unitary divisor sum is denoted by $\sigma^*$. Applying (1) to the
squarefree ordinary support gives the identity

$$
\boxed{
\frac{\sigma^*(n_*)}{n_*}
=
2^{A(S)-a}5^{B(S)-e}
\prod_{p\in P_*}
\left(\frac p{p+1}\right)^{m_S(p)-1}.
} \tag{4}
$$

In particular, even if both exponent budgets match perfectly,
$A(S)=a+1$ and $B(S)=e$, one has

$$
\boxed{
\frac{\sigma^*(n_*)}{2n_*}
=
\prod_{p\in P_*}
\left(\frac p{p+1}\right)^{m_S(p)-1}.
} \tag{5}
$$

Every repeated ordinary prime makes the right side strictly less than one.
Thus a budget-matching candidate with any collision is strictly unitary
deficient, not unitary perfect. If a repeated prime is $q$, then

$$
\frac{\sigma^*(n_*)}{2n_*}\le\frac q{q+1}.
$$

Adding arbitrary extra primes to repair the defect cannot satisfy (E):
the normal-form uniqueness says that the ordinary exponents in (E) would
have to equal the already determined $m_S(p)$. An extra disconnected finite
component cannot avoid that constraint.

The deficit can be small when repeated primes are large. Consequently,
numerical closeness of the abundancy index to 2 is not a certificate of
an exact solution or of a construction of infinitely many solutions.

### A small explicit counterexample to the budget-only criterion

Take $a=10,e=2$. Then

$$
2^{10}+1=5^2\cdot41,\qquad 41+1=2\cdot3\cdot7,
$$
$$
5^2+1=2\cdot13,\qquad 13+1=2\cdot7,
$$
$$
3+1=2^2,\qquad7+1=2^3.
$$

The two total stopping exponents are exactly

$$
A(S)=11=a+1,\qquad B(S)=2=e.
$$

But 7 is visited twice, once under 41 and once under 13. All other
ordinary visits occur once. For

$$
n_*=2^{10}5^2\cdot3\cdot7\cdot13\cdot41
$$

formula (5) gives

$$
\frac{\sigma^*(n_*)}{n_*}
=2\cdot\frac78=\frac74.
$$

This pair does not satisfy H2, nor is it a new unitary perfect number.
It demonstrates that the no-collision condition is logically independent
of exact matching of the two stopping budgets.

The pair $a=14,e=4$ provides another example: the budgets are 15 and 4,
but the prime 3 is visited twice, giving unitary abundancy $3/2$.

## 5. Finite changes cannot preserve an odd-prime abundance product

For finite sets $U,V$ of odd primes, define

$$
F(U)=\prod_{p\in U}f_p.
$$

Then

$$
\boxed{F(U)=F(V)\Longrightarrow U=V.} \tag{6}
$$

The largest prime in the symmetric difference proves this directly;
equivalently it is a special case of the normal-form independence, with
5 included among the odd-prime generators.

The stronger normal-form statement permits ordinary-prime multisets and
signed exponents. The standalone Lean file Rigidity.lean proves the
finite-set assertion (6) as an integer cross-product identity. Its compiler
run exited 0 under Lean 4.33.1 and pinned Mathlib
0df444a360eaa60ab8c11dca51a86af692955474. All five printed axiom checks contain
only propext, Classical.choice, and Quot.sound. The signed-exponent basis
statement and the full recursive reconstruction criterion remain
mathematical proofs, rather than claims about that Lean file.

If the two source exponents $a,e$ are fixed, their required abundance
target is fixed. Thus (6) also proves uniqueness of the ordinary support
directly from (E), without first constructing the source forest.

There is an infinite-support extension relevant to limit arguments. Suppose
two sets $U,V$ of odd primes have finite positive abundance products and
their symmetric difference is finite. If $F(U)=F(V)$, factor out their
common product to obtain

$$
F(U\setminus V)=F(V\setminus U).
$$

Both sets here are finite, so (6) makes them equal; being disjoint, they
are both empty. Thus $U=V$.

The finiteness of the symmetric difference is essential. When infinitely
many primes differ, there need not be a largest differing prime, and the
argument does not apply. Also, one cannot pass rational prime valuations
through an arbitrary real-convergent infinite product. These facts leave
the genuinely different multiple-ray limits unresolved.

### 5.1 Source divisibility forces support inclusion

The same finite descending structure gives a formal bridge for actual
solutions with different sources. Suppose finite ordinary prime sets $P,Q$
satisfy

$$
U\prod_{p\in P}(p+1)=2^A5^B\prod_{p\in P}p,
\qquad
V\prod_{q\in Q}(q+1)=2^C5^D\prod_{q\in Q}q,
$$

and $U\mid V$. Then

$$
\boxed{P\subseteq Q.} \tag{7}
$$

To prove this, suppose $P\setminus Q$ is nonempty and take its largest prime
$p$. The first balance says either $p\mid U$ or $p\mid r+1$ for some $r\in P$
with $r>p$. In the first case $p\mid V$, so the second balance forces $p\in Q$.
In the second case maximality gives $r\in Q$, so its successor again forces
$p\in Q$. Both contradict the choice of $p$.

The exact flow statement and (7) are fully checked in Rigidity.lean as
source_support_flow and support_mono_of_complete_source_dvd. They do not
assume a preconstructed graph.

In particular, for two balances with the same five exponent $e$,

$$
2^a+1\mid2^b+1\quad\Longrightarrow\quad P_a\subseteq P_b.
$$

The public interface support_mono_of_seed_dvd assumes exactly the two full
balances and their ordinary-prime hypotheses. This is the connection needed
to apply a classification of neutral extensions to actual solutions.

There is a complementary mathematical obstruction in the other direction.
Keep $a$ fixed and suppose $e'=ke$ for an odd integer $k>1$. The five sources
divide, so (7) gives $P_e\subseteq P_{e'}$. Let $T=P_{e'}\setminus P_e$ and
$R=(5^{e'}+1)/(5^e+1)$, which is an odd positive integer. Cancelling the two
balances yields

$$
R\prod_{p\in T}(p+1)=5^{e'-e}\prod_{p\in T}p.
$$

The right side is odd, so $T$ must be empty. But the remaining equality
$R=5^{e'-e}$ is false for $e'>e$, since

$$
5^{e'}+1<5^{e'-e}(5^e+1).
$$

Thus a fixed-$a$ solution cannot be extended by replacing $e$ with a proper
odd multiple. This does not exclude an unbounded family in which both
exponents change or their odd parts are incomparable under divisibility.

## 6. Exact finite regression

The program rigidity_probe.py implements (1)–(3) using integer trial
division only, with no probable-prime test and no floating-point arithmetic.
For $1\le a\le24$, $1\le e\le12$, it checks all 288 pairs and verifies the
expansion identity by an independent exact product calculation.

The valid balances in this box are

| $(a,e)$ | Reconstructed $n$ |
|---|---:|
| $(2,1)$ | 60 |
| $(6,1)$ | 87360 |
| $(18,4)$ | 146361946186458562560000 |

The two budget-matching but colliding pairs are $(10,2)$ and $(14,4)$.
The file rigidity_probe_result.json records all supports and repeated
visits for these cases.

This finite computation illustrates and checks the reconstruction formula.
It is not a classification outside the specified box and does not support
an inference that the original H2 is true or false.

## 7. What an actual nonboundedness proof would have to construct

A genuine construction must produce pairs $(a_j,e_j)$ with $a_j$ unbounded,
retain the exact H2 filters, and verify **all three conditions** in (3) for
every index. An infinite path of primes, a dense family of cross-budget
ratios, or a family satisfying only the two stopping-exponent equalities
does not suffice.

Conversely, such a construction together with (3) would produce the actual
unitary perfect numbers explicitly. This criterion leaves no unmentioned
prime support to choose later.

The present work establishes a precise construction target and excludes
budget-only false positives. It does not construct an unbounded admissible
family or prove that all such families are bounded.

## 8. Second audit and remaining conditions for nonboundedness

The necessary-and-sufficient criterion (3) has been checked again in both
directions. The following details matter:

1. The expansion counts occurrences, not merely distinct primes. A repeated
   root factor, two parents of the same ordinary prime, or a collision
   between the two sources all increase the same integer $m_S(p)$.
2. Termination follows from the finite descending expansion trees of the
   starting prime occurrences. The numerical value being expanded need not
   decrease; the primes along each ordinary branch do decrease.
3. The normal-form comparison is a finite identity of positive rationals.
   Its prime valuations are legitimate and require neither convergence nor
   any conjecture about infinitely many primes.
4. Sufficiency uses all of (3). Once they hold, the reconstructed components
   $2^a,5^e$ and the distinct ordinary primes are pairwise coprime, so the
   product in (E) is exactly the unitary divisor sum of the reconstructed
   integer.
5. The original H2 filters must still be imposed on $(a,e)$. In particular
   $e\ge41$ guarantees that 5 is the repeated odd prime. The small colliding
   examples above concern the general balance criterion; no assertion is
   made that those examples survive H2's filters.

The neutral-extension obstruction applies to two actual solutions only
after its hypotheses have been obtained. For the fixed-$e$ construction
with $b$ a proper odd multiple of $a$, source divisibility supplies
support inclusion, and cancellation supplies the pure binary neutral
extension. If $e$ changes as well, cancellation generally leaves powers of
5 and a second source quotient. That is a different equation. The current
pure binary classification does not cover it.

Likewise, even with $e$ fixed, an unbounded sequence of exponents can be
pairwise incomparable under odd divisibility; for example the index
pattern $a_j=2p_j$ with distinct odd primes $p_j$ has that property. This is
only an example of an index pattern, not a family of solutions. A theorem
excluding odd-divisibility chains does not bound such a set.

Thus a nonboundedness construction still needs actual admissible
$(a_j,e_j)$ with $a_j\to\infty$, collision-free canonical expansion and both
exact stopping budgets at every index. A finite algorithm which decides
each specified pair does not prove that a search for such pairs will ever
succeed for arbitrarily large thresholds.

### 8.1 An explicit bound on n once a is bounded

The previous checked rational-product lemma supplies a useful global
consequence independently of neutral extensions. For an actual solution
of (E), put

$$
Z=\{2^a,5^e\}\cup P,\qquad m=|Z|=|P|+2.
$$

These are distinct positive integers and
$\prod_{z\in Z}(1+1/z)=2$. The two-adic budget gives $|P|\le a$, hence
$m\le a+2$. Apply the previous lemma with numerator 2 and denominator 1:

$$
z\le(2m+1)^{2^{m-1}}\quad(z\in Z).
$$

Multiplying all $m$ inequalities gives

$$
\boxed{
n\le(2m+1)^{m2^{m-1}}
\le(2a+5)^{(a+2)2^{a+1}}.
} \tag{8}
$$

The second comparison uses monotonicity of both base and exponent.
In particular, for any $A\ge1$,

$$
a\le A\quad\Longrightarrow\quad
n\le(2A+5)^{(A+2)2^{A+1}}.
$$

Thus bounded $a$ permits only finitely many actual integers $n$, not merely
finitely many exponent pairs with an uncontrolled choice of prime support.
This deduction needs no unproved finiteness conjecture. It is now proved
in GlobalFinitenessBound.lean, using the full `ExactBalance` and
`OrdinarySupport` definitions from NeutralBridge.lean. The public theorems
`exact_balance_value_le` and
`exact_balance_value_le_of_binary_exponent_le` prove (8) and its uniform
version. The theorem `finite_values_of_binary_exponent_le` directly states
that the set of represented integers with $1\le a\le A$ and $e\ge1$ is
finite. These results cover all positive source exponents, and therefore
also cover every subset imposed by the original H2 filters.
No priority claim is made for fixed-component or fixed-two-adic finiteness.

Consequently, within the exact class selected by all the original H2
filters,

$$
\boxed{
\text{H2 is false}
\iff
\text{there are infinitely many admissible unitary perfect integers}.
}
$$

The forward implication follows directly from unbounded $a$. For the
reverse implication, (8) contradicts infinitude if $a$ had a common bound.
An infinite family in this restricted class would therefore also establish
infinitely many unitary perfect numbers in the unrestricted problem.
Conversely, an infinite family of unrestricted unitary perfect numbers
need not belong to this branch.

### 8.2 Which quantities must grow

The same component bound gives

$$
2^a\le(2m+1)^{2^{m-1}}\le
2^{(m+1)2^{m-1}},
$$

using $2m+1\le2^{m+1}$ for $m\ge1$. Therefore

$$
\boxed{a\le(m+1)2^{m-1}.} \tag{9}
$$

The checked theorem `binary_exponent_le_of_support_card_le` states the
equivalent useful version

$$
|P|\le K\quad\Longrightarrow\quad
a\le(K+3)2^{K+1}.
$$

An actual sequence with $a\to\infty$ must have $|P|\to\infty$. It cannot be
constructed using a uniformly bounded total number of ordinary primes.
This conclusion concerns vertex count; it does not force the leaf count
to grow, because a bounded number of increasingly long paths can contain
arbitrarily many vertices.

The previously checked $e\le a2^a$ for $a\ge3$, together with the finite
small-$a$ cases supplied by (8), also shows that $e\to\infty$ forces
$a\to\infty$. The converse remains unproved: an unbounded family with a
fixed five exponent and odd-divisibility-incomparable binary exponents is
not ruled out by the present results.

All four public statements in GlobalFinitenessBound.lean compiled under
Lean 4.33.1 and the pinned Mathlib commit stated in Section 5. Their printed
axiom sets are exactly `propext`, `Classical.choice`, and `Quot.sound`.
RationalProductBound.lean and ExactBalanceExponentBound.lean were copied
unchanged from the prior artifact and recompiled successfully. The source
hashes and individual compiler logs accompany this note. These are bounds
depending on $a$ or $|P|$; they do not supply the absolute bound required by
H2.
