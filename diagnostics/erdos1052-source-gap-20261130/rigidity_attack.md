# Two-source rigidity attack: global restrictions and failed uniform bounds

2026-11-30. This report records an attempt to prove the original uniform
bound on the binary exponent. **No proof of that bound, and no unbounded
family of exact solutions, was obtained.** The counterexamples below concern
relaxed forest conditions and are explicitly not counterexamples to H2.

The exact input remains

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,\tag{E}
\]

where \(a,e\ge1\) and \(P\) is a finite set of distinct primes other than
2 and 5. The original H2 also retains its restrictions on the exponents.
The source reconstruction and multiplicity conventions are those of
`https://github.com/miracleyacchi-lab/open-math-agents/blob/432f47821c9ad3aa3989e6f2561f997cdd35c84a/diagnostics/erdos1052-construction-rigidity-20261130/rigidity.md`.

## 1. An unconditional restriction on every prime divisor of an odd e

If \(e\) is odd and (E) holds, then

\[
\boxed{r\mid e,\ r\text{ prime}\quad\Longrightarrow\quad r\equiv1\pmod6.}
\tag{1}
\]

Here is a proof directly from (E), without a bound on a or e.

First, \(3\mid5^e+1\). The right side of (E) contains at most one factor
3, since the support is a set of primes. Thus \(3\in P\), the five source
contains exactly one factor 3, and no other source or ordinary successor
can contain 3. Consequently every \(p\in P\setminus\{3\}\) satisfies
\(p\equiv1\pmod3\), and 3 has no ordinary parent.

The exponent e cannot be divisible by 3: otherwise \(5^3+1=126\) divides
\(5^e+1\), giving a second factor 3. Let r be a prime divisor of e. It is
odd, is not 3, and

\[
5^r+1\mid5^e+1.
\]

Put \(Q=(5^r+1)/6\). It has no prime factor 2, 3 or 5, and all its prime
factors lie in \(P\setminus\{3\}\). Therefore \(Q\equiv1\pmod3\).
If \(r\equiv5\pmod6\), however, the period-six sequence of powers of 5
modulo 18 gives \(5^r\equiv11\pmod{18}\), hence \(Q\equiv2\pmod3\).
This contradiction proves (1).

This statement is stronger than the single congruence \(e\equiv1\pmod6\).
It still allows infinitely many potential prime divisors of e, and is not
an absolute bound. No novelty claim is made relative to all upstream PRs;
the exact current list of previously formalized exponent filters must be
consulted before describing it as new.

The same argument also gives \(a\equiv2\pmod4\). Indeed a is even because
the binary source cannot contain another factor 3. The ordinary factors of
\(2^a+1\) are all 1 modulo 3, while \(2^a+1\equiv2\pmod3\). Its power of
5 consequently has odd exponent, in particular is nontrivial. Thus
\(5\mid2^a+1\), which forces \(a\equiv2\pmod4\). This latter restriction
was already present in the upstream parity analysis.

## 2. Source eligibility and its limitation

For a prime p occurring as an ordinary root of the binary source in this
odd-e branch,

\[
v_2(\operatorname{ord}_p(2))=2.
\tag{2}
\]

For an ordinary root of the five source,

\[
\operatorname{ord}_p(5)=2d,\qquad d\mid e,
\tag{3}
\]

so every prime divisor of d is 1 modulo 6 by (1). These follow directly
from \(2^a\equiv-1\pmod p\) and \(5^e\equiv-1\pmod p\).

Some useful individual consequences are genuinely global in the exponents.
For example, suppose the independently forced prefix includes 103. Since
\(103+1=8\cdot13\), the prime 13 already has its unique ordinary parent.
It cannot also divide the binary source. As
\(\operatorname{ord}_{13}(2)=12\), and \(a\equiv2\pmod4\), this excludes
\(3\mid a\). A present prime 61 can then belong to neither source:
\(\operatorname{ord}_{61}(2)=60\) would require \(3\mid a\), and
\(\operatorname{ord}_{61}(5)=30\) would require \(3\mid e\). It must have
an ordinary parent. Similar checks force parents of 73, 103, 127 and 499.
The implication from an existing forced prefix is conditional on that
prefix; the prefix itself is not re-proved in this report.

However, source eligibility is not an invariant that excludes all ordinary
five-source roots. The small exact example

\[
1549+1=2\cdot5^2\cdot31,\qquad31+1=2^5,
\qquad\operatorname{ord}_{1549}(5)=86
\]

shows that \(1549\mid5^{43}+1\). Both 1549 and 31 are prime and 1 modulo
3, and their individual expansion has no repeated ordinary prime and no
visit to 3. The exponent 43 passes (1), and is at least 41.

This is **not** an exact-balance example: the other factors of \(5^{43}+1\),
the binary source and both stopping budgets have not been supplied. It
does rigorously refute the proposed shortcut that every 3-free five-source
root must fail the order conditions. Interactions between different roots
of the full sources remain essential.

### 2.1 A root that also respects the forced core and every original e filter

The preceding small example conflicts with the independently forced edge
\(31\to61\), where arrows now point from child to parent. A stronger
counterexample removes that issue. Put

\[
p=16366174207,\qquad e=2727695701.
\]

Both numbers are prime. Complete trial division checks p through 127930
and e through 52227; the replayable checker includes those tests. Moreover

\[
\begin{aligned}
p+1&=2^{23}\cdot1951,\\
1951+1&=2^5\cdot61,\\
61+1&=2\cdot31,\\
31+1&=2^5.
\end{aligned}
\]

Thus its ordinary closure is exactly \(\{31,61,1951,p\}\). Its union with
the known forced core

\[
\{3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499\}
\]

is successor-closed, ordinary-squarefree, and has unique ordinary parents.
Every forced edge is retained and 3 remains parentless. This compatibility
is checked over the full union, not only by inspection of the new path.

The exact modular checks give

\[
p-1=6e,\qquad5^e\equiv-1\pmod p,\qquad
\operatorname{ord}_p(5)=2e.
\]

The last equality follows because e is prime, the order divides 2e, it
does not divide e, and \(5^2\not\equiv1\pmod p\).
The exponent satisfies \(e\ge41\), \(e\equiv1\pmod6\), \(8\nmid e\),
all twenty original exclusions \(e\bmod 2d\ne d\), and nondivisibility by
11497, 18013 and 11071. The precise unchanged list is read from
`https://github.com/miracleyacchi-lab/open-math-agents/blob/432f47821c9ad3aa3989e6f2561f997cdd35c84a/diagnostics/erdos1052-construction-rigidity-20261130/target_H2.txt` and encoded in the checker.

This disproves an exclusion based on the forced core, the exact current
e filters, and eligibility of a **single** five-source root, even far
beyond the previously inspected range of primes. It still says nothing
about the other factors of the enormous source \(5^e+1\). No value of a,
complete root partition or exact stopping budgets is asserted. In
particular, it remains explicitly **not a solution of (E) or H2**.

## 3. A finite forest defeats a source-free bound below 2

An attempted route was to bound the abundance of every allowed ordinary
forest by a constant strictly below 2. The following finite support shows
that closure, unique ordinary parents and the odd-e modulo-3 restrictions
alone cannot prove such a statement:

\[
\begin{split}
P_0=\{&3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,823,997,\\
&1249,1279,1459,1993,1999,2503,2539,2557,2917,4999\}.
\end{split}
\]

Complete trial division and exact integer arithmetic verify that:

- every element is prime and different from 2 and 5;
- every ordinary prime factor of every \(p+1\) is present in the set;
- each ordinary prime occurs at most once across all successors;
- 3 has no ordinary parent, and every other vertex is 1 modulo 3;
- the sum of successor valuations at 2 is 71, and at 5 is 21.

Nevertheless its abundance is

\[
\prod_{p\in P_0}\frac{p+1}{p}
=\frac{1125899906842624000000000000000000000}
{562855524995554946869694753048303451}>2.
\tag{4}
\]

The numerator minus twice the denominator is the positive integer

\[
188856851514106260610493903393098.
\]

Thus every actual solution of (E) omits at least one vertex of \(P_0\),
because (E) requires its ordinary abundance to be strictly below 2. This
does not contradict (E); it is a forbidden finite configuration. It also
does not preclude a stronger majorant that uses source divisibility, exact
source budgets or interactions with an already forced prefix.

The full audit is in `rigidity_attack_probe.py` and its JSON output. The
program verifies the displayed set; it is not a search certificate for H2.
The parent-source requirements, the stopping budgets tied to actual a,e,
and all original H2 filters are not claimed for this counterexample.

### 3.1 Adding common source eligibility still permits an abundant forest

A stronger, fully checked relaxed example also imposes the ordinary-root
conditions for one common pair of source exponents. Replace 4999 in
\(P_0\) by the prime \(5119=2^{10}\cdot5-1\), and add these four primes:

| New prime q | Exact ordinary successor factorization | \(\operatorname{ord}_q(2)/4\) |
|---:|---|---:|
| 141986871049 | \(q+1=2\cdot5^2\cdot487\cdot1999\cdot2917\) | 5916119627 |
| 131420466949 | \(q+1=2\cdot5^2\cdot823\cdot1249\cdot2557\) | 10951705579 |
| 395804630656249 | \(q+1=2\cdot5^6\cdot1993\cdot2503\cdot2539\) | 16491859610677 |
| 3999218749 | \(q+1=2\cdot5^8\cdot5119\) | 333268229 |

Call the resulting 33-element set \(P_1\). It is successor-closed, each
ordinary successor factor appears once across the entire forest, 3 is
parentless, and all previously forced edges are retained. Its only
ordinary roots are 3, 397, and the four new primes.

Choose

\[
\begin{split}
a&=2\operatorname{lcm}(11,5916119627,10951705579,
16491859610677,333268229)\\
 &=64746986541528478272797377192013461480198,\\
e&=2727695701.
\end{split}
\]

Both exponents satisfy **every numerical exponent condition in the
unchanged H2 definition**, and \(a\equiv2\pmod4\), \(3,5\nmid a\).
Exact modular tests establish all of the following:

- 397 and the four new primes each divide \(2^a+1\) to exactly the first
  power, and do not divide \(5^e+1\);
- 3 divides \(5^e+1\) to exactly the first power and does not divide
  \(2^a+1\);
- every other included ordinary prime divides neither source, and already
  has its unique ordinary parent in \(P_1\).

Nevertheless, the successor charges are \(H=82\) and \(T=36\), and

\[
\prod_{p\in P_1}\frac{p+1}{p}
=\frac{2^{82}5^{36}}
{3\cdot397\cdot141986871049\cdot131420466949
\cdot395804630656249\cdot3999218749}>2.
\]

In reduced form, its numerator minus twice its denominator is

\[
11473707711439242842196170230124289891611593618>0.
\]

The independent replayable checker is `eligible_abundant_forest_probe.py`.
It uses integer arithmetic only. For each new large prime it records the
complete factorization of \(q-1\), recursively certifies the smaller prime
factors, and supplies a witness b with

\[
b^{q-1}\equiv1\pmod q,\qquad
\gcd(b^{(q-1)/r}-1,q)=1\quad(r\mid q-1\text{ prime}).
\]

These are complete \(q-1\) primality certificates, not probable-prime
results. For any prime divisor \(\ell\) of q they force an element of order
\(q-1\) modulo \(\ell\); hence \(\ell\ge q\), proving q prime. The JSON
result contains all certificates and verification data.

**Scope:** the two sources have additional ordinary factors outside
\(P_1\). In fact \(a\equiv14\pmod{28}\), so the omitted prime 29 divides
\(2^a+1\); its successor \(29+1=2\cdot3\cdot5\) would collide with the
five source's existing occurrence of 3. The checker records this explicit
failure of complete source closure as well. The sources have not been
completely factored, and their stopping
budgets do not match a and e: in particular \(82\ne a\) and \(36+1\ne e\).
Thus this is not (E). If one defines
\(n=2^a5^e\prod_{p\in P_1}p\), it is strictly unitary abundant because
even its ordinary abundance already exceeds 2. This example only rules
out a proposed uniform bound below 2 obtained from successor closure,
unique parents, the forced core, the original exponent filters, and
eligibility of all **included** roots. A successful proof must use the
complete source factorization or another condition absent here.

## 4. Why the remaining source coupling did not close the problem

The exact exchange relation from the previous work is

\[
2^Y<5^X<2^{Y+1},\quad a=H_2+Y,\quad e=X+T_5.
\]

Individual descendant inequalities bound a single valuation by half the
corresponding source exponent. They do not bound the number of positively
charged vertices, and such vertices can lie on the same path. Counting
smooth terminal pairs likewise bounds leaf counts in terms of a, without
an absolute bound. Combining these inequalities still leaves arbitrarily
large numerical budgets possible; no new inequality forcing a universal
ceiling was found.

The order restrictions in Section 2 force upward continuation for many
vertices. They do not force it for every possible endpoint: for instance
997 has \(\operatorname{ord}_{997}(2)=332\), which is compatible with
\(a\equiv2\pmod4\). Conversely Section 2.1 supplies a five-source endpoint
compatible with the full forced core and the original e filters. A proof
must therefore control the full set of roots and source quotients, rather
than one path in isolation.

For an unbounded family with both exponents varying, stabilized source
products need not separately be rational. Finite ordinary-support
injectivity does not pass automatically to supports with infinitely many
different primes; there is no largest differing prime in that situation.
Real convergence of an infinite abundance product also does not imply
convergence of its prime valuations. None of these missing implications
was used as a theorem here.

## 5. Independent audit of simultaneous source growth

The separate proof in `construction_attack.md` was audited. The canonical
visit counts are additive on products; since both actual endpoints have
visit counts at most one, the old support and the two quotient supports
are pairwise disjoint. Comparing stopping exponents indeed yields
\(u+y=\Delta a\) and \(x+z=\Delta e\). The five-source quotient is odd,
larger than one, and not divisible by 5, so its binary charge y is positive;
the displayed exchange interval then forces x to be positive as well.

The sign-dependent coefficient bounds for its Matveev application are
correct. They avoid an unsupported comparison between the sizes of a and
e, and exclude infinite constructions using bounded proper odd multipliers
in both exponents. They do not exclude arbitrary unbounded families,
source-divisibility antichains, or unbounded multipliers. No gap was found
in that mathematical argument at the scope it actually states.

The literal original H2 remains unproved after this attack.
