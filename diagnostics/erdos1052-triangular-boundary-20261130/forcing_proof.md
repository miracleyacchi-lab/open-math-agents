# Small-prime forcing from the product of one complete solution

Date: 2026-11-30. Research mathematics with exact integer/rational
certificates. These new certificates have not been checked in Lean.

## 1. Results and scope

Let \(a,e\) be positive integers and \(P\) a finite set of distinct odd
primes other than \(5\), satisfying the unchanged equation
\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]
Write
\[
F(P)=\prod_{p\in P}\left(1+\frac1p\right),\qquad
R(a,e)=\frac{2^{a+1}}{2^a+1}\frac{5^e}{5^e+1}.
\]
Then \(F(P)=R(a,e)\), and \(R\) increases in both positive arguments.

The following are consequences of the product of this one solution;
there is no comparison of two solutions or passage to a limit.

**Theorem 1.** Every solution of (E) with \(a\ge6,e\ge3\) has
\[
7\in P.
\]
This result does not require \(8\nmid e\) or the other H2 exponent filters.

**Theorem 2.** Every solution of (E) with
\[
a\ge14,\qquad e\ge41,\qquad 8\nmid e
\]
has at least two of \(13,19,31\) in \(P\). It also has
\[
19\in P\quad\hbox{or}\quad79\in P.
\]
The threshold \(a\ge14\) is the small-exponent consequence used in the
earlier H2 research and separately addressed by the phase 4
normalization/small-exponent work. The certificate here states this
threshold explicitly instead of hiding it in the comparison.

Thus in the remaining H2 range there are always at least three forced
ordinary primes: \(7\) and at least two of \(13,19,31\). No conclusion
that all three of \(13,19,31\) are present is proved.

The more detailed absence table in Section 8 covers every possible
exceptional prime \(b\equiv2\pmod3\), including arbitrarily large \(b\).
It also records precisely which conditional branches the product
envelope does not close. These restrictions do not bound \(a\)
absolutely and do not solve H2.

## 2. Finite forest supplied by the exact equation

An ordinary prime is a prime other than \(2,5\). Ordinary valuations
of (E) give all of the following:

- If \(q\) is an ordinary prime factor of \(p+1\), \(p\in P\), then
  \(q\in P\).
- Each such successor factor has exponent one.
- Each ordinary prime has at most one parent.
- An ordinary prime dividing either source has no ordinary parent;
  the two sources have disjoint ordinary prime supports.

An edge \(p\to q\) strictly decreases size, since \(p+1\ge2q\).
Therefore these edges form a finite forest. A vertex with no child
is a prime
\[
\ell=2^h5^t-1,\qquad h\ge1,\quad t\ge0.
\]
Except for \(\ell=3\), such a leaf satisfies \(h+t\) odd:
otherwise \(3\mid\ell\).

At most one \(b\in P\) can be \(2\pmod3\), because each such prime
supplies the ordinary prime \(3\) through its successor. If one exists,
it is at least \(11\); \(2,5\) are not ordinary supported primes.
If none exists, \(3\), when present, has no ordinary parent.

The previously established all-leaf bound when \(3\notin P\) is
\[
F(P)<\frac{12288}{6815}. \tag{1}
\]
Its derivation is in research_phase3/global_graham.md, Section 3. Its scope
is a finite complete ordinary-prime forest and requires no leaf-count
bound. Since
\[
\frac{12288}{6815}<\frac{1600}{819}=R(6,3),
\]
all solutions considered in Theorems 1 and 2 contain \(3\).

## 3. Removing an arbitrary exceptional prime

If \(b\) exists, let \(A_b\) consist of \(b\) and all its ancestors.
There is one upward chain, by unique parentage. Its complement
\(G=P\setminus A_b\) is still descendant-closed: a vertex outside
\(A_b\) with a child in \(A_b\) would itself be an ancestor of \(b\).
The set \(G\) contains \(3\), now parentless, and every member other
than \(3\) is \(1\pmod3\).

For consecutive ancestors \(q_i,q_{i+1}\),
\[
q_{i+1}-1\ge2(q_i-1).
\]
Therefore \(q_i\ge2^i(b-1)+1\). The usual Graham telescoping comparison
gives the rigorous finite-chain bound
\[
F(A_b)\le\frac{b+1}{b-1}=:\kappa(b). \tag{2}
\]
Consequently, any valid no-exception upper bound \(F(G)\le U\)
implies
\[
F(P)\le U\kappa(b). \tag{3}
\]
No bound on the size of \(b\), number of ancestors, or their exponents
has entered.

Forbidden primes remain forbidden in \(G\). The fixed five-source
components used below also remain intact:
\[
13\to7,\qquad313\to157\to79.
\]
They are complete components with parentless source roots and contain
no prime \(2\pmod3\). Hence they cannot intersect \(A_b\).
Their products are exactly \(16/13\) and \(320/313\).

## 4. A complete infinite-tail bound

Fix a cutoff \(B\ge3\). Remove any explicitly fixed parentless
components, recording their product exactly. Let \(Q\) be the
remaining prefix consisting of vertices at most \(B\), and let
\(r(Q)\) be its number of roots.

Every vertex above \(B\) is on the ancestor chain of a prefix root
or on the ancestor chain of a leaf greater than \(B\). Overlap
between such chains only enlarges a product upper bound.

If the first large vertex is \(p>B\), its chain product is at most
\(\kappa(p)\le(B+2)/B\). For a large leaf
\(\ell=2^h5^t-1>B\), its whole chain product is at most
\[
\kappa(\ell)=\frac1{1-2/(2^h5^t)}.
\]
Define the complete smooth majorant
\[
S_B=
\sum_{\substack{h\ge1,\ t\ge0,\ h+t\ {\rm odd}\\2^h5^t>B+1}}
\frac{2}{2^h5^t}. \tag{4}
\]
Whenever \(S_B<1\), the elementary finite product inequality
\(\prod_i(1-x_i)\ge1-\sum_i x_i\), for \(0\le x_i\le1\),
gives
\[
F(P)\le
F(\hbox{fixed components})\,
F(Q)\left(\frac{B+2}{B}\right)^{r(Q)}
\frac1{1-S_B}. \tag{5}
\]
This is a bound on the entire finite support \(P\), with every
prime above the cutoff accounted for. It assumes neither a bound
on the number of leaves nor a bound on their five-adic exponents.

The checker sums (4) exactly. For each fixed \(t\) before
\(2\cdot5^t>B+1\), let \(h_t\) be the first positive \(h\) with
the required parity and \(2^h5^t>B+1\). Its contribution is
\[
\frac{8}{3\cdot2^{h_t}5^t}.
\]
For all remaining \(t\), the sum over \(h\) is
\(4/(3\cdot5^t)\) for even \(t\) and \(2/(3\cdot5^t)\) for odd
\(t\). Summing successive pairs has ratio \(1/25\). The JSON
contains the exact finite terms and the exact remaining series.

## 5. Exact branch-and-bound on complete descendant closures

The implementation is research_phase4/forcing_check.py. It uses a complete
least-prime-divisor sieve and exact rational arithmetic.

For each odd prime \(p\le B\), its ordinary factors in \(p+1\)
are smaller than \(p\). The checker retains \(p\) only when:

1. It has an allowed residue: \(p=3\), the designated exceptional
   prime \(b\), or \(p\equiv1\pmod3\).
2. It is not forbidden.
3. Every ordinary child has exponent one and a previously retained
   descendant closure.
4. The child closures are disjoint.
5. A designated parentless source is not a proper descendant.

When \(b\) is designated, its entire forced descendant closure
fixes the parents of those descendants. Candidate closures
inconsistent with any fixed parent are removed. Complete
parentless components are factored out exactly.

Let \(D(p)\) be the resulting closure and \(\Lambda(p)\) its leaf
set. Two complete closures intersect if and only if their leaf
sets intersect: a common vertex has a common terminal descendant.
Thus a possible prefix is a union of closures with disjoint
leaf sets.

The weight for a root option is
\[
w(p)=F(D(p))\frac{B+2}{B}. \tag{6}
\]
For each possible leaf set retain the largest weight. For a set
\(S\) of available leaves, choose its least member \(\ell\) and use
the exact recurrence
\[
M(S)=\max_{\substack{\ell\in\Lambda(p)\subseteq S}}
w(p)M(S\setminus\Lambda(p)),\qquad M(\varnothing)=1. \tag{7}
\]
The recursion covers every partition into disjoint descendant
closures. A required small \(b\) is handled by first choosing
one root closure containing \(b\), then applying (7) to the
remaining leaves.

It is safe to optimize over all eligible leaves: unused leaves
can be added as isolated closure options, with weight greater
than one. This enlarges the upper envelope. There is no
assertion that an optimizing forest satisfies the two exact
source equations.

Unlike an independent maximum for each leaf path, (7) retains
the full product of every selected branching closure and
enforces disjointness. In particular, its finite branching
penalties are not discarded. The selected roots, their union,
the exact weighted maximum, and a hash of the complete
admissible closure list are saved in the certificate.

## 6. Closing the infinite range of \(b\)

For \(8\nmid e\), there are only three cases to cover.

- No exceptional prime exists. Here \(3\) is parentless.
- \(b\) exists and \(e\equiv2\pmod4\). The fixed component
  \(13\to7\) is sourced by \(5^e+1\).
- \(b\) exists and \(e\equiv4\pmod8\). The fixed component
  \(313\to157\to79\) is sourced by \(5^e+1\).

This is exhaustive: if \(b\) exists then \(e\) is even, since
an odd \(e\) supplies \(3\) directly and would duplicate the
factor \(3\) in \(b+1\).

For each absence set, let \(U\) be the no-exception envelope
after removing \(A_b\), with the appropriate fixed source
component still present. Put
\[
R_0=R(14,41).
\]
If \(U<R_0\), choose
\[
K=\left\lfloor\frac{R_0+U}{R_0-U}\right\rfloor+1.
\]
Then
\[
U\frac{K+1}{K-1}<R_0,
\]
so every \(b\ge K\) is excluded by (3). The checker exhausts
every prime \(11\le b<K\), \(b\equiv2\pmod3\), and uses a
direct envelope retaining that \(b\)'s actual closure.
All threshold comparisons are exact.

This avoids an unjustified cutoff on the exceptional prime.
If the computed \(U\) is at least \(R_0\), the checker reports
that this route supplies no finite cutoff; it does not treat
unexamined large \(b\) as excluded.

## 7. Proof of the two all-regime consequences

### Presence of 7

Suppose \(7\notin P\), \(a\ge6,e\ge3\). Equation (1) first
forces \(3\in P\).

With no exceptional prime, or after removing its ancestor
chain, the \(B=10000\) certificate with parentless \(3\) and
forbidden \(7\) gives
\[
F(G)\le U_7=1.614394283111990\ldots .
\]
Since \(b\ge11\), (2) is at most \(6/5\). The exact certificate
therefore gives
\[
F(P)\le\frac65U_7
=1.937273139734388\ldots
<1.937274<\frac{1600}{819}\le R(a,e).
\]
This contradicts (E). The two displayed decimal upper
comparisons are checked by exact rational cross multiplication.

### At least two of 13,19,31

The checker closes all three simultaneous-absence cases:
\[
\{13,19\},\quad\{13,31\},\quad\{19,31\}.
\]
Their no-exception bounds are below \(R_0\). In the
\(e\equiv2\pmod4\) branch, absence of \(13\) directly
contradicts the source component. The remaining
\(\{19,31\}\) case has large-\(b\) cutoff \(K=14\); the only
small possible prime is \(11\), whose bound is below
\(1.921081\).

In the \(e\equiv4\pmod8\) branch the cutoffs and remaining
small-prime checks are:

| Simultaneously absent | All \(b\ge K\) excluded | Remaining small admissible \(b\) | Its direct product upper |
|---|---:|---:|---:|
| \(13,19\) | \(K=13\) | 11 | \(<1.895487\) |
| \(13,31\) | \(K=17\) | 11 | \(<1.977495\) |
| \(19,31\) | \(K=15\) | 11 | \(<1.941264\) |

Thus every case contradicts \(F(P)=R(a,e)\ge R_0\).
The \(\{19,79\}\) absence case is checked in exactly the same
complete case split; in the \(e\equiv4\pmod8\) branch \(79\)
already belongs to the fixed source component.

## 8. Individual absence results and failures

Every prime in the first column is forced when no exceptional
prime exists. For the even-\(e\) columns below, the entries
list precisely the \(b\)'s **not excluded by these product
certificates when that prime is absent**. An empty set means
absence is impossible in that entire column, including
arbitrarily large \(b\). The listed survivors are not claimed
to occur in genuine solutions.

| Absent prime | \(e\equiv2\pmod4\): unexcluded \(b\) | \(e\equiv4\pmod8\): unexcluded \(b\) |
|---:|---|---|
| 7 | \(\varnothing\) | \(\varnothing\) |
| 13 | \(\varnothing\) | 11 |
| 19 | 11 | 11 |
| 31 | 11 | 11, 23 |
| 37 | 11, 23 | 11, 23, 29 |
| 61 | 11, 23, 29 | 11, 23, 29, 47, 59 |
| 73 | 11, 23, 29, 47 | 11, 23, 29, 47, 59 |
| 79 | 11, 23, 29 | \(\varnothing\) |
| 103 | 11, 23, 29, 47, 59 | 11, 23, 29, 47, 59 |
| 127 | 11, 23, 29, 47 | 11, 23, 29, 47, 59, 149 |
| 157 | 11, 23, 29, 47 | \(\varnothing\) |
| 199 | 11, 23, 29, 47, 59 | 11, 23, 29, 47, 59, 149 |
| 313 | 11, 23, 29, 47, 59 | \(\varnothing\) |
| 397 | 11, 23, 29, 47, 59 | 11, 23, 29, 47, 59, 149, 191, 239, 383, 479, 599 |
| 499 | 11, 23, 29, 47, 59 | 11, 23, 29, 47, 59, 149, 191, 239, 383, 479 |

For example, if \(13\) is absent in an H2 solution, then
\(e\equiv4\pmod8\), its exceptional prime must be \(11\),
and both \(19\) and \(31\) must occur. If \(19\) is absent,
the exceptional prime must be \(11\), and \(13,31,79\)
must all occur.

With no absence condition, the \(e\equiv2\pmod4\) certificate
reproduces the earlier exceptional set
\[
b\in\{11,23,29,47,59\}.
\]
In contrast, the unrestricted \(e\equiv4\pmod8\) no-exception
envelope is above \(2\), so this route does not bound \(b\)
in that full branch. In particular, the table is not an
unconditional finite classification of all exceptional primes.

Further unresolved controls are explicitly retained:
simultaneous absence of \(19,61\), of \(13,61\), or of
\(13,127\) still leaves the \(e\equiv4\pmod8,b=11\) case
open to this envelope. Individual absence of \(13\), \(19\),
or \(31\) is also not ruled out universally.

## 9. Provenance

The finite prime-chain method and its telescoping comparison
come from S. W. Graham, *Unitary Perfect Numbers with
Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322:
<https://www.fq.math.ca/Scanned/27-5/graham.pdf>.

The relevant previous workspace results are:

- PR44 and research_phase3/global_graham.md: all-leaf product bounds,
  complete smooth tails, and finite-prefix closure envelopes.
  PR: <https://github.com/miracleyacchi-lab/open-math-agents/pull/44>.
- research_resolution/prior_global_followup.md, Theorem A:
  \(41\notin P\) for \(a\ge6,e\ge3\).
- Theorem B of that file: the five exceptional cases in
  \(e\equiv2\pmod4\) and their forced cores.
- Theorem C: the fifteen-prime forced list when \(3\) is
  parentless, and its separately justified large Fermat-root
  variant. Its hypotheses include \(a\ge14,e\ge41\).
- The recovered leaf-bound proof: removal of the entire
  ancestor chain of \(b\) with the factor \(\kappa(b)\).

The no-exception column and much of the \(e\equiv2\pmod4\)
column therefore reproduce existing results. They are not
presented as new discoveries. The contribution of this
certificate is the exact closure-packing implementation and
the assembled all-\(b\), all-three-regime conclusions,
including the general \(e\equiv4\pmod8\) branch with an
internal parent of \(3\). No literature-wide priority claim
is made.

## 10. A near-threshold limitation control

The separate independent checker
research_phase4/forcing_limit_control.py verifies a concrete
52-prime forest with parentless source \(313\), unique
exceptional prime \(11\), and \(13\) absent. Every ordinary
successor is present with multiplicity one and unique
parentage. Its exact product satisfies
\[
R(14,41)
<F(P_{\rm model})
=1.999999862736989\ldots
<2.
\]
The JSON lists the entire support, edges, roots, leaves, and
exact fraction. All primality checks use complete trial
division, including the added terminal prime
\[
305175781249=2\cdot5^{16}-1.
\]

This control also has both valuation ledgers satisfied at
\((a,c,e)=(182,1,68)\), and passes every displayed
exponent-only filter of the saved upstream H2 target.
Moreover \(313\mid5^{68}+1\), so the declared five-source
component is consistent with that exponent.

It fails exhaustive source completeness: the ordinary
prime \(29\) divides \(2^{182}+1\), but is absent. This
omission is independently verified by modular exponentiation.
The full balance fails as well. Thus this is not an H2
counterexample and does not demonstrate unboundedness.

What it does disprove is a universal upper bound
\(F<R(14,41)\) from just these relaxed forest constraints,
the two valuation ledgers, the displayed exponent filters,
and the one fixed five-source component. The unresolved
\(b=11\), absent-\(13\) case therefore needs additional
complete-source information for that particular
constant-threshold strategy. It does not rule out a bound
depending on the actual \(a,e\), or a different arithmetic
argument.

## 11. Reproduction and verification limits

Run from the repository/workspace root:

    python -I -S research_phase4/forcing_check.py
    python -I -S research_phase4/forcing_limit_control.py

The standard-library-only checker writes
research_phase4/forcing_certificates.json. Every prime test,
factorization, optimization decision, tail sum, and comparison
is exact. Numerical decimals are used only for display.
The ordinary cutoff is \(100000\); only unresolved comparisons
within \(1/200\) of the threshold are refined to \(1000000\).
Both cutoffs retain the full infinite tail.

Four independent direct subset enumerations at \(B=100\)
agree exactly with the closure-packing optimizer. Three
genuine small-\(e\) balances are verified and fall below
their applicable envelopes; they are controls, not H2
counterexamples. The checker includes explicit failure
outputs rather than interpreting a product bound above
\(R_0\) as a contradiction.

These are rigorous arithmetic certificates attached to the
paper proof. They have not been formalized in Lean. They
do not establish a uniform bound on \(a\), finiteness at
fixed \(e\), or the original H2.
