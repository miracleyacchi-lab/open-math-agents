# Simultaneous-source construction attack for Erdős 1052

Date: 2026-11-30. The original H2 is unchanged. No unconditional bound on all eligible solutions, and no unbounded family of actual solutions, is claimed here.

**Result obtained:** when both source factors divide their later counterparts, exact solutions force a nonzero linear form in log 2 and log 5 to be exponentially small. Matveev's theorem then rules out an infinite construction that increases both exponents by bounded odd multipliers. The sign of the linear form is essential: it removes a potentially incorrect assumption that the two starting exponents must be comparable.

This result concerns both exponents changing together. It is not a repeat of the previously proved fixed-e or fixed-a obstructions. Its proof below is mathematical, using a published theorem on logarithmic forms; it has not been entirely formalized in Lean.

## 1. Exact equation and canonical expansion

For positive a,e and a finite set P of primes other than 2 and 5, use

\[
E(a,e,P):\qquad
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.
\tag{E}
\]

The ordinary support is squarefree. The stopping primes are 2 and 5. For a positive integer N, expand every ordinary prime occurrence p to the prime factors of p+1, with multiplicity, until only 2 and 5 remain. Ordinary descendants are strictly smaller than their parent, so expansion terminates. Write

\[
\psi(N)=2^{A(N)}5^{B(N)},\qquad m_N(p)=\text{number of visits to }p.
\]

The functions A,B,m are additive on products, and

\[
N\prod_p\left(\frac{p+1}{p}\right)^{m_N(p)}
=2^{A(N)}5^{B(N)}.
\tag{1}
\]

Their uniqueness follows from the largest ordinary prime: in a finite relation among 2,5 and the generators (p+1)/p, that largest prime cannot divide any numerator q+1 for q at most p. This triangular valuation argument is detailed in `https://github.com/miracleyacchi-lab/open-math-agents/blob/432f47821c9ad3aa3989e6f2561f997cdd35c84a/diagnostics/erdos1052-construction-rigidity-20261130/rigidity.md`.

Thus E is equivalent to all of

\[
A((2^a+1)(5^e+1))=a+1,\quad
B((2^a+1)(5^e+1))=e,\quad
m_{(2^a+1)(5^e+1)}(p)\in\{0,1\}.
\tag{2}
\]

All multiplicities in (2) are necessary. Matching just A and B does not produce a solution.

## 2. Simultaneous divisibility gives a disjoint extension

Suppose two actual exact solutions E(a,e,P), E(a',e',P') satisfy

\[
a'>a\ge1,\quad e'>e\ge1,\qquad
2^a+1\mid2^{a'}+1,\quad 5^e+1\mid5^{e'}+1.
\tag{3}
\]

In particular, (3) holds for a'=ma, e'=ne with m,n>1 odd. Define positive integers

\[
U=\frac{2^{a'}+1}{2^a+1},\qquad
V=\frac{5^{e'}+1}{5^e+1}.
\]

Both U,V exceed 1. Multiplicativity gives

\[
m_{S'}(p)=m_S(p)+m_U(p)+m_V(p),
\quad S=(2^a+1)(5^e+1).
\tag{4}
\]

Since both old and new solutions have all ordinary visit counts in {0,1}, (4) proves the following without assuming an independent extension forest:

1. Every old ordinary prime remains present.
2. U and V each have no repeated ordinary visits.
3. Their ordinary supports are disjoint from one another and from the old support.

An arbitrary prime path, or a closure with collisions, does not meet these requirements.

Put

\[
\psi(U)=2^u5^x,\qquad \psi(V)=2^y5^z.
\]

Comparing the two stopping budgets in (2) gives

\[
u+y=a'-a,\qquad x+z=e'-e.
\tag{5}
\]

Thus x is the new five-adic charge supplied by the binary-source quotient, and y is the new binary charge supplied by the five-source quotient.

## 3. A narrow interval for the exact exchanged ratio

Let F_U,F_V denote the products of (p+1)/p over the ordinary visits in U,V. Then F_U≥1. Also F_V>1: V>1, V is odd because both 5-source numerators have 2-adic valuation 1, and 5∤V because 5∤5^{e'}+1. Therefore V has an ordinary prime factor, whose expansion contributes at least one factor exceeding 1 and at least one factor 2. In particular y≥1.

Set

\[
\delta=\frac{5^x}{2^y}.
\]

Equations (1) and (5) give the exact identities

\[
\delta=\frac{U}{2^{a'-a}}F_U
=\frac{1+2^{-a'}}{1+2^{-a}}F_U,
\]

\[
\delta^{-1}=\frac{V}{5^{e'-e}}F_V
=\frac{1+5^{-e'}}{1+5^{-e}}F_V.
\tag{6}
\]

Consequently

\[
\frac{1+2^{-a'}}{1+2^{-a}}
\le\delta<
\frac{1+5^{-e}}{1+5^{-e'}}.
\tag{7}
\]

The left inequality is deliberately non-strict: no extra theorem asserting that U has an ordinary prime factor is needed. The weaker outer bounds are strict:

\[
\boxed{\frac1{1+2^{-a}}<\delta<1+5^{-e}.}
\tag{8}
\]

Since a≥1, the lower bound exceeds 1/2. With y≥1 this excludes x=0, so x,y are positive. Distinct prime bases then give δ≠1.

The two possible signs yield different, sharper bounds:

\[
\delta<1\quad\Longrightarrow\quad
0<1-\delta<2^{-a},\quad x<y\le a'-a;
\tag{9}
\]

\[
\delta>1\quad\Longrightarrow\quad
0<\delta-1<5^{-e},\quad y<3x\le3(e'-e).
\tag{10}
\]

For (9), 5^x<2^y forces x<y. For (10), 2^y<5^x<2^{3x} forces y<3x. These inequalities require no relation between a and e.

## 4. Unconditional logarithmic lower bound

Use the positive-real multiplicative form of Matveev's theorem. For nonzero

\[
\Lambda=\alpha_1^{b_1}\cdots\alpha_t^{b_t}-1,
\]

in a real number field of degree D, one standard explicit form is

\[
\log|\Lambda|>
-1.4\,30^{t+3}t^{4.5}D^2(1+\log D)
(1+\log B)A_1\cdots A_t,
\tag{11}
\]

where B≥max|b_i| and A_i≥max{D h(α_i),|log α_i|,0.16}. Natural logarithms are used.

Apply (11) to α_1=5, α_2=2, b_1=x, b_2=−y, D=1, A_1=2, A_2=1. All coefficients are nonzero, both algebraic numbers are positive rationals, their heights are log 5 and log 2, and Λ=δ−1 is nonzero. Let B=max{x,y}. A convenient rounded constant is

\[
C=2\cdot10^9,
\]

because

\[
1.4\,30^5\,2^{4.5}\cdot2
<1.4\,30^5\cdot24\cdot2
=1{,}632{,}960{,}000<C.
\]

Thus

\[
\log|\delta-1|>-C(1+\log B).
\tag{12}
\]

This is a proved, unconditional Diophantine approximation theorem. It does not assume any conjecture about prime values or distributions. The enormous constant is adequate for a qualitative obstruction, not a practical H2 search cutoff.

### Sources checked for (11)

- An independent, directly readable rational-number specialization was also checked in M. Ferrari, F. Luca and P. Moree, *On the discriminator of Lucas sequences. II*, MPIM preprint 23-35, **Theorem 7**: https://archive.mpim-bonn.mpg.de/id/eprint/5026/1/mpim-preprint_2023-35.pdf . It states the same negative lower bound for nonzero products of powers of positive rationals minus 1, with B greater than or equal to the largest absolute exponent and the product of rational logarithmic heights. For 5 and 2 these heights are log 5 and log 2, smaller than our chosen 2 and 1. This confirms both the sign and the endpoint convention for B independently of the OCR of the Integers PDF.
- E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Izvestiya: Mathematics 64(6) (2000),1217–1269, DOI https://doi.org/10.1070/IM2000v064n06ABEH000314 . Official bibliographic record: https://www.mathnet.ru/eng/im314 . The original PDF is indexed at https://www.mathnet.ru/links/11696330cc866d273c92c771a63da235/im314_eng.pdf ; its direct fetch repeatedly timed out in this session, so this note does not claim a fresh full-text audit of the original proof.
- The exact explicit positive-real statement used in (11) is printed as **Theorem 4, page 3**, in A. C. García Lomelí and S. Hernández Hernández, *Powers of Two as Sums of Two Padovan Numbers*, Integers18 (2018),A84: https://math.colgate.edu/~integers/s84/s84.pdf . The PDF and page were opened. That paper attributes the theorem to Matveev, with a further reference to Theorem9.4 of its cited book.
- The same form is also given as Theorem2.1 in the research article indexed at DOI https://doi.org/10.1016/j.jnt.2020.05.005 . The indexed theorem text was retrieved; direct DOI opening redirected to an unavailable endpoint. The accessible Integers PDF is the replayable source for the precise bound above.

## 5. The simultaneous-growth obstruction

Combining (9)–(12) proves:

> **Theorem.** Under the actual-solution and source-divisibility hypotheses (3), at least one of
> \[
> \boxed{a\log2<C\bigl(1+\log(a'-a)\bigr)}
> \tag{13}
> \]
> or
> \[
> \boxed{e\log5<C\bigl(1+\log(3(e'-e))\bigr)}
> \tag{14}
> \]
> holds, with C=2·10^9.

In detail, when δ<1, B=y≤a'−a, so (12) and the upper bound in (9) give (13). When δ>1, B<3x≤3(e'−e), so (12) and (10) give (14).

Equivalently, one of the increments must satisfy

\[
a'-a>\exp(a\log2/C-1),
\quad\text{or}\quad
e'-e>\tfrac13\exp(e\log5/C-1).
\tag{15}
\]

This is a restriction on every simultaneously source-divisible exact extension, not on a finite list of exponents.

### Why an argument using only min/max would be insufficient

Combining the two sides of (8) prematurely would give only a statement resembling min(a,e)≲log max(a',e'). That would not rule out pairs with e enormously larger than a. The proof instead keeps the sign: the exponentially small quantity involving a has coefficient bound controlled by a'−a alone, and the quantity involving e has coefficient bound controlled by e'−e alone. No comparison of a and e is needed.

### Bounded multipliers cannot generate an infinite family

Fix finite M,N>1. Suppose a'≤Ma and e'≤Ne, in addition to (3). Then either

\[
a\log2<C(1+\log((M-1)a)),
\]

or

\[
e\log5<C(1+\log(3(N-1)e)).
\tag{16}
\]

Since a linear function eventually exceeds a logarithm, (16) gives computable constants A_M,E_N such that no such pair can have both a>A_M and e>E_N. This assertion concerns arbitrary pairs satisfying the hypotheses, not just a sequence with comparable exponents.

In particular there is no infinite sequence of exact solutions in which every step multiplies a and e by proper odd integers bounded by M and N. Both exponent sequences would tend to infinity, eventually violating (16). Fixed recursions a_i=a_0 m^i, e_i=e_0 n^i with fixed proper odd m,n are included.

This also rules out a proposed iterative construction whose multipliers range over any fixed finite list. It does not rule out arbitrarily sparse steps with unbounded multipliers.

### Combining with the checked fixed-exponent results

One may allow a multiplier to equal 1 at individual steps, provided each step changes the solution and both multiplier sequences remain bounded odd integers. The previously checked `fixed_binary_unique_of_five_source_dvd` prevents a proper step with a unchanged. Thus a increases at every step and tends to infinity. If e changes infinitely often, then e also tends to infinity, and those change steps contradict (16). If e changes only finitely often, the final infinite fixed-e chain contradicts the checked `no_two_successive_odd_steps` once a≥5. Hence there is no such infinite bounded-multiplier chain even when a few, or infinitely many, steps keep e fixed. The fixed-e ingredient is the existing upstream odd-multiplier classification, connected to actual E in `https://github.com/miracleyacchi-lab/open-math-agents/blob/432f47821c9ad3aa3989e6f2561f997cdd35c84a/diagnostics/erdos1052-construction-rigidity-20261130/OddExtensionObstructions.lean`; it is not attributed as a new discovery here.

## 6. Exact small audits of plausible transformations

`construction_attack_probe.py` uses complete trial division and integer products for four illustrative transformations. It verifies the expansion identities and records all collisions. It is not a search for a global bound.

| Starting (a,e) | Multipliers (m,n) | Quotients U,V | Needed incremental charges | Actual charges |
|---|---|---|---|---|
| (2,1), solution60 | (3,3) | 13,21 | (4,2) | (9,0) |
| (2,1), solution60 | (3,7) | 13,13021 | (4,6) | (12,3) |
| (6,1), solution87360 | (3,3) | 4033,21 | (12,2) | (13,2) |
| (18,4), fifth known solution | (3,3) | 68719214593,390001 | (36,8) | (46,5) |

Every one also has forbidden ordinary-prime collisions. For the first transformation, U expands through13→7, V=3·7 visits7 again, and3 is already present in the old solution. These are genuine failures of exact construction, not merely failures of primality of a guessed terminal number.

The last transformation keeps both exponents and both seed-quotients nontrivial; its new ordinary visits overlap the old support at3,7,11,13,19,37,109. This audit helps prevent treating formal source divisibility alone as existence of a solution.

## 7. Where the global problem remains

The theorem does **not** show that every sufficiently large pair (a,e) has a closure collision. Nor does it imply that an arbitrary infinite family contains two solutions with the simultaneous divisibility (3). Divisibility admits infinite antichains, and supports of different solutions need not be nested. A family could also have source-divisible steps whose multipliers grow without bound, consistent with (15).

The original H2 requires one absolute bound on a for **all** eligible solutions, including those possibilities. Closing it still requires a universal closure/abundance obstruction, a theorem forcing suitable ordered pairs from any unbounded family, or a different global argument. No such theorem has been supplied here.

The mathematical result here excludes a substantial class of attempted unbounded constructions using both varying exponents. It does not decide Erdős1052, and it must not be submitted as a proof of the literal H2.

## 8. Formalization boundary

The old/new support monotonicity and the previous fixed-exponent results are already checked in the accompanying `research_construct` Lean modules. For this new argument, the multiplicity expansion, its sourcewise disjoint split, and the Matveev application are written mathematical proofs. There is no new Lean axiom purporting to assert Matveev or H2, no `sorry` proof, and no kernel-acceptance claim for (13)–(16).

No literature-wide novelty claim is made for the logarithmic-form obstruction or these source-exchange arguments.

Independent internal audit: a second research agent checked the multiplicity decomposition, disjointness, stopping-charge identities, positivity of x,y, the sign-specific coefficient bounds, the arithmetic of C=2·10^9, and the bounded-proper-multiplier conclusion. No gap was identified in those steps. This audit is separate from, and does not imply, Lean kernel verification.
