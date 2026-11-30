# One-solution cuts, retained source precision, and a finite certificate target

Date: 2026-11-30. This is a proof-route analysis, not a proof of H2. In
particular, neither the finite certificate in Section 4 nor the compression
lemma in Section 6 has been obtained. Every contradiction proved below is
conditional on an explicitly stated certificate or new estimate.

## 1. The full equation and what a cut must retain

Write

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Here a,e are positive, P is a finite set of distinct primes other than 2
and 5, and the original H2 exponent conditions are retained. The exact
target is saved in `research_construct/target_H2.txt`. No new congruence
condition is added in this note.

In the complete successor forests D2,D5, put

\[
c=v_5(2^a+1),\quad H_i=\sum_{p\in D_i}v_2(p+1),\quad
T_i=\sum_{p\in D_i}v_5(p+1),
\]

\[
X=c+T_2=e-T_5,\qquad Y=H_5,\qquad a=H_2+Y.
\]

The source identities and bounds are

\[
(1+2^{-a})F(D_2)=5^X/2^Y,
\quad (1+5^{-e})F(D_5)=2^{Y+1}/5^X,
\tag{1}
\]

\[
2^Y<5^X<2^{Y+1},\qquad 2X\le Y<3X,\qquad
F(P)=\frac2{(1+2^{-a})(1+5^{-e})}. \tag{2}
\]

These use *all* roots of the sources. The complete source product cannot
be replaced by an eligible root or by selected components. PR #42's
(a,e)=(6,43) example and the relaxed forests in
`research_resolution/rigidity_attack.md` show why matching local budgets
or root eligibility does not repair that omission.

PR #49, Section 5, gives an exact warning. After a pure part has been
separated and an incomplete removed part has been replaced by a fixed
core, its integers satisfy

\[
2^T E=DG+1.
\]

When the removed remainder is nonempty, D is positive, and the new error
is greater than 2^{-(m+W)}, not merely the original whole-source error
of order 2^{-a}. No argument below transfers the original error to such
a fixed target.

## 2. A source-preserving cut and its exact height cost

For an integer B>=3, let

\[
S=D_2\cap\{p:p\le B\}.
\]

This is downward closed, because every ordinary child of p is smaller
than p. If R(S) is its root product and h,t its stopping budgets, exact
cancellation gives the reduced fraction

\[
F(S)=2^h5^t/R(S). \tag{3}
\]

Its numerator and denominator are coprime: the denominator has only
ordinary primes. Let L be the number of leaves of D2. Each component of
S has a distinct actual leaf of D2, so R(S) has at most L prime factors,
all at most B. Since F(S)<2,

\[
\operatorname{height}(F(S))
\le \log R(S)+\log2\le L\log B+\log2. \tag{4}
\]

Here height is logarithmic rational height. There is also the bound

\[
\log R(S)\le R_B(J_B+1)\log B=O((\log B)^3), \tag{5}
\]

where R_B=floor(log2(B+1)) and
J_B=floor(log5((B+1)/2)). Indeed a leaf of S is a genuine leaf, hence
is 2^u5^v-1, and there are at most R_B(J_B+1) such leaves at most B.

The exact logarithmic form associated with this cut is

\[
\Lambda_B=X\log5-Y\log2-\log F(S)
=\log(1+2^{-a})+\log F(D_2\setminus S)>0. \tag{6}
\]

Thus its nonvanishing is known, its target is the actual one, and no
moving source cofactor has disappeared.

There are two available upper estimates:

\[
0<\Lambda_B\le 2^{-a}+2L/B,
\quad
0<\Lambda_B<2^{-a}+\Delta(B). \tag{7}
\]

The second bound is **already proved in PR #44, Section 6.2**:

\[
\Delta(B)=\frac{2R_B(J_B+1)}B+
\frac{8(J_B+1)}{B+1}+5^{-J_B}
=O((\log B)^2/B). \tag{8}
\]

It is independent of a,e, both budgets, and all root and leaf counts.
The proof retains one child at every nonleaf, partitions the forest into
one chain per original leaf, and sums over *all* possible leaves
2^u5^v-1. This is not a new result of the present note.

### Why the ordinary three-logarithm estimate does not close this cut

The standard rational specialization of the logarithmic-forms estimate
used in `research_resolution/construction_attack.md`, Section 4, would
give a lower bound with an exponent of the scale

\[
-C(1+\log a)\bigl(1+\operatorname{height}(F(S))\bigr).
\tag{9}
\]

This follows because X,Y<=a and the other two bases are the fixed
rationals 5 and 2. Constants and the conversion between multiplicative
and additive logarithmic forms do not change this comparison. If S is
empty one uses only two bases, but then the upper error is the entire
binary forest, which has not been shown small.

Using (5), (9) is of scale exp(-C log(a)(log B)^3), whereas (7)-(8)
give an upper error of scale (log B)^2/B. Taking B large does not force
the upper bound below the lower bound. Using (4) gives the same failure
with the factor L log(a). For a cut containing the entire forest,
the denominator has height of order a, and the remaining 2^{-a} error
is still not smaller than the generic exp(-C a log a) lower bound.

This is a failure of these estimates to yield a contradiction; it is
not a theorem that every possible application of logarithmic forms
must fail. A successful version needs an additional structural bound
on the *actual* retained denominator or an arithmetic exclusion of its
possible values.

## 3. Uniform tail control does give a finite verification interface

The useful consequence of PR #44 for the present task is not another
limit classification. For one actual finite P, put

\[
C=P\cap\{p:p\le B\},\qquad \delta=\Delta(B)<1.
\]

The same estimate, applied to the complete forest P, gives

\[
F(C)\le F(P)<\frac{F(C)}{1-\delta}. \tag{10}
\]

The upper bound follows, for example, from
sum_{p>B}1/p<delta and exp(delta)<=1/(1-delta). All quantities on the
right of (10) are rational. For a>A and e>=41, the *full* balance gives

\[
F(P)\ge L_A:=
\frac2{(1+2^{-(A+1)})(1+5^{-41})}. \tag{11}
\]

Equations (10)-(11) retain the effect of every omitted prime as an
explicit positive error interval. Both source exponents remain in the
exact equation before the monotone lower bound is taken. No source
factor is treated as 1 and no fixed-e hypothesis is introduced.

## 4. An explicit finite certificate that would prove H2

This is a stronger, finitely checkable target, **not an obtained
certificate**.

Choose integers A>=1 and B>=3 with delta=Delta(B)<1. Let Q_B be the
finite set of primes <=B other than 2 and 5. Choose M divisible by:

- the periods ord_{q^2}(2) and ord_{q^2}(5) for all q in Q_B;
- every modulus occurring in the original H2 exponent restrictions.

The first periods exist because q is coprime to both bases. Residues
alpha,beta modulo M determine, for every q in Q_B, whether q divides
each source and whether q^2 divides it. They also decide all of the
original congruence and divisibility filters.

Consider every finite state (alpha,beta,C), with C a subset of Q_B,
passing the following tests:

1. Alpha,beta satisfy the original periodic H2 filters.
2. No q^2 divides either source at these residues, and no q divides both
   sources.
3. Every q in Q_B dividing a source belongs to C.
4. For p in C, all ordinary factors of p+1 belong to C, with
   multiplicity one.
5. For each q in C, its total number of known supplies

   \[
   \lambda_q=1_{q\mid2^\alpha+1}+1_{q\mid5^\beta+1}
   +\sum_{p\in C}v_q(p+1)
   \]

   is at most one. If lambda_q=0, record a required incoming edge
   from an as-yet unknown parent greater than B.

The powers in these tests are evaluated modulo q^2. A residue zero
represents a positive exponent divisible by M, as usual. The q=5
source valuation is not silently fixed: this coarse state class leaves
it unspecified, so it is a relaxation. It can later be refined by a
separate c-register. Source labels for the components, current 2/5
budget charges, and proven endpoint constraints can also be retained
to reject additional states, provided each rejection is justified for
every completion.

Every actual full E with a>A and the H2 hypotheses projects to one of
these states. In particular, every small root not supplied by a small
parent or a source is explicitly an open boundary vertex. It is *not*
declared to be a free source root and is not dropped from the state.

The proposed certificate is the following finite statement:

> **Finite core gap certificate.** For every state passing tests 1-5,
> either F(C)>=2 or F(C)/(1-delta)<L_A.

**Sufficiency proof.** Assume one actual solution with a>A. Its state
passes the tests. The first alternative contradicts F(C)<=F(P)<2.
The second contradicts (10)-(11). Therefore no such solution exists,
and the same A bounds a in every H2 solution. Nothing in the argument
depends on e being bounded, on |P|, or on comparison with another
solution. QED.

The certificate is a finite conjunction of exact integer comparisons
after denominators are cleared. An exhaustive enumeration could be
replaced by a compressed branching proof whose branches provably cover
all states. Its practicality is another question: the modulus and
number of possible states are enormous, and a uniform certificate has
not been found.

### Why this is a new obligation rather than a disguised assertion of H2

The quantified objects in the certificate are a specified **finite**
set of local states, most of which need not extend to an actual
solution. Their definition does not contain E or the claim a<=A.
A single locally admissible state in the remaining interval falsifies
the proposed certificate for these A,B, even if that state is globally
impossible. Thus this is a genuinely stronger sufficient condition;
its necessity is not claimed.

This also identifies how failure should be handled. A surviving state
is not evidence for an unbounded family. It tells us precisely which
open incoming edges or source cofactors need additional arithmetic
control. The counterforests of the earlier work predict that coarse
state relaxations can survive.

### Why rationality alone cannot supply the certificate

For a nonempty closed core with F(C)<2, writing F(C)=2^h5^t/R gives

\[
2-F(C)\ge2/R.
\]

But R can have logarithm of scale (log B)^3 under the general bound
(5), while the allowed tail is of scale (log B)^2/B. The generic
integer gap is much smaller than that allowed tail. To prove the finite
core gap systematically requires additional arithmetic restrictions,
not merely clearing denominators or citing compactness.

## 5. An exact internal state for strengthening a failed certificate

The following identity was derived in parallel by the main agent and
is included to make the role of retained cofactors explicit.

Choose a binary-source root p_0 and put

\[
R_0=5^c\prod_{\substack{r\text{ binary root}\\r\ne p_0}}r,
\qquad A_0=a,\qquad D_0=1.
\]

Thus R_0 p_0=2^{A_0}+D_0 is the entire binary-source equation.
For a chosen downward path, write

\[
p_i+1=2^{h_i}5^{t_i}s_i p_{i+1},
\]

where s_i is the product of **all** side children. Then define

\[
R_{i+1}=R_i5^{t_i}s_i,\quad
A_{i+1}=A_i-h_i,\quad
D_{i+1}=(D_i+R_i)/2^{h_i}. \tag{12}
\]

As long as the step lies in the actual binary forest, A_{i+1}>=Y>=1:
the path spends only part of H2=a-Y. Direct substitution proves

\[
R_{i+1}p_{i+1}=2^{A_{i+1}}+D_{i+1}. \tag{13}
\]

In particular D_i,R_i are odd positive coprime integers and

\[
h_i=v_2(D_i+R_i). \tag{14}
\]

For (14), the new right side of (13) has even first term and odd
left side; hence D_{i+1} is odd. Coprimality follows because a common
odd divisor of R_i,D_i would divide 2^{A_i}. The cofactor R_i
retains all other roots, all removed 5 charges, and all side children.

Equations (12)-(14) are suitable exact registers for a completion
certificate. They forbid replacing the other roots by a fixed target.
They do **not** prove contraction: R_i may grow with a and with the
discarded subtrees, and the normalized update

\[
\frac{D_{i+1}}{R_{i+1}}=
\frac{D_i/R_i+1}{2^{h_i}5^{t_i}s_i}
\]

can keep very small defects without violating positivity. A useful
certificate must prove a further bound on these states, or force a
collision, before declaring a long path impossible.

## 6. A second precise target: compressed weighted cost

This target is useful for specifying the strength a local path theorem
must have. It is not a substitute for proving that theorem.

Set K=H2+2T2. Existing results give

\[
K\le a,\qquad L_2^3\le8a^2. \tag{15}
\]

Conversely, from Y<3(c+T2),

\[
a< H2+3T2+3c\le\tfrac32K+3c. \tag{16}
\]

There is no need to depend on a separate exclusion giving c<=1. LTE
gives c=0 unless a=2s with s odd, and otherwise

\[
c=v_5(4^s+1)=1+v_5(s)\le1+\log(a)/\log5. \tag{17}
\]

Consequently, absolute constants C>=1,d>=0 and a0 for which every
actual solution with a>=a0 satisfies

\[
K\le C(L_2+1)(1+\log(a+1))^d \tag{18}
\]

would imply an absolute bound on a. Indeed (15)-(18) give

\[
a<\frac92C a^{2/3}(1+\log(a+1))^d
 +3+\frac{3\log a}{\log5},
\]

whose right side is o(a). This deduction is uniform in e and support
size. More generally a cost estimate of order
(L_2+1)^gamma times a fixed power of log(a+1) suffices whenever
gamma<3/2. The exponent 3/2 is the precise barrier from the known
cubic leaf bound.

For d=1 there is an elementary explicit bound. Using
1+log(a+1)<=5a^{1/6}, log(a)<=3a^{1/6}, and log5>1 yields

\[
a<\tfrac{45}{2}C a^{5/6}+12a^{1/6}
\le35C a^{5/6},
\]

so a<(35C)^6. Taking the maximum with a0 handles the initial range.

What must produce (18)? Contracting unbranched paths leaves O(L2)
branching positions, but this alone is insufficient: both the charge
on one vertex and the length of an unbranched path can grow. A local
theorem must limit the *total* cost of long blocks, with side branches
and the exact source cofactors charged once. Formula (12) gives a
source-preserving state in which such a collision or potential
argument can be sought. Merely asserting that every block is short,
or inferring it from an individual descendant valuation bound, leaves
the main problem unproved.

## 7. Recommended use of these routes

The source-preserving cut (6), tail interval (10), and finite certificate
in Section 4 give a concrete verification interface for a single huge
solution. The next genuinely decisive task is a uniform exclusion of
the surviving small-core states with open incoming edges, using retained
source cofactors such as (12), or a local quantitative theorem strong
enough to imply (18). Either would force a contradiction inside one
solution.

At present no such exclusion or compression theorem has been proved.
The exact interfaces clarify the missing work and the needed strength;
they do not close H2 or establish an unbounded family.

### Source files consulted

- `research_construct/target_H2.txt`: original H2, unchanged.
- `research_construct/construction.md`: full balance and limitations of
  single-prime extensions.
- `research_resolution/construction_attack.md`: two-solution theorem and
  the logarithmic-form estimate; it is not used as a one-solution proof.
- `research_resolution/rigidity_attack.md`: countermodels for relaxed
  source eligibility and forest constraints.
- `research_previous/source_budget_audit.md`: source identities, leaf
  bounds, pointwise valuation bounds, and their exact limitations.
- `research_single_solution/pr_snapshots/pr44_ERDOS1052_FIXED_E_LEAVES_ROOTS_AND_CHAIN_LIMIT_20261129.md`,
  Section 6.2: already established uniform tail bound (8).
- `research_single_solution/pr_snapshots/pr49_ERDOS1052_FINITE_PRECISION_AND_ODD_SOURCE_BUDGET_20261129.md`,
  Section 5: exact precision-loss identity and its actual-solution control.

These local notes are mathematical research records. The finite certificate
theorem and path registers are not claimed checked in Lean. A separate
elementary closing adapter was subsequently formalized, as follows.

## 8. Checked conditional closing adapter

`ConditionalCompression.lean` proves, for real variables, that

\[
\begin{gathered}
r\ge1,\quad a=r^{12},\quad L,C\ge0,\quad a/2<W,\\
L^3\le8a^2,\quad W\le C(L+1)r^3
\end{gathered}
\quad\Longrightarrow\quad a<(6C)^{12}. \tag{19}
\]

The calculation is L<=2r^8, then L+1<=3r^8, then
r^12<6Cr^11, so r<6C. It also checks the elementary budget implication
a=H+Y, H>=0, Y<3(c+T), 12c<=a => a/2<H+2T, and the upper bound
H+2T<=a when 2T<=Y.

Five declarations were compiled into a fresh output directory using Lean
4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. All
printed transitive axioms are exactly `propext`, `Classical.choice`, and
`Quot.sound`. The log and source hash are recorded in
`ConditionalCompression.check.log` and
`ConditionalCompression.verification.json`.

In (19), the missing forest estimate remains an explicit hypothesis.
Neither it nor the original H2 is asserted by the Lean file. The exponent
r^3=a^(1/4) is an allowed cost factor for this adapter; the logarithmic
cost target (18) would be stronger eventually, after fixing its constants.

## 9. Checked frontier algebra

`InternalDefect.lean` contains five additional checked integer-algebra
declarations. For Q=Rq, q+1=MC, target=M targetNext, and

\[
\delta=\mathrm{target}-Q,\qquad
\delta'=\mathrm{targetNext}-RC,
\]

the exact recurrence is

\[
\delta=M\delta'+R.
\]

If M>=2, R>=1 and delta'>=0, then delta'<delta and R<=delta.
For M>=2, delta'=0 is equivalent to delta=R. All the displayed
definitions and positivity hypotheses occur explicitly in the theorem
statements. The binary-source identity (13) is checked separately by
cancelling the nonzero power 2^h.

The deficit delta in this section is not the binary-source residual D
from Section 5. In particular, strict decrease of delta does not assert
strict decrease of D and by itself gives no absolute bound on the initial
source size. The graph interpretation and any uniform bound on chain
length remain additional work.

The fresh compilation log and metadata are `InternalDefect.check.log`
and `InternalDefect.verification.json`. Each printed axiom set is again
exactly `propext`, `Classical.choice`, `Quot.sound`.
