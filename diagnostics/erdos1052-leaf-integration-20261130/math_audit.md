# Independent mathematical audit of the phase 3 research notes

Audit date: 2026-11-30.

Scope: the mathematical statements and quantifiers in
research_phase3/compression_limits.md, five_source.md, and global_graham.md,
together with their exact-arithmetic certificate scripts and JSON outputs.
This audit concerns the paper arguments and their interpretation. Lean
verification has separate build logs; a statement in a Markdown report is
not thereby a checked Lean theorem.

## Outcome and incorporated corrections

I found no remaining mathematical gap in the arguments reviewed below
after these two corrections were incorporated.

1. The elementary product inequality
   \[
   \prod_i(1-x_i)\ge 1-\sum_i x_i
   \]
   requires \(0\le x_i\le1\), not only \(x_i\ge0\). All actual uses
   here have \(\sum_i x_i<1\), so none of the numerical bounds changes.
   Three terms equal to \(4\) would disprove the unrestricted formulation.

2. In the integer-path model, the full root-to-leaf path has cost
   \(2k\), while its maximal chain of unary vertices has cost \(k-1\).
   The terminal leaf contributes \(k+1\). The compression note now uses
   \((k-1)/(3k)^\theta\to\infty\) for the unary-chain target and retains
   \(2k\) for the full-path calculation. Both are linear, so the
   nonimplication for every \(\theta<1\) survives.

The scope and provenance wording has also been corrected:

- Exact-balance applications explicitly use \(a>0,e\ge1\).
- Earlier Theorem C has hypotheses \(a\ge14,e\ge41\). The new
  certificate's coverage of \(a\ge8,e\ge41\) is proved independently
  and is not attributed to that theorem.
- The smooth-grid count includes integer pairs \(h\ge1,t\ge0\),
  including \(t=0\).
- The Graham citation uses the verified primary PDF at
  <https://www.fq.math.ca/Scanned/27-5/graham.pdf>.

## Compression targets and the integer-path family

The implication directions are correct. The vertex and unary-chain
targets are sufficient for the desired aggregate cost estimate. They
are not proved necessary for every possible proof of absolute boundedness.

For a finite forest with \(r\) roots, \(L\) leaves, and \(b\) branching
vertices, \(b\le L-r\). Separating leaves and branching vertices leaves
at most \(L+b\) unary chains. If each separated vertex and each such
chain has weight at most \(B\), then
\[
W\le2(L+b)B\le4LB.
\]
With \(L=O(a^{2/3})\), an estimate
\(W\le C(L+1)a^\theta\) contradicts \(W>a/2\) for all sufficiently
large \(a\) when \(\theta<1/3\). At \(\theta=1/3\), this power
comparison alone gives no such contradiction.

The relaxed integer-path construction is algebraically valid for every
\(k\ge4\) divisible by \(4\):
\[
a=3k,\quad x=2^k,\quad g=x^2-x+1,\quad
q_j=(x^2-x)/2^j+1\quad(0\le j\le k-1).
\]
It satisfies
\[
2^a+1=(x+1)g,\qquad
q_j+1=2q_{j+1}\ (j<k-1),\qquad
q_{k-1}+1=2^{k+1}.
\]
The \(q_j\) are odd integers greater than \(1\), strictly decrease,
and are \(1\pmod5\). The maximum individual cost is
\(k+1\le a/2\); the full path costs \(2k\), and the unary part costs
\(k-1\). With \(A=2^{k-1}\), \(D=2^k-1\),
\[
g+D=A(q_{k-1}+1),\qquad 1\le A\le D<2A.
\]
The additional full-source equation has quotient \(1\), as claimed.

These disprove implications from the stated weaker integer-path
hypotheses. They are not counterexamples to complete prime forests,
exact balance, H2, or absolute boundedness. Already \(k=4\) gives
\(241,121,61,31\), including composite \(121\); the companion factor
\(17\) has \(17+1=2\cdot3^2\). The note correctly preserves this
distinction. It does not establish unboundedness, impossibility of all
elementary methods, or optimality of the individual half-bound.

## Five-source packets and leaves

For \(e=2^s v\), \(v\) odd, \(8\nmid e\), the cases \(s=0,1,2\)
are exhaustive. The base components and costs are correct:

| \(2^s\) | Base component | Leaf | Total 2-cost | Total 5-cost |
|---|---|---|---:|---:|
| 1 | \(3\) | \(3\) | 2 | 0 |
| 2 | \(13\to7\) | \(7\) | 4 | 0 |
| 4 | \(313\to157\to79\) | \(79\) | 6 | 1 |

For a complete collision-free five-source forest, exactly one leaf is
possible precisely at \(e\in\{1,2,4\}\). This does not assume that
such a forest exists for arbitrary exponents. If \(v>1\), the odd
quotient beyond the base packet is greater than \(1\) and is free of
\(5\), so it must supply another ordinary root or violate the
collision-free hypothesis.

For \(B=5^{2^s}\),
\[
B^v+1=\prod_{d\mid v}\Phi_{2d}(B).
\]
Every \(d>1\) packet is greater than \(1\), with valuations zero at
both \(2\) and \(5\). The \(d=1\) packet contains the base ordinary
root. The argument does not assert unconditional pairwise coprimality:
the actual forest's no-collision condition makes the ordinary prime
supplies disjoint. Therefore
\[
r_5\ge\tau(v),\qquad L_5\ge r_5.
\]
For \(e\ge41\), \(v>1\), so \(L_5\ge2\). Combined with
\(L_2\ge3\) and the disjoint source partition this gives
\(L_{\mathrm{total}}\ge3+\tau(v)\ge5\).

The hypothetical two-leaf description is structural, not a
classification of all exponents where two leaves occur. It requires
\(v\) to be an odd prime and the extra cyclotomic packet to be one
prime whose complete unary component is disjoint from the base
component. Neither \(\tau(v)\) nor this description grows with the
size of a prime \(v\). Exact minimum leaf counts for each \(v\)
remain unclassified.

The two displayed Aurifeuillean identities check algebraically.
The positive-source sum of squares supplies no integer factorization
comparable to the displayed negative-source difference of squares.
This limits that specific route; it does not rule out every possible
factorization argument.

The final formal-status paragraph correctly distinguishes the new
Lean results in ExactFiveForest.lean from the paper refinements.
The actual exact-balance forest now has checked \(L_5\ge2\) and
total-leaf consequences under their stated hypotheses. The
\(\tau(v)\) refinement, the source-only converse at the three
small exponents, and the detailed two-leaf quotient description
are not all claimed to be Lean theorems.

## Product cancellation and chain bounds

For an ordinary-prime vertex with children \(q_i\) and
\(p+1=M\prod_iq_i\), \(M=2^h5^t\), \(h\ge1\), put
\[
\rho(p)=\frac{M\prod_i(q_i-1)}{p-1}.
\]
For an internal vertex, \(0<\rho(p)\le1\), with equality exactly
when there is one child and \(M=2\). Indeed,
\[
p-1-M\prod_i(q_i-1)
=M\left(\prod_iq_i-\prod_i(q_i-1)\right)-2.
\]
The bracket equals \(1\) for one child and exceeds \(1\) for
two or more ordinary-prime children.

Unique parentage gives the exact cancellation
\[
\prod_{p\in P}\frac{p+1}{p}
=\prod_{g\in G}\left(1-\frac1g\right)
 \prod_{\ell\in\mathcal L}\frac{\ell+1}{\ell-1}
 \prod_{p\ \mathrm{internal}}\rho(p).
\]
Strictness after dropping all root factors requires a nonempty
forest. The logarithmic version uses the applicable elementary
logarithm inequalities. It supplies no fixed positive charge per
root or branching vertex; the deficits may tend to zero.

All vertices assigned to the same least descendant leaf lie on
that leaf's unique ancestor chain. For this chain,
\(q_i\ge2^i(\ell-1)+1\), and
\[
\prod_{i=0}^n\left(1+\frac1{q_i}\right)
\le\frac{2^n(\ell+1)}{2^n(\ell-1)+1}
<\frac{\ell+1}{\ell-1}.
\]
Thus the stated \(\kappa\) majorant telescopes correctly.

The pure and mixed geometric sums were checked. In particular,
\[
\sum_{\substack{h,t\ge1\\h+t\ \mathrm{odd}}}
2^{1-h}5^{-t}=\frac7{36}.
\]
Together with the pure-leaf estimate this gives \(12288/6815\)
when leaf \(3\) is absent. Bounds that allow leaf \(3\) remain above
\(2\), so they do not themselves prove a global contradiction.
The report states this limitation.

## Prefix count and exact certificate

The prefix is descendant-closed, and
\(J_B=r_B-r_B^{\mathrm{src}}\ge0\) counts its vertices whose actual
parent is above the cut. Large vertices can be covered by upward
chains from boundary vertices or leaves above the cut. The tail
\[
S_B=\sum_{\substack{h\ge1,t\ge0\\2^h5^t>B+1}}
\frac2{2^h5^t}
\]
has the stated finite-sum plus geometric-tail formula. Every use
of \(1/(1-S_B)\) has \(S_B<1\).

I inspected global_graham_check.py and independently recomputed
the exact product from global_graham_check.json. Its recursive
enumeration includes every prefix satisfying the specified
successor factorization, disjointness, and source-\(13\)
conditions. Inclusion of extra prefixes only weakens the
upper bound. The least-leaf path rule matches the chain
partition, with at most one upward extension per assigned
prefix group. Including unused eligible leaves is safe because
the added factors exceed \(1\).

At \(B=10000\) there are \(14\) eligible leaves and
\[
S_B=\frac{24029}{12800000}.
\]
The final exact bound recomputes as
\[
\frac{
3136268133716302071891208272617213808947560626439546460546157464518656
}{
1576336628755632609521909531163526172939986686434932053089141845703125
}
=1.98959288041925827265\ldots
<1.98959288042<\frac{199}{100}.
\]
The displayed decimal is a valid upward rounding. The exact
comparison \(R(8,41)>199/100\), and monotonicity in both positive
parameters, justify the stated exclusion. Requiring \(13\) to
be a genuine source is material; the unrestricted certificate
does not prove the same conclusion.

## Smooth-leaf capacity

For integer pairs \(h\ge1,t\ge0\), \(h+2t\le w\), the count is
\[
N(w)=\left\lfloor\frac{(w+1)^2}{4}\right\rfloor.
\]
Distinct leaves give distinct pairs by unique factorization.
For the nondecreasing weights \(w_i\), this implies
\(w_i\ge2\sqrt i-1\), hence
\[
W\ge\frac43L^{3/2}-L.
\]
Each actual prime leaf has weight at least \(2\), so
\(L\le W/2\). Consequently
\[
L^3\le\frac{81}{64}W^2.
\]
The constant, exponent, and substitutions of the applicable
full-forest and binary-forest budgets are correct. The improved
constant does not change the \(2/3\) exponent.

## Limits of the conclusions

The audited reports establish the stated finite-forest
identities, conditional structural exclusions, one-leaf
classification, and packet lower bounds, with the formal
status distinctions above. They do not determine the exact
minimum of \(L_5\) for every \(v\), prove a sublinear cost bound
for complete prime forests, bound \(a\) absolutely, or solve
the original H2. The relaxed integer-path family does not
disprove any of those statements.
