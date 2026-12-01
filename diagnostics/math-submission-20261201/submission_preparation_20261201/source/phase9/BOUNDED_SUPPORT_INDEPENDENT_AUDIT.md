# Independent audit: bounded leaves and fixed affine-intercept support

Date: 2026-11-30 (JST).

Audited file:
`phase8/task1/BOUNDED_LEAF_INTERCEPT_SUPPORT.md`.

**Conclusion: the conditional paper theorem is valid as stated.** It
proves finiteness of actual ExactData triples when both the total leaf
count and one common finite prime support for all positive canonical
intercepts are fixed. It does not prove the intercept-support hypothesis
from a leaf bound, and it does not resolve original H2.

## 1. Finite combinatorial and arithmetic input

The canonical skeleton contains precisely the branch vertices and leaves.
Each retained vertex has one incoming maximal unary segment, including a
possibly empty root or branch-child segment. Thus N=L+B<=2L0-1. Bounding
N bounds the number of graph shapes and source colourings. Prime labels
are not shape parameters. Empty segments have fixed A=1,beta=0 and are
classified by a finite zero pattern; zero is never put into a unit group.

All nonempty-segment intercepts are positive. The hypothesis makes their
prime factors lie in one fixed finite set after adjoining 2,5. The common
coordinate group therefore has fixed finite rank. The exact cap on c,
the five-adic valuation of 2^a+1, permits a finite union over c=0,1,2,
so all polynomial coefficients remain fixed.

Both complete source equations are retained. Each prime node label is
recursively eliminated into a polynomial in smooth multipliers, terminal
values, and intercepts. Ordinary prime labels are never asserted to be
S-units. This is essential: otherwise the claimed ambient rank would be
unjustified.

## 2. The ESS step correctly treats degeneracy

At each actual solution, every nonzero-coefficient monomial is nonzero.
A finite zero sum can be partitioned into minimal nonempty vanishing
blocks. Such blocks have at least two terms. After choosing a reference
term, each block yields a unit equation with fixed nonzero coefficients
and no nonempty vanishing subsum on its left. This exactly matches ESS
nondegeneracy.

The paper correctly uses the direct-product rank
(2+|S|)(|B|-1), not the rank of a single coordinate group. Blocks of size
two already fix their sole ratio; larger blocks are covered by ESS.
There are finitely many partitions and finitely many ratio vectors for
each, hence finitely many simultaneous templates for the two sources.
This proves ratio finiteness only; the argument does not incorrectly
infer that all scalar coordinates are already finite.

The primary theorem was independently reopened at
https://arxiv.org/pdf/math/0409604, first two printed pages. The paper's
Theorem 1.1 applies in characteristic zero to a finite-rank subgroup of
a coordinate-wise multiplicative group, and bounds its nondegenerate
solutions. Its definition of nondegeneracy agrees with the minimal-block
condition used here. The ambient rational group may be embedded in C.

## 3. Interpolation preserves the equations for all real times

Two points in a common template have the same within-block monomial
ratios. Along positive multiplicative interpolation, the logarithmic
slope of each ratio is the logarithm of its endpoint ratio change, hence
zero. Every block therefore remains a common monomial times its original
zero sum for every real t. Both source polynomials vanish for all real t.

No rank theorem, torus-closure theorem, or integrality of intermediate
points is assumed. The proof needs the complete real line, not merely
the closed interval between the endpoint solutions. This requirement is
met by the exponential definition of the interpolation.

## 4. Positivity propagation is sound

Each source's root product is positive for all t. Consequently no root
factor vanishes. The factors are continuous and positive at t=0, so the
intermediate value theorem prevents sign changes on any finite interval.
Every root is therefore positive for all real times. An empty root set
simply fixes its corresponding source coordinate and causes no gap.

From q=Az-beta, A>0, beta>=0, one gets z=(q+beta)/A>0. A branching
identity z+1=M product(q_child) then gives a positive child product.
Every child is continuous, nowhere zero, and initially positive, so the
same argument propagates positivity through the entire finite skeleton.
The argument does not require the interpolated labels to remain primes.

## 5. Bottom-up rigidity and source exponents

A positive exponential monomial minus 1 cannot stay positive on the
whole real line unless its slope is zero. Thus each terminal W and bottom
leaf value z is constant. At a nonempty unary segment, q is the difference
of two positive exponential monomials; positivity for all real times
forces their slopes equal. The top value q is then a positive monomial.
Empty segments already have q=z.

At a branch, the already monomial child values make M product(q_child)
a single positive monomial. Positivity of z=M product(q_child)-1 forces
its slope to vanish, hence z is constant. This closes the bottom-up
induction without assuming that the top values are constant.

The product of the source-root monomials is again one positive monomial.
Each source identity equates it to another positive monomial plus 1.
The elementary rigidity argument forces both slopes to vanish. Hence X
and Y, and therefore a and e, are identical at the two actual endpoints.
One template supplies at most one exponent pair.

## 6. Finiteness and the precise remaining obstacle

Finite templates give finitely many exponent pairs. For a fixed pair,
every vertex lies below one of the fixed complete source primes by strict
descent, so only finitely many finite prime supports P are possible.
Thus triples (a,e,P), and their exception counts K, form a finite class.

This establishes the stated necessary escape condition J(P_j)->infinity
for actual bounded-leaf sequences with max(a_j,e_j)->infinity. It does
not establish an effective height cutoff from ESS's solution-count bound.
The hypothesis that all positive intercepts have fixed prime support is
still additional and unproved in H2. Both qualifications are retained
correctly in the audited draft.

No mathematical correction was required. The full ESS-based finiteness
result remains a paper theorem; checked analytic helper lemmas are not
represented as a full Lean formalization of ESS or the entire argument.

## 7. Audit of the nine analytic Lean helpers

`phase8/root/PositiveMonomialRigidity.lean` was read in full, together
with its successful check log. Its nine audited declarations match the
paper's Sections 4--7:

* `continuous_positive_of_nonzero` and
  `factors_positive_of_nonzero_product` use initial positivity and
  nonvanishing for every real t, together with continuity. They conclude
  positivity for every real t, not merely between the endpoints.
* `positive_difference_slopes_equal` proves that an everywhere positive
  difference of positive exponential monomials must have equal slopes.
  It tests the exact real time where unequal slopes would give equality.
* The constant, minus-one, and unary wrappers preserve the positive
  amplitude needed by the bottom-up skeleton induction.
* `source_monomial_slopes_zero` permits any positive constant on the
  source's additive side. Its equation and positivity are quantified
  over the whole real line, and both source slopes are proved zero.
* `equal_endpoint_ratios_slopes_equal` takes the correctly
  cross-multiplied endpoint-ratio equality and derives equality of
  exponential slopes. Its nonzero amplitudes suffice; the paper uses
  the stronger positive-amplitude case.
* `zero_sum_block_preserved` factors out one common exponential slope
  from a finite zero sum and proves vanishing for every real t.

All nine displayed axiom reports contain only the permitted standard
axioms. These helpers do not state ESS or the canonical-skeleton-to-template
construction as axioms. The overall finite template argument remains
paper-level. In particular, the helpers do not hide an assumption that
interpolated prime labels stay integral or prime.

## 8. Additional one-source and equivalence corollaries

The added fixed-positive-D one-source version follows from the same
proof, using one complete source and retaining actual positive vertex
values at the endpoint. Initial positivity of q_v,z_v is required for
sign propagation; positivity of the scalar coordinates alone should not
be substituted for it. This is automatic for the original actual prime
skeletons. The requested wording clarification has been applied: the
one-source statement now explicitly requires every recursively defined
vertex q_v,z_v to be positive at each admissible solution.

The added equivalence between uniform K and uniform J bounds under a
fixed leaf bound is sound. The reverse implication follows from the new
fixed-support finiteness theorem. The forward implication uses the prior
fully checked exponent cap and the elementary chain inequality
beta<A<q. All vertices lie below a complete source root, hence
J<=5^(A(L0,K0))+1, with zero intercepts handled by the stated J=1
convention. `InterceptPrimeCap.lean` was read in full; its four helpers
state the affine and source-height inputs explicitly, and its successful
axiom log was checked. It does not claim the remaining skeleton attachment
is already part of those arithmetic lemmas.

The sequence version K(P_j)->infinity iff J(P_j)->infinity also has the
correct full-divergence quantifiers. For the first direction, each fixed
J cutoff bounds K by finiteness. For the reverse direction, each fixed
K cutoff bounds J by the explicit formula. This is stronger than saying
the two quantities are merely unbounded on some subsequences, and the
paper proves the stronger statement correctly.
