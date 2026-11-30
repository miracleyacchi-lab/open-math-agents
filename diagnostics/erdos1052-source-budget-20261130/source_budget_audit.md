# Independent source-budget and leaf-count audit

2026-11-30. Audited `branching_budget.md` and `multiple_rays.md` against their
definitions and the exact balance. No fatal mathematical error was found in
the statements audited below. The complete H2 remains unproved.

## 1. Assumptions and source partition

Use a,e>=1 and a finite set P of distinct odd primes excluding 5. The balance
forces successor closure, ordinary squarefreeness, unique parents, and
disjoint descendant forests of the two sources. Every ordinary vertex lies
under exactly one source. Cancellation inside each forest therefore gives
the two exact source product identities, with no omitted ordinary factors.
The five source has valuation exactly one at 2. The binary source can contain
5^c, and this factor must be included in X=c+T2.

The source-side inequalities are strict because 1+2^(-a)>1 and
1+5^(-e)>1, even when a descendant forest is empty. Thus
2^Y<5^X<2^(Y+1), X>0, 2X<=Y<3X, and the stated floor formula are valid.

The augmented set {5^e} union D5 is disjoint: 5^e is not an ordinary prime
different from 5. Its cardinality is at most Y+1 because every ordinary
prime contributes at least one to v2(p+1). The greedy rational-product proof
allows repeated list entries, so its application to a finite set is valid.

## 2. Audit of L2^3<=8a^2

The weighted budget is H2+2T2<=a. A binary leaf corresponds injectively to
(h,t) with h>=1,t>=0 and p=2^h5^t-1. Injectivity uses both distinctness of
the leaf primes and unique factorization.

For L=L2>0, a>=L>0. If b leaves have h+2t>2a/L, then

    a >= sum weights > b*(2a/L),

so b<L/2. More than L/2 leaves lie in the stated rectangle. Its integer-point
count is at most floor(2a/L)(floor(a/L)+1), including the t=0 boundary.
Hence L^3<4a^2+4aL<=8a^2; the displayed non-strict bound is conservative.
For L=0 no division is used and the conclusion is immediate.

The forest identity branching_excess=L2-root_count is valid with the adopted
orientation (edges point toward smaller children). Branching-vertex count is
also at most branching excess. None of these quantities is thereby absolutely
bounded: the upper bound still depends on a.

## 3. Audit of the mixed-leaf bound

For r>0 mixed leaves, h,t are both positive. In particular H2,T2>=r>0.
Fewer than r/3 violate h<=3H2/r, and fewer than r/3 violate t<=3T2/r.
The union of the two bad sets has size less than 2r/3, so the intersection
contains more than r/3 pairs. There is no independence assumption here.

The intersection has at most floor(3H2/r)floor(3T2/r) integer points, since
both coordinates start at 1. This proves r^3<27H2T2 and hence the stated
weaker r^3<=27H2T2. From 2T2<=Y and a=H2+Y,

    8H2T2 <= 4H2Y <= (H2+Y)^2=a^2.

Therefore 8r^3<=27a^2 is valid. For r=0 it is immediate. Pure Mersenne leaves
have distinct exponents at least 2, giving the separate sum bound
s(s+3)<=2H2. The resulting L2 bound is correct, including its constants.

## 4. Explicit exponent bound and small X

In the greedy proof, every unfinished remainder is strictly greater than 1,
so its unreduced numerator minus denominator is a positive integer. No
lowest-terms assumption on N/D is needed. The case x<=r is handled separately
before division by x-r. Induction gives the claimed strict list estimate.

For X>=1, 3X+1<=5^X, so C=(Y+1)(5^X+1)+1<=5^(2X). Application to the
augmented five-source set yields e<=2X*2^Y, and therefore e<=a*2^a using
2X<=Y<=a. The finite-set/non-strict constant and the numerical application
have subsequently been independently checked in Lean; the prose now states
the verified scope accurately.

For X=1,2,3, the exact brackets force Y=2,4,6 respectively. With 8∤e the
three exponent classes exhaust all positive e. The forced five-source
subtrees have costs 2,4,6. If a forced subtree uses all of Y, there can be no
additional ordinary vertex, since every such vertex costs at least one.
The product caps exclude the other exponent classes exactly as written.
Thus (X,e)=(1,1),(2,2),(3,4) are the only possibilities with X<=3.
This is a necessary source classification, not a claim that all three extend
to full solutions. In the actual H2, e>=41 therefore implies X>=4.

## 5. Terminal-product estimate

For a nonempty parameter set, K is its largest integer parameter, so
e>=8K^2+2K is available for that actual parameter. Distinct primes give
distinct parameters. Enlarging the product to all k=1,...,K is safe.
The strict inequality 16^K<25^K needs K>=1, which is explicitly the nonempty
case. The inequality 4K^2+6K<=8K^2+2K holds for K>=1. The empty product case
uses e>0 separately. Thus T^4<5^e and the derived 11^h<2B are sound.

## 6. Limits and the missing multiple-ray step

The limiting-ray argument in `multiple_rays.md` explicitly assumes an
absolute leaf bound L along the sequence. Then the tail 2L/B is uniform in
the sequence, so membership and source-label stabilization legitimately give
product convergence. The sublinear bound L2<=2a^(2/3) alone cannot replace
that hypothesis: its right side grows with a, so it does not provide that
uniform tail estimate at a fixed cutoff.

With fixed e, the entire five-source closure is fixed; thus X,Y and the
binary-source limiting product are rational. With e->infinity, however,
X,Y->infinity and the source products converge to tau and 2/tau, where
tau=lim5^X/2^Y need not be rational. Individual source rationality must not
be inferred from the rationality of the full limiting product. The note
retains this distinction correctly.

Finite leaf count gives a finite union of upward paths; after finitely many
branch vertices, different nonmerging infinite paths are disjoint rays.
For bounded e only finitely many vertices have positive five charge, so those
infinite ray tails are purely dyadic. The denominator and single-ray
irrationality arguments stated in the note then apply.

## 7. Combination with the descendant valuation bounds

The newly checked bounds from `DescendantValuationBound.lean` give

    p in D5: 2*v5(p+1)<e whenever v5(p+1)>0,
    p in D2, a>=4: 2*v2(p+1)<=a.

They restrict individual charges, whereas the leaf estimates count distinct
terminal parameter pairs. Neither kind of inequality bounds the number of
small-charge vertices along a chain. Thus their combination does not yet
exclude two arbitrarily long prime paths.

One small consequence is that if e>=a then D5 contains at least two vertices
with positive five charge. Indeed X<=a/2<=e/2, so T5=e-X>=e/2, while no
single vertex can supply that amount. This does not imply two different rays:
the charged vertices can lie on one path.

The latter warning has a concrete prime-valued example:

    50527 -> 1579 -> 79,
    50527+1=32*1579,
    1579+1=20*79,
    79+1=16*5,
    5^2807 = -1 modulo 50527.

All three numbers are prime, verified here by exhaustive integer trial
division up to their integer square roots (224,39,8). Python integer modular
exponentiation gives pow(5,2807,50527)=50526. The final two vertices both have
positive five charge and belong to the same unbranched path under a five-seed
prime. This example only rules out the unsupported inference that two
five-charged descendants must lie on separate paths.

It is NOT an H2 solution: no full balance is asserted, and e=2807 has
e mod 6=5 and is divisible by 7, violating the odd-exponent H2 filters.

No new global exclusion of the long-chain alternative follows from this
audit. The outstanding step is still an arithmetic restriction on the number
or coexistence of long prime paths, not another consequence of the existing
pointwise valuation and lattice-count inequalities.
