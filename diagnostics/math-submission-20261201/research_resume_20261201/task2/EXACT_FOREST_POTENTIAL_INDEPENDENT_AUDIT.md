# Independent audit: the complete odd-e forest potential certificate

Date: 2026-12-01. Auditor: task2. **Result: accepted within the stated scope.**
No root source or certificate was changed. No Lean compilation or kernel
acceptance is asserted by this audit.

## 1. Audited objects and conclusion

The audited files are:

* `../root/EXACT_FOREST_POTENTIAL.md`;
* `../root/exact_forest_potential.py`;
* `../root/exact_forest_potential_certificate.json`.

Their exact SHA-256 values are recorded in
`exact_forest_independent_check.json`. The saved root certificate hash is
`9aa314b8a8af26ebbf53dece19bde2f2180290b2f0b31304dfa85fb704430c04`.

The paper argument and finite exact computation agree. They establish a
universal upper bound for every finite **odd-e actual ordinary-prime forest**,
with no imposed support cutoff, no assumed bound on leaf count, no assumed
bound on internal exceptions, and no assumed bound on branching degrees.
For the additional source bounds a>=14,e>=41, they establish the seven
mandatory leaves, eight unary edges, and the three necessary alternatives
for the unary parent of 61 stated in the paper. The source valuation argument
then correctly yields a>=42.

The universal cap is still above 2. The paper does not claim a contradiction
for all odd-e balances, an upper bound on a, or a treatment of even e.
It expressly distinguishes necessary parent alternatives from existence.
It also identifies the overlap with previously recorded forced small
vertices and does not present those vertices as new discoveries.

## 2. Independent computation, rather than a second call to the same helpers

`exact_forest_independent_check.py` reads the serialized certificate without
importing the root generator. It independently performs:

1. Trial-division primality checks to reconstruct all 4,784 primes q<=100000
   with q=1 modulo 3; the root code instead uses an Eratosthenes sieve.
2. Enumeration of smooth even multipliers by stripping factors 2 and 5 from
   every even integer up to 2(H+1); the root code instead generates powers.
   Exactly 36 multipliers have the required odd u+v.
3. All 159,189 retained unary Bellman inequalities, all floors and caps, and
   equality with the prescribed maximum defining each final potential.
4. Leaf enumeration by factoring q+1 for each independently verified prime;
   this reproduces the 20 smooth leaves and all their rational factors.
5. The complete smooth reciprocal tail by partitioning first by u and summing
   the v-parity tails. The generator partitions first by v and sums u-parity
   tails. These two separate formulas give the same exact rational number.
6. Reconstruction of the mandatory-leaf test and the complete forced-parent
   queue, including every eligible multiplier up to each derived bound.
7. The complete v2 cost of the mandatory vertices and the a=2 modulo 4 step.

This independent check returned
`INDEPENDENT_EXACT_FOREST_AUDIT_ACCEPTED`.

Separately, the original root program was replayed with output directed only
to `task2/exact_forest_replay.json`. Its JSON is **byte-identical** to the
saved root certificate. The replay log is `exact_forest_replay.log`.

## 3. Unary DP: quantifiers, ordering, and the omitted multipliers

For q<=H, every actual unary parent is p=Mq-1 with M=2^u5^v, u>=1,
u+v odd. Such p is larger than q, so decreasing q order already fixes
the parent's final value. The parent value includes its floor before any
child is processed. Thus the code avoids the unsafe operation of adding
floors to all values only after the recursion.

For p<=H, the prime test is complete and exact. A retained p automatically
has p=1 modulo 3 and is greater than 5; the explicit modulo-5 rejection
removes the impossible p divisible by 5. For p>H, the code uses T(p mod5)
even for numbers not proved prime. This enlarges the admissible constraints
and is a safe upper relaxation. It cannot remove an actual prime parent.

The early stopping condition in the generator is safe: after `2/M<=best`,
every larger multiplier has candidate at most `2/M<=best`, since every
parent potential is at most one. The independent pass does not use that
shortcut and checks all retained multipliers.

All omitted M>2(H+1) satisfy
`(1+theta(p))/M < 1/(H+1) <= 1/(q+1) <= theta(q)`.
This covers arbitrarily large smooth multipliers. For q>H both q and its
parent use the four-state T, so the already proved residue inequality
covers them. Its floor holds because q>=7 and T>=1/7.

There is therefore no unverified support-size or multiplier bound in the
transition from the finite DP to the full actual forest.

## 4. Branches and exact cancellation

The branch proof uses the final inequalities
`1/(q+1)<=theta(q)<=1`. It does not apply the smooth unary recursion to a
branching effective multiplier, which could have extra ordinary factors.
The two-child identity and its extension to additional children prove
`M*(product q-product(q-theta(q)))>2>=1+theta(p)`, hence eta_p<1.
The unary factors are <=1 by the Bellman inequalities.

Supply uniqueness makes the cancellation formula exact. The isolated
3-component contributes 4/3; every other root contributes its positive
factor `(r-theta(r))/r<1`. Keeping the actual distinct leaf factors and
discarding root/internal factors therefore yields a valid global upper bound.

The specified-child branch charge
`(1-theta(q)/q)*(1+1/(2q-1)^2)` is also correct. Its denominator estimates
have the correct direction, and the completed-square identity in the paper
proves the final correction. The program uses each charge individually;
it does not multiply different bounds for children of the same parent.

## 5. The entire leaf tail and the exact constant

For a leaf above H, t=ell+1 is an integer >=H+2. Since theta<=1,

`(ell+1)/(ell-theta(ell))-1 <= 2/(t-2) <= 2(H+2)/(Ht)`.

The second inequality is equivalent to t>=H+2. Enlarging the actual leaves
to the parity-constrained smooth grid is safe, even though many grid values
are composite. Distinctness of the actual leaves is used here.

The independent u-partition confirms exactly

\[
S_H=\frac{271369}{4608000000},\qquad
\epsilon_H=\frac{4522907123}{38400000000000},\qquad
\text{tail factor}\le\frac{38400000000000}{38395477092877}.
\]

The geometric summations cover every u and v, not a finite sample. Applying
the finite-product inequality `product(1+x)<=1/(1-sum x)` to any finite set
of actual tail leaves gives the stated bound for forests of arbitrary size.
No assertion of infinitely many smooth-minus-one primes is needed.

All 20 finite leaf factors, their product, and the product with this tail
factor match both the serialized rational fields and the displayed paper
fractions. The resulting exact value is

\[
U=2.0040182848378529688363363552694\ldots<401/200.
\]

The decimal is descriptive only. Every decision in both implementations is
made by integer arithmetic or `Fraction`; `Decimal` is used only for display.

## 6. Mandatory leaves, parent alternatives, and a>=42

The source target R0 at a=14,e=41 is correct and is a lower bound for all
a>=14,e>=41. Dividing U by one absent leaf factor gives exactly the seven
individually forced leaves

`7,19,31,79,127,199,499`.

With tau=R0/U, any single retained root or internal factor must be at least
tau. If both root and branch cases for a supported q are excluded, supply
uniqueness leaves a unary parent. For that parent the inequality

`tau <= M(q-theta(q))/(Mq-2)`

rearranges to the paper's finite bound

`M <= 2*tau/(theta(q)-(1-tau)*q)`.

Its denominator is positive exactly because the root factor was excluded.
Taking its integer floor and testing every smooth M does not omit an actual
parent. The independently reconstructed queue gives precisely:

* `13 -> 7`, multiplier 2;
* `37 -> 19`, multiplier 2;
* `61 -> 31`, multiplier 2;
* `157 -> 79`, multiplier 2;
* `397 -> 199`, multiplier 2;
* `103 -> 13`, multiplier 8;
* `73 -> 37`, multiplier 2;
* `313 -> 157`, multiplier 2.

For 61 its bound is M<=196. All retained necessary alternatives are
`(M,p)=(8,487),(32,1951),(50,3049)` and no others. These three labels are
within H and pass the independent trial-division test. This means they are
prime candidates for a necessary parent; it does **not** construct an exact
balance with any of them.

The sixteen mandatory vertices, including 3, are

`3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499`.

Their sum of v2(p+1) is 38. Each retained parent of 61 is outside that set
and has v2(p+1)>=1, so the exact budget gives a>=39. The already proved
odd-e source restriction a=2 modulo 4 then gives a>=42. This is a lower
bound and cannot be substituted for the original H2's requested uniform
upper bound.

## 7. Issues and limitations

No mathematical gap or numerical mismatch was found in the audited objects.
The paper correctly allows composite putative parents above H only as an
upper relaxation and never calls the surviving candidate branches actual
solutions. Its scope restrictions are explicit: e odd, a finite exact support,
the extra a>=14,e>=41 assumptions for the listed forced structure, and a
universal cap that remains above 2.

The general all-forest proofs in Sections 3-5 above are essential: finite
checking alone would not establish the unbounded-tail or arbitrary-branch
claims. This audit verifies those arguments in addition to the exact finite
certificate, and does not increase any Lean-verified declaration count.
