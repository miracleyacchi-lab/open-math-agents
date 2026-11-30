# Exact source transfer, an explicit exponent bound, and the multiple-ray obstruction

2026-11-30. Mathematical research note for the original Erdős 1052 H2.

**Status.** This note proves a new explicit bound on the five exponent in terms
of an exact transfer budget between the two source forests. It does not prove
bounded-leaf finiteness or a uniform upper bound on the two exponent. The
strict list-valued greedy estimate in Section 4 remains a written proof. The
finite-set, non-strict version with the same constant is now checked in Lean
in `RationalProductBound.lean`; `FiveSourceExponentBound.lean` checks the full
passage from the stated rational-support inputs to e<=2X*2^Y and e<2X*5^X.
The graph construction supplying those inputs remains a mathematical proof.
Separately, `ExactBalanceExponentBound.lean` checks e<=a*2^a directly from (E)
for a>=3,e>0 and the stated prime support, without any forest decomposition.
`SourceBudgetExchange.lean` checks the exchange algebra and its stated
consequences. These scopes must be preserved in reports.

## 1. The unchanged arithmetic setup

Let a,e>=1 and let P be a finite set of distinct odd primes other than 5. Assume

    (2^a+1)(5^e+1) prod_(p in P)(p+1)
      = 2^(a+1) 5^e prod_(p in P)p.                 (E)

The actual H2 further assumes e>=41, 8 does not divide e, and the original
listed residue exclusions. Sections 2–5 need only (E); Section 6 uses 8∤e.

Put an edge p->q whenever q is an ordinary prime divisor of p+1, where
ordinary means different from 2 and 5. Exact valuations in (E) imply that:

* every such q belongs to P and occurs once in p+1;
* each q has at most one ordinary parent;
* the roots are exactly the ordinary prime divisors of the two source factors;
* no ordinary prime is supplied by both sources.

Edges strictly decrease prime value, so the graph is a forest. Its two disjoint
parts P_2 and P_5 consist of all descendants of the binary and five sources,
respectively. They partition P. Write R_2,R_5 for their root sets and set

    c = v_5(2^a+1),
    A_i = sum_(p in P_i) v_2(p+1),
    B_i = sum_(p in P_i) v_5(p+1),       i=2,5.

The exact budgets are

    A_2+A_5=a,             c+B_2+B_5=e.             (1)

Define the two cross-source transfer budgets

    X=c+B_2,              Y=A_5.                   (2)

Thus X counts the copies of 5 supplied by the binary source and its descendant
forest. Y counts the copies of 2 supplied by the five-source descendant forest.
In particular X<=e and Y<=a. Neither is a count of leaves.

## 2. Exact cancellation gives two rational abundancy identities

The source factorizations are

    2^a+1 = 5^c prod_(r in R_2)r,
    5^e+1 = 2 prod_(r in R_5)r.                    (3)

The factor 2 in the second identity is exact because v_2(5^e+1)=1. Cancelling
all nonroot ordinary primes inside each forest gives

    F(P_2) = 2^A_2 5^B_2 / prod_(r in R_2)r,
    F(P_5) = 2^A_5 5^B_5 / prod_(r in R_5)r,

where F(S)=prod_(s in S)(1+1/s). Combining these with (1)–(3) yields

    (1+2^(-a)) F(P_2) = 5^X / 2^Y =: T,          (4)
    (1+5^(-e)) F(P_5) = 2^(Y+1) / 5^X = 2/T.    (5)

These are the exact source constraints; no limiting argument is used here.

Since F(P_i)>=1, the positive source corrections imply

    1 < T < 2,
    2^Y < 5^X < 2^(Y+1).                          (6)

Consequently

    X>=1,
    Y=floor(X log_2 5),
    2X <= Y < 3X.                                 (7)

The last inequalities can be proved without logarithms by comparing 4^X,5^X,
8^X with the two consecutive powers of 2 in (6). Since every p in P_5 is odd,

    |P_5| <= Y.                                   (8)

The set Z_5={5^e} disjoint-union P_5 therefore contains at most Y+1 positive
integers and satisfies the exact fixed-target identity

    F(Z_5)=2^(Y+1)/5^X.                           (9)

## 3. The forced small five-source subtrees sharpen the transfer interval

The closure of a source factor supplies:

| exponent class | fixed subtree in P_5 | F of that subtree | two-adic cost |
|---|---|---|---|
| e odd | {3} | 4/3 | 2 |
| e=2 mod 4 | 13 -> 7 | 16/13 | 4 |
| e=4 mod 8 | 313 -> 157 -> 79 | 320/313 | 6 |

Indeed 3 divides 5^e+1 for odd e; 13 divides it when e is twice an odd number;
313 divides it when e is four times an odd number. The successors are
13+1=2*7, 313+1=2*157, 157+1=2*79, and 79+1=16*5.

Equation (5), including the strictly positive correction 5^(-e), gives

    T < 3/2          if e is odd,
    T < 13/8         if e=2 mod 4,
    T < 313/160      if e=4 mod 8.                 (10)

The strictness in (10) is justified even if the displayed subtree is all of
P_5. These caps constrain X through the fractional part of X log_2 5, but do
not by themselves bound X.

## 4. An explicit elementary rational-product bound

### Lemma

Let k,D,N be positive integers with N>D. Suppose a nonempty finite list of
positive integers x_1<=...<=x_m, m<=k, satisfies

    prod_(i=1)^m (1+1/x_i)=N/D.

No distinctness or primality is required. Put C=k(D+1)+1. Then

    max_i x_i < C^(2^(k-1)).                      (11)

### Proof

After i elements, put

    A_i=prod_(j=1)^i(x_j+1),
    B_i=prod_(j=1)^i x_j,

with A_0=B_0=1. If r=m-i>=1 elements remain, their product equals

    Q_i=N B_i/(D A_i)>1.

Its numerator minus denominator is a positive integer, so

    Q_i-1 >= 1/(D A_i).                            (12)

Let x=x_(i+1). If x>r, the reciprocal sum of the remaining elements is at most
r/x<1, and the elementary product estimate gives

    Q_i <= 1/(1-r/x),
    Q_i-1 <= r/(x-r).

Combining with (12) gives x<=r(D A_i+1). This inequality also holds trivially
when x<=r. Therefore

    x_(i+1) <= k(D+1) A_i = (C-1)A_i,
    A_(i+1) <= C A_i^2.

Induction gives A_i<=C^(2^i-1), and hence

    x_(i+1) <= (C-1) C^(2^i-1) < C^(2^i).

At i=m-1 this proves (11). QED.

The product estimate used above follows, for nonnegative t_j with sum t_j<1,
from prod(1+t_j)<=1/(1-sum t_j). It can be checked by expanding the product
and bounding each elementary symmetric sum by the corresponding power of the
total sum. All inequalities here are exact, with no floating-point step.

## 5. Explicit bounds on the five exponent and on the five-source component

Apply the lemma to (9), taking

    k=Y+1,       D=5^X,       N=2^(Y+1).

Equation (6) ensures N>D, and (8) supplies the cardinality bound. Define

    C_XY=(Y+1)(5^X+1)+1.

Since 5^e is one of the components, (11) yields the sharper exact estimate

    5^e < C_XY^(2^Y).                             (13)

This bounds every ordinary prime of P_5 as well, not only 5^e.

For a simple closed form, (7) gives Y+1<=3X. For X>=1 we have
3X+1<=5^X by induction. Consequently

    C_XY <= 3X(5^X+1)+1
          <= (3X+1)5^X
          <= 5^(2X).

Using (13) and monotonicity of integer powers gives the conservative bounds

    e <= 2X*2^Y < 2X*5^X.                         (14)

Because 2X<=Y<=a, we also obtain

    e <= Y*2^Y <= a*2^a.                          (15)

The inequalities in (14)–(15) are new deductions within this investigation;
no broader claim of novelty is made. They use no Subspace Theorem, logarithmic
form bound, or unproved prime-distribution hypothesis.

Important consequences and limits:

* Bounded X bounds Y and the entire five-source component effectively.
* Conversely bounded e bounds X because X<=e. Thus a family has bounded e
  exactly when it has bounded X.
* If e tends to infinity, X and Y necessarily tend to infinity. In fact
  e<2X5^X<=5^(2X), so X>(log_5 e)/2.
* Equation (15) bounds e once a is bounded. It is not an upper bound on a,
  and hence is not the requested H2 conclusion.

The independently checked Lean finite-set theorem now uses the same constant
C_XY, with a non-strict inequality. Its complete application in
`FiveSourceExponentBound.lean` checks e<=2X*2^Y and e<2X*5^X from the explicit
positive-support, cardinality, membership, exact-product and bracket inputs.
The strict inequality in (13), and the allowance of repeated integers in the
list formulation of Section 4, are mathematical extensions beyond that
finite-set statement. In addition, `ExactBalanceExponentBound.lean` checks
e<=a*2^a from (E) directly for a>=3,e>0, bypassing the source graph entirely.

## 6. Complete classification of transfer budgets X=1,2,3 when 8 does not divide e

The caps and exact two-adic costs yield a small structural classification with
no factorization search over large exponents.

### X=1

Equation (6) forces Y=2. The even exponent classes require two-adic cost at
least 4 or 6 and are impossible. For odd e, the source vertex 3 already uses
the entire cost 2, so P_5={3}. Equation (3) gives 5^e+1=6 and hence e=1.

### X=2

Now Y=4 and T=25/16. Odd e is excluded by T<3/2. The class e=4 mod 8 needs
cost at least 6. In the remaining class e=2 mod 4, the fixed chain 13->7
already uses all four units, so P_5={7,13}. The only root is 13 and (3) gives
5^e+1=26, hence e=2.

### X=3

Now Y=6 and T=125/64. This exceeds both 3/2 and 13/8, so only e=4 mod 8
remains. The fixed chain 313->157->79 uses all six units, so it is all of
P_5. Its root is 313 and (3) gives 5^e+1=626, hence e=4.

Therefore

    8∤e and X<=3  ==>  (X,e) is (1,1),(2,2),or(3,4).  (16)

In particular every candidate of the original H2 has X>=4. These are
necessary source-subforest statements. They do not assert that all three
listed source subforests extend to a full solution of (E).

## 7. What the exact source identities say about multiple infinite rays

Assume a hypothetical sequence of H2 solutions has a->infinity and a fixed
upper bound L on its leaf count. As in the previous forest argument,

    sum_(p>B) 1/p <= 2L/B

uniformly. By passing to a subsequence, stabilize prime membership and source
labels. Write S_2,S_5 for the two limiting forests. The product limit of their
union is 2/(1+5^(-e_*)), with e_* a fixed exponent or infinity. Bounded leaf
count makes each limiting forest a union of finitely many paths. After finite
branching, its infinite paths are smooth prime rays.

### 7.1 Bounded e: at least two infinite binary-source rays are needed

For fixed e, the root factors of 5^e+1 and their complete downward closure are
fixed finite integers. Thus P_5 is uniquely determined by e whenever it is
admissible. In particular X,Y,T are fixed rational data. Equation (4) gives

    F(S_2)=T in Q,          1<T<2.

S_2 cannot be finite: the reduced denominator of a finite product over odd
primes is odd, whereas the reduced denominator of 5^X/2^Y is 2^Y>1.
If S_2 had just one infinite ray, the rest would be finite and the audited
single-ray theorem would make its product irrational. Hence there must be at
least two disjoint infinite binary-source rays.

Moreover the total five-adic charge is bounded, so only finitely many edges
of S_2 contain a factor 5 in their multiplier. The two rays are eventually
pure dyadic prime rays. Thus even with e fixed, a genuinely multiple-ray
arithmetic question remains; the five source cannot supply either infinite ray.

### 7.2 Unbounded e: the source limits are coupled by a moving S-unit ratio

When e->infinity, (14) forces X,Y->infinity. Pass to a subsequence such that

    T_j=5^X_j/2^Y_j -> tau.

The exact source identities now give

    F(S_2)=tau,              F(S_5)=2/tau.         (17)

There is no reason for tau to be rational. The bounds 1<T_j<2 do not bound
X_j,Y_j: the numbers 5^X/2^floor(X log_2 5) provide an infinite family of
distinct rational S-units in that interval. Distinctness follows from unique
factorization of powers of 2 and 5.

There is a useful source-specific dichotomy:

* If tau is irrational, neither S_2 nor S_5 is finite. Each source contributes
  at least one infinite ray. A configuration with exactly one ray per source
  is consistent with (17): their two irrational products could be tau and
  2/tau.
* If tau is rational, any source with an infinite limiting support must have
  at least two infinite rays; one ray plus a finite rest would have irrational
  product. At least one source has infinite support, since a finite ordinary
  prime support cannot have product 2: its largest prime survives in the
  reduced denominator.

This pins down the missing multiple-ray step using the actual two-source
balance. It does not eliminate either of the two possibilities.

## 8. Why standard S-unit finiteness does not presently finish the proof

I checked the primary statement of Evertse–Schlickewei–Schmidt, *Linear
equations in variables which lie in a multiplicative group*, Annals of
Mathematics 155 (2002), 807–836, Theorem 1.1, in the authors' arXiv version:

* https://annals.math.princeton.edu/2002/155-3/p04
* https://arxiv.org/pdf/math/0409604

It bounds nondegenerate solutions of a fixed linear equation in a finite-rank
multiplicative group, with dependence on both the number of variables and the
rank. This does not directly apply to boundedly many arbitrarily long rays.

If all intermediate prime vertices are kept as variables, their generators
are not confined to the fixed group generated by 2 and 5. If they are removed
by telescoping, a ray of length r becomes a sum of r reciprocal smooth
products. The number of summands then grows with the unbounded ray length.
Bounded leaf count bounds neither of those two parameters. Nondegeneracy also
has to be established, rather than assumed after rearranging the balance.

Likewise, the normalized limits of the individual rays are not known to be
algebraic. Knowing that their product is rational does not supply algebraic
coefficients for a Subspace Theorem argument about each limit. The recurrence
itself only gives the first-order error bound of a truncated ray by the
reciprocal of its smooth denominator; no additional power saving has been
proved here.

## 9. Remaining mathematical objective

The exact source identities now give a rigorous, explicit reduction:

    bound X  ==>  bound e and the whole five-source forest;
    bound a  ==>  e<=a2^a;
    bounded e plus unbounded a and bounded leaves
      ==> at least two infinite, eventually dyadic binary-source rays;
    unbounded e
      ==> unbounded X,Y and the coupled source limits (17).

A proof that bounded leaves alone force bounded X and eliminate the remaining
multiple binary rays has not been obtained. Nor has a prime-valued counterexample
been constructed. The prior odd-integer two-ray model is only a warning against
discarding primality, not a counterexample to these source-constrained questions.
