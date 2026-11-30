# Global source budgets and terminal mass

2026-11-30. The exact H2 remains unresolved. This note records universal budget constraints and separates mathematical graph arguments from the portions checked by Lean.

## 1. Setting

Retain the exact equation

    (2^a+1)(5^e+1) prod_(p in P)(p+1)
      = 2^(a+1) 5^e prod_(p in P)p,                 (E)

where P consists of distinct odd primes other than 5. Every ordinary prime has exactly one occurrence on the left. The ordinary successor graph is therefore a finite descending forest with unique parents. Its roots come from the two sources, and their descendant forests D2 and D5 are disjoint and partition P.

Write h_p=v2(p+1), t_p=v5(p+1), c=v5(2^a+1), and

    H2=sum_(D2) h_p,   Y=sum_(D5) h_p,
    T2=sum_(D2) t_p,   T5=sum_(D5) t_p,
    X=c+T2=e-T5.

Then a=H2+Y and e=X+T5. Multiplying successor factorizations within a descendant forest cancels every nonroot ordinary prime exactly once. If F(D)=prod_(p in D)(1+1/p), this gives

    F(D2) = 2^H2 5^X/(2^a+1),
    F(D5) = 2^(Y+1) 5^T5/(5^e+1).

Both products are at least one. Consequently

    2^Y < 5^X < 2^(Y+1),
    Y = floor(X log_2 5),
    X>0,    2X<=Y<3X.                              (1)

This exact exchange identity was independently derived by the branching and rays investigations. The complete mathematical source-partition proof and the explicit bound in X are in `multiple_rays.md`.

The forced five-source closures strengthen the upper bracket:

| Exponent class | Forced closure | Its abundance | Consequence |
|---|---|---|---|
| e odd | 3 | 4/3 | 5^X/2^Y < 3/2 |
| e=2 mod 4 | 13 -> 7 | 16/13 | 5^X/2^Y < 13/8 |
| e=4 mod 8 | 313 -> 157 -> 79 | 320/313 | 5^X/2^Y < 313/160 |

The strict inequality includes the positive factor 1+5^(-e); it is not a rounding approximation.

## 2. A global sublinear bound on binary branching

The identity (1) supplies a useful budget that does not depend on e:

    H2+2T2 <= H2+2X <= H2+Y=a.                     (2)

Every binary terminal leaf has a unique pair (h,t), h>=1, t>=0, with p+1=2^h 5^t. Distinct leaves have distinct pairs. Restricting (2) to these leaves gives

    sum_leaves (h+2t) <= a.

Let L2 be their number. The following argument is purely a finite lattice count, with no prime-search cutoff.

If L2>0, fewer than L2/2 leaves have h+2t>2a/L2. Thus more than L2/2 lie in the rectangle

    1<=h<=2a/L2,    0<=t<=a/L2.

The number of possible integer pairs in that rectangle is at most

    floor(2a/L2)(floor(a/L2)+1)
      <= 2a^2/L2^2+2a/L2.

Also L2<=a because every leaf has h+2t>=1. Hence

    L2^3 <= 4a^2+4a L2 <= 8a^2.                   (3)

The zero-leaf case is immediate. Therefore

    L2 <= 2 a^(2/3),

and the binary forest's total branching excess is at most this same quantity. Indeed, the forest identity says that its branching excess is L2 minus its root count.

A more refined version separates mixed leaves (t>0), of count r, and Mersenne leaves (t=0), of count s. For r>0, fewer than r/3 mixed pairs violate h<=3H2/r, and fewer than r/3 violate t<=3T2/r. Therefore more than r/3 pairs lie in their intersection, whose integer cardinality is at most 9H2T2/r^2. Thus

    r^3 <= 27H2T2.

Since 2T2<=Y and a=H2+Y, the inequality (H2-Y)^2>=0 gives

    8H2T2 <= a^2,    hence 8r^3 <= 27a^2.          (4)

The s distinct Mersenne exponents are integers at least 2, so

    s(s+3) <= 2H2 <= 2a.                          (5)

Equations (4)-(5) yield L2 <= (3/2)a^(2/3)+sqrt(2a), slightly sharper asymptotically than (3). Their relevance is the elimination of e from the binary complexity estimate, rather than optimization of the constants.

**Limit.** These estimates are sublinear upper bounds as a grows, not absolute upper bounds. They do not bound X in terms of the leaf count, nor exclude two disjoint long prime paths. A bounded number of leaves can still support arbitrarily long chains at the level of the currently proved structural constraints. No finiteness conclusion is asserted from (3).

## 3. Uniform fourth-power terminal mass

The previous report already proved the parameter envelope

    T <= 2^K 5^(K(K+1)),

using the pointwise quadratic bound e>=8k^2+2k for a terminal five-source prime p=2*5^(2k)-1. That envelope and its asymptotic log B >= (7/8)e log 5-O(sqrt e) are not new claims here.

A useful uniform consequence is now integrated into Lean. For K>=1,

    T^4 <= 16^K 5^(4K(K+1))
         < 25^K 5^(4K(K+1))
         = 5^(4K^2+6K)
         <= 5^(8K^2+2K) <= 5^e.

For an empty terminal set, T=1<5^e directly. Thus T^4<5^e always.

Let B be the product of the nonterminal ordinary prime factors of (5^e+1)/2. Under squarefreeness, 2TB=5^e+1. Consequently

    (2B)^4 > 5^(3e).

For e=2h>0, since 11^4=14641<15625=5^6, this implies

    11^h < 2B.                                    (6)

The old checked bound was 6^h<2B. The new result checks the whole passage from actual terminal prime factors to their distinct parameters and then to (6), rather than assuming a terminal-product estimate as an unproved input.

## 4. Exact Lean verification scope

All files below compiled with Lean 4.33.1 and the session's pinned Mathlib. The printed axioms are only `propext`, `Classical.choice`, `Quot.sound`.

### `SourceBudgetExchange.lean`

Checks:

- The exact source inequalities and a=H2+Y, e=X+T5 imply (1).
- Y equals `Nat.log 2 (5^X)`.
- A forced abundance u/v implies u*5^X < v*2^(Y+1).
- X>0 and 2X<=Y<3X.
- Given the separate quantitative input e<=2X*2^Y and Y<=a, e<=a*2^a follows.
- The budget-product bound 8H2T2<=a^2, and the conversion of the separately supplied lattice bound r^3<=27H2T2 into 8r^3<=27a^2.

The source graph construction, its telescoping proof, the rational-product derivation of e<=2X*2^Y, and the finite lattice count are not formalized in this file. Its theorem statements explicitly retain their required inputs. Mathematical proofs are in this note and `multiple_rays.md`.

### `TerminalMassGrowth.lean`

Checks the finite parameter product, the uniform fourth-power bound, the partition mass inequality, and the numerical passage to 11^h.

### `EvenSeedEleven.lean`

Checks the full actual-prime integration. It derives p=2*5^(2k)-1, k>=1, for every terminal ordinary prime factor of the even five source; applies the checked quadratic exponent bound; uses injectivity of the prime-to-parameter map; partitions the squarefree prime-factor set; and proves (6).

Its final theorem `Erdos1052Eleven.even_seed_growth_eleven_from_balance` assumes only h>0, the primality of the finite set P, and the exact balance with e=2h. Squarefreeness is derived by importing the previous checked `EvenSeedGrowth.lean`. There is no unchecked graph decomposition in this final theorem.

The three check logs are saved beside their source files. The new integrated file also imports the unchanged previous `TerminalExponentBound.lean`. Local dependency objects were built in `research_next/lean_deps`, without editing the earlier proof sources.

### `FiveSourceExponentBound.lean` (additional quantitative integration)

The parent subsequently completed the generic checked theorem `Erdos1052RationalProduct.component_bound`. Using it, this additional file now checks the whole quantitative implication

    positive finite S, card(S)<=Y+1, 5^e in S,
    5^X prod_(x in S)(x+1)=2^(Y+1) prod_(x in S)x,
    2^Y<5^X<2^(Y+1)
      ==> e<=2X*2^Y<2X*5^X.

It first proves 3X(5^X+1)+1<=5^(2X) for X>=1 by induction. The generic component bound then gives

    5^e <= [card(S)(5^X+1)+1]^(2^(card(S)-1))
         <= [5^(2X)]^(2^Y).

Monotonicity of powers of 5 gives the claimed bound on e. If Y<=a is supplied, the same file concludes e<=a*2^a. All these steps, including the generic rational-product theorem, are kernel checked. Constructing this particular S from a source forest is still an explicit mathematical input; the file states its positivity, cardinality, membership, and product identity as hypotheses. The separate direct exact-balance proof being developed by the parent does not need this graph construction.

## 5. Remaining global obstruction

The new results have complementary meanings: a large five exponent forces a large nonterminal five-source product, while the binary forest spends at most a units of the weighted terminal resource h+2t. The current proofs do not transfer the large product in the first statement into a contradiction with the second. In particular, a few very large roots with long descendants are still possible under these necessary conditions.

The task remains to obtain an absolute constraint on a, X, branching, or the simultaneous long-path alternative. Enlarging finite congruence tables is not substituted for that missing step here.
