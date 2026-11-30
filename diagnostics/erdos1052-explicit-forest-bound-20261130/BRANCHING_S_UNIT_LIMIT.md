# A branching expansion can have a vanishing proper subsum

2026-11-30. Methodological guard, supported by exact integer calculations.
This is not a new main theorem or a counterexample to ExactBalance.

## 1. A complete local ordinary-prime tree

Consider the root 1301 with children 3, 7, and 31:

\[
1301+1=1302=2\cdot3\cdot7\cdot31,
\]

\[
3+1=2^2,\qquad7+1=2^3,\qquad31+1=2^5.
\]

These are the full successor factorizations. Every vertex is an ordinary
prime, every ordinary factor occurs once, and each child has exactly one
parent. The three children are terminal leaves. Thus this is a valid
complete **local** ordinary-prime tree.

Here is the full trial-division certificate for the only nontrivial
primality check. Since
\(36^2=1296<1301<1369=37^2\), every possible prime divisor of 1301
lies among the primes at most 36. For each such prime the table records
the quotient and nonzero remainder in \(1301=pq+r\).

| Trial prime \(p\) | Quotient \(q\) | Remainder \(r\) |
|---:|---:|---:|
| 2 | 650 | 1 |
| 3 | 433 | 2 |
| 5 | 260 | 1 |
| 7 | 185 | 6 |
| 11 | 118 | 3 |
| 13 | 100 | 1 |
| 17 | 76 | 9 |
| 19 | 68 | 9 |
| 23 | 56 | 13 |
| 29 | 44 | 25 |
| 31 | 41 | 30 |

Hence 1301 is prime. For 31 the trial primes 2, 3, and 5 all give
remainder 1; for 7 the only required trial prime is 2, also with
remainder 1. The primality of 3 is immediate.

No assertion is made that this tree is the entire closure of either
\(2^a+1\) or \(5^e+1\), or that it extends to an ExactBalance solution.
It is not a counterexample to a full-source finiteness or boundedness
claim.

## 2. The raw signed expansion is degenerate

The smooth values of the three leaves are 4, 8, and 32. Expanding the
root minus one gives

\[
\begin{aligned}
1301-1
&=2(4-1)(8-1)(32-1)-2\\
&=2\cdot4\cdot8\cdot32
-2\cdot4\cdot8-2\cdot4\cdot32-2\cdot8\cdot32\\
&\quad+2\cdot4+2\cdot8+2\cdot32-4\\
&=2048-64-256-512+8+16+64-4\\
&=1300.
\end{aligned}
\]

The two displayed terms

\[
\boxed{-2\cdot4\cdot8+2\cdot32=-64+64=0}
\]

form a nonempty proper vanishing subsum. In particular the automatic
nondegeneracy proved for the ordered signed expansion of a unary chain
does not apply unchanged to this raw branching expansion.

## 3. What the example does and does not establish

It shows that a branching argument using a nondegenerate S-unit theorem
must first justify its treatment of vanishing subsums. It does not show
that an S-unit approach to branching forests is impossible.

Indeed, in this very example, canceling the two terms leaves

\[
2048-256-512+8+16-4=1300.
\]

The six remaining magnitudes are distinct powers of 2, so every
nonempty signed subsum of those six terms is nonzero. Regrouping has
removed the particular obstruction. A general forest proof would have
to control such regrouping and the parameters that remain; it cannot
silently assume that the unprocessed expansion is nondegenerate.

The conditional absolute-bound proof in `BOTH_FORESTS_COMPACTNESS.md`
does not make this assumption: it uses uniform product tails, support
limits, and the prime-ray obstruction instead.

All factorizations, trial-division quotients and remainders, and displayed
expansions above were checked with exact integer arithmetic. No claim
of Lean formalization or official checker acceptance is attached to
this small example.
