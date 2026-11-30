# Erdős 1052: exact single-prime extensions

Research date: 2026-11-30. This is a partial result about a specified construction mechanism. It does **not** establish boundedness or unboundedness of the binary exponent in the original H2. No infinite family of actual solutions has been constructed.

## 1. Fixed definition and exact balance

Write

\[
n=2^a5^e\prod_{p\in P}p,
\qquad
E(a,e,P):\quad
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.
\]

Here a,e are positive and P is a finite set of distinct odd primes other than 5. Thus E is exactly the unitary-perfect product equation in the sole-repeated-5 branch. The H2 under investigation additionally has e≥41, 8∤e and its existing residue/divisibility exclusions. In the theorem below, only the existing exclusions a mod 6≠3,5 and a>1 are needed; the theorem is uniform in e and does not replace H2 by a finite numerical search.

The formal-conjectures definition uses the sum of proper unitary divisors. Its equivalence with the product equation comes from the usual unitary-divisor product formula, as in Subbarao–Warren (1966). This file proves results **from E**, and does not introduce a new formal equivalence with `IsUnitaryPerfect`.

## 2. Complete numerical classification of a single addition

Suppose E(a,e,P) and E(a+d,e,P∪{r}) hold, where d>0 and r∉P. Cancelling the unchanged factors gives exactly

\[
(2^{a+d}+1)(r+1)=2^d(2^a+1)r. \tag{S}
\]

Conversely, E(a,e,P), freshness r∉P, and (S) imply the new full balance E(a+d,e,P∪{r}). Both cancellation and this converse are proved in `SinglePrimeExtension.lean`; no prime-graph assumption is used in either direction.

Expanding (S) yields

\[
(2^d-1)r=2^{a+d}+1,
\qquad
2^d-1\mid2^a+1. \tag{1}
\]

There are only two possibilities:

\[
\boxed{d=1,\quad r=2^{a+1}+1}, \tag{2}
\]

or

\[
\boxed{d=2,\quad a\text{ odd},\quad 3r=2^{a+2}+1}. \tag{3}
\]

This classification does not even require r to be prime. To prove it, set M=2^d−1 and reduce a modulo d. Since 2^d≡1 modulo M, divisibility in (1) gives M∣2^(a mod d)+1. For d≥3,

\[
0<2^{a\bmod d}+1\le2^{d-1}+1<2^d-1=M,
\]

which is impossible. For d=2, reduction modulo 3 forces a odd. These are exact integer inequalities and congruences, with no unproved infinitude assumption about primes.

## 3. The original H2 filters eliminate the second case

Assume a>1, a mod 6≠3,5, and r prime. In case (3), a is odd, so a≡1 modulo 6. Therefore a+2≡3 modulo 6 and

\[
2^{a+2}\equiv8\pmod9.
\]

Equation (3) implies 9∣3r, hence r=3. It then implies 2^(a+2)=8, contradicting a>1. Consequently every such single-prime extension must have exactly the form (2).

If 2^k+1 is prime and k>0, then k is a power of 2. Indeed write k=2^s m with m odd; 2^(2^s)+1 divides (2^(2^s))^m+1, and primality forces m=1. Thus a successful step has

\[
a+1=2^s,\qquad r=2^{2^s}+1.
\]

Primality of this Fermat-type candidate and freshness of its prime base are genuine extra requirements. The identity alone does not prove that any admissible starting solution exists.

## 4. Two consecutive single-prime extensions are impossible

Under the assumptions in §3, the first extension has d=1. Since a>0 and a+1 is a positive power of 2 greater than 1, a is odd and the new exponent A=a+1 is even.

Apply the complete classification of §2 to a hypothetical second step from A:

- Its d′=2 case requires A odd, which is impossible.
- Its d′=1 case would require 2^(A+1)+1 prime. The power-of-two exponent lemma would again force A odd, which is impossible.

Therefore the second step cannot occur. In particular, **there is no infinite sequence built by repeatedly increasing a, keeping e fixed, retaining every old ordinary prime, and adding exactly one fresh ordinary prime per step**, starting from a solution with the stated H2 filters. The second step does not need any residue filters of its own.

The full formal statement takes all three exact balances E(a,e,P), E(a+d,e,P∪{r}), E(a+d+d′,e,P∪{r,r′}) as inputs, and contradicts them. Thus the final theorem is connected to actual E, rather than being only an analysis of an auxiliary recurrence.

## 5. Scope: other construction mechanisms remain possible

This obstruction does not cover adding several primes at once, changing e, removing/replacing old primes, or a family whose supports are not nested. For example, a genuine two-prime extension is

\[
(a,e,P)=(2,1,\{3\})
\longrightarrow
(6,1,\{3,7,13\}),
\]

corresponding to 60→87360. Its abundance identity is

\[
\frac87\frac{14}{13}
=\frac{16}{13}
=\frac{(2^2+1)/2^2}{(2^6+1)/2^6}.
\]

`construction_probe.py` checks both complete balances, as well as the factorization and complete balance of 146361946186458562560000 with a=18,e=4 and ordinary prime set {3,7,11,13,19,37,79,109,157,313}. These checks validate examples, not H2 at e≥41.

There is also a general one-prime unitary-perfect transformation: if the binary component is 2^a, a fresh prime r=2^(a+1)+1 gives n′=2nr. The elementary example is 6→60. That example changes whether 5 is present and therefore lies outside our fixed-positive-e branch; it is not presented as an H2 example.

## 6. An additional full-balance observation, mathematical only

For an actual E with ordinary primes as defined in §1, the d=2 case can also be excluded without the residue filters. The argument below is **not included in the Lean result**.

If a is odd, 3∣2^a+1 and 5∤2^a+1. The ordinary-prime valuation balance forces 3∈P with exactly one occurrence on the left. Consequently 3²∤2^a+1, and every q∈P other than 3 satisfies q≡1 modulo 3: a prime q≡2 modulo 3 would add another factor 3 through q+1. Put s=(2^a+1)/3. Every prime factor of s lies in P\{3}, so s≡1 modulo 3. But (3) implies r+1=4s, hence r≡0 modulo 3. Primality gives r=3, contradicting r∉P. This uses the distinct-prime hypothesis on the original support, unlike the kernel-checked residue argument.

## 7. Existing PR overlap and provenance

An independently explored cubic enlargement a→3a led to the chain

\[
q_i=2^{i+1}(2^a-1)+1\quad(0\le i<a).
\]

This is **already covered by existing work**, particularly merged PR #64923 (`cubic_chain` and `no_cubic_chain`), and stronger odd-multiplier restrictions in #78561. It is not claimed as a new result and was not redundantly formalized here. The parent research integrates those checked existing theorems separately.

Primary and repository sources:

- Formal statement: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean
- Problem and known examples: https://www.erdosproblems.com/1052
- M. V. Subbarao and L. J. Warren (1966), *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9,147–153, DOI https://doi.org/10.4153/CMB-1966-018-4 . The fixed-binary-exponent and fixed-number-of-prime-factors finiteness principles are classical and are not claimed as discoveries here.
- S. W. Graham (1989), *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27,317–322, https://www.fq.math.ca/Scanned/27-5/graham.pdf . Consult the actual paper for the squarefree odd-part classification and predecessor-graph method.
- Cubic extension source: https://github.com/lefttosolve2/open-math-agents/pull/64923
- Stronger odd multiplier source: https://github.com/lefttosolve2/open-math-agents/pull/78561
- Mathlib's `Nat.pow_of_pow_add_prime`, in `Mathlib/NumberTheory/Fermat.lean`, by Moritz Firsching and Ralf Stephan (Apache-2.0). The specialized proof of `prime_binary_successor_exponent` is adapted from it, with attribution in the Lean file.

No priority claim is made about the single-prime classification in the mathematical literature. A targeted source search did not find its exact statement; absence from that search is not a novelty proof.

## 8. Formal verification inventory

File: `SinglePrimeExtension.lean`. Namespace: `Erdos1052SingleExtension`.

| Declaration | Verified content |
|---|---|
| `mersenne_divides_successor` | 2^d−1∣2^a+1 and d>0 force d=1 or d=2 with a odd |
| `singleton_extension_classification` | Complete classification (2)/(3) from (S) |
| `singleton_identity_of_exact_balances` | Full old/new E imply (S) |
| `exact_balance_of_singleton_identity` | Old E plus (S) and freshness imply new E |
| `singleton_extension_under_residue_filters` | H2 residue filters and primality leave only d=1 |
| `prime_binary_successor_exponent` | Prime 2^k+1 forces k to be a power of 2 |
| `singleton_from_balances_under_filters` | Classification directly from two full E equations |
| `no_two_singletons_from_balances` | Contradiction directly from three consecutive full E equations |

Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 were used. The compile log and verification metadata are `SinglePrimeExtension.check.log` and `SinglePrimeExtension.verification.json`. The checked final declarations use only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`, added axiom, or unchecked decision procedure is used.

The original global H2 remains open after these results.
