# Erdős 1052 H2: what an upper-bound proof must use

**2026-11-29 JST. H2 still UNPROVED.**
The owner's pinned Lean check on the separate support-uniqueness PR #23
reported `PARENT_BUILD_ACCEPTED` but `EXIT_CODE=1`, with failures at
lines 68 and 70 of `Erdos1052ExactSupportGeneration.lean`.
The errors are parity simplification/elaboration errors in the
strict successor lemma, **not a counterexample** to that elementary
mathematical assertion. A revised congruence calculation has been
committed to the base research branch at `b47ae3a015f5afc2321143d059dc39da69c2279a`;
a new pinned kernel verdict is needed.

## Necessary source-root order theorem

Assume the exact ancestor balance for positive exponents a,e
and a finite simple odd-prime support P.

Define the predecessor relation `r ↝ q` when r∈P,
q is an odd prime other than 5, and q divides r+1.
The already accepted squarefree support lemmas imply q occurs
at most once among all the odd-prime sources and successors.
Every successor q<r.

**Root-origin principle:** if q∈P has no predecessor r∈P, then
q divides either `2^a+1` or `5^e+1`.
Proof: q divides the right side of the balance and hence the
left side. By Euclid's lemma, q divides one of the two
sources or some r+1. The last possibility contradicts
the no-predecessor assumption.

**Order-profile theorem:** let b=2 or 5, let q be a prime not
dividing b, and suppose `q | b^k+1`. If `t=ord_q(b)`,
then `t | 2k` and `t ∤ k`. Writing
`t=2^s u`, `k=2^v w` with u,w odd gives
`u|w` and `s=v+1`. Hence

```text
v2(ord_q(b)) = v2(k)+1.                          (ORD)
```

In the odd-e residual branch, previously pinned
Lean lemmas imply `a≡2 (mod 4)` and e odd.
Thus **every source-root q** must satisfy

```text
v2(ord_q(2))=2       OR       v2(ord_q(5))=1.
```

This is only a necessary condition. Actual exponents must
also be divisible by the relevant odd parts of those orders,
and any other prime divisors of the full sources
must be included in P without collisions.

## Rigorous obstruction to a naive uniform support-product bound

The finite set of 34 explicitly listed primes in
`diagnostics/erdos1052_root_order_barrier_witness.py`
satisfies ALL these **local** odd-e support conditions:

1. P is a set of distinct odd primes other than 5, includes 3;
2. all p≠3 are 1 modulo 3;
3. odd prime successors q≠5 of every p∈P belong to P;
4. no odd prime q≠5 occurs more than once across the
   successor products `∏(p+1)`.

Nevertheless, by exact rational arithmetic,

```text
∏_{p∈P} (1+1/p)
 = 3777893186295716170956800000000000000000000000
   / 1887095681680447490205406796510515926066086781
 > 2.
```

**This is NOT a solution of the original unitary-perfect identity.**
For instance, 1999∈P has no predecessor in P, but

```text
2^333 ≡ 1 (mod 1999),   5^999 ≡ 1 (mod 1999).
```

Both exponents are odd and 1999 is prime. Consequently
`ord_1999(2)` and `ord_1999(5)` are odd, so 1999 cannot
divide `2^a+1` or `5^e+1` for *any* a,e.
It violates the mandatory root-origin theorem.

This explicit forest is a mathematical **counterexample to the
proposal** that local successor closure, no-collision, and
odd-e modulo-three conditions alone imply
`∏(1+1/p)<2`.
It is NOT a counterexample to Erdős 1052, to H2, or to the
full unitary-perfect balance. Any viable uniform upper-bound
argument must additionally enforce **root origin and
multiplicative-order compatibility** (or use another global
ingredient of equivalent strength).

## Exploratory finite optimizations (NOT a theorem)

A mixed-integer optimization over the locally admissible
primes ≤1,000,000 gave the following **numerical** outcomes.
The search imposed successor closure, collision uniqueness,
and p≠3⇒p≡1 mod3. Adding root order profiles and then
previously established odd-e divisibility obstructions:

| Max prime | Local only optimum | With order profiles | With order + divisor exclusions |
|---:|---:|---:|---:|
| 1,000 | 1.990367 | 1.963470 | 1.676537 |
| 10,000 | 2.001962 | 1.999329 | 1.872695 |
| 100,000 | 2.003381 | 2.002174 | 1.988403 |
| 1,000,000 | not tested | not tested | 1.997514 |

These are SCIPY/HiGHS **finite floating-point MILP outputs**,
not formally verified mathematical maximum bounds. In particular,
values below 2 on a finite list provide **no control whatsoever**
on the tail from arbitrarily large admissible primes.
Do not claim an absolute upper bound on a or emptiness of H2.

## The missing global estimate

A potential route is to show that for *every* source-compatible
finite support forest meeting the complete exponent constraints,
`∏(1+1/p)` cannot reach the RHS of the exact balance
when a is sufficiently large. That requires a **proved bound on
the contribution of all primes beyond the finite cutoff**,
not just a computational sample or a sum over all primes
in one residue class (which diverges).

The fixed-(a,e) uniqueness principle, the forced-root order
profiles and every published H2 exclusion have to be used
in the SAME argument. No such uniform tail bound is
currently available, so the official H2 upper bound
remains open. A positive solution must explicitly close
this gap.

## Precise sufficient theorem for a true uniform upper bound

The source-generation lemma and the exact 2-adic valuation identity
give an explicit *conditional* route to the desired H2 theorem.

Let R be a **fixed finite set of odd primes ≠5**, and let C(R)
be its (finite) downward successor closure: adjoin every odd
prime q≠5 dividing p+1 for p already in the set.
Because every successor is smaller than its predecessor, C(R)
is finite.

Suppose a future theorem establishes that **every actual H2
unitary-perfect number** has all its source roots
(the primes of P with no prime predecessor in P) inside R.
Then source-generation implies P⊆C(R). Consequently

```text
a = Σ_{p∈P} v₂(p+1)
  ≤ Σ_{p∈C(R)} v₂(p+1) =: A_R.
```

Thus `A_R` is an explicit valid **uniform upper bound on a**,
conditional on the **still-unproved global finite-root theorem**.

This is a sound mathematical reduction, NOT an unconditional
upper bound: root-order congruences by themselves leave infinitely
many potentially compatible primes. A finite candidate root
list from a bounded search is not the needed global set R.

An alternative, potentially weaker target would be to bound
`Σ_{p∈P}v₂(p+1)` uniformly using analytic estimates without
first bounding the roots in a finite fixed set. Either way,
the argument must hold over all unbounded source exponents.
