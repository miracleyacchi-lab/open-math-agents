# Finite prime-ray endpoint bounds: Lean submission unit

Prepared 2026-12-01 for the continuation of the Erdős 1052 forest reductions.

This unit proves an explicit finite bound for prime rays with one fixed positive endpoint defect. It also gives a stronger finite block estimate and proves that every infinite prime ray with arbitrary integer multipliers at least two has an irrational normalized intercept limit and a positive irrational ordered Euler-product limit. It does not prove the still-open implication from bounded leaf count to bounded exceptional-vertex count.

## 1. Main theorem and explicit formula

Let `p, A, m : ℕ → ℕ`, and restrict them to a finite prefix `0,…,N`. Assume that every `p i` in that prefix is prime, every edge multiplier satisfies `2 ≤ m i`, and

\[
p_{i+1}+1=m_i p_i,\qquad A_{i+1}=m_iA_i.
\]

For natural numbers `C,D,E` with `D>0`, `E>0`, suppose

\[
D p_N=C A_N+E.
\]

There is no assumption on multiplier prime support, no initial multiplier bound, and no coprimality assumption on `C,D`. The theorem also works for arbitrary `A₀`; taking `A₀=1` gives the product convention used in the paper. The case `N=0` is included.

Define

\[
H=D+E,\qquad R=2D+E,\qquad Q=D\,R!,
\]

\[
B_0=\max(p_0,R^2),\qquad
B_{k+1}=(RB_k)\,R^{HRB_k}.
\]

Then the Lean theorem `ExplicitEndpointBound.explicit_endpoint_bound` proves

\[
\boxed{\quad p_i\le B_Q\quad(0\le i\le N),\qquad N\le B_Q,\qquad m_i\le R\quad(i<N).\quad}
\]

The functions `FiniteMonotoneBlocks.cap`, `ExplicitEndpointBound.globalCap`, and `ExplicitEndpointBound.endpointCap` implement this recursion directly on natural numbers. The numerical value is intentionally not evaluated. The bound depends only on `p₀,D,E`, not on `C` or on the multiplier word.

The separate theorem `EndpointRemainderBounds.endpoint_coefficient_bound` proves `C < D*p₀` when `A₀=1`.

## 2. Stronger finite block theorem

Suppose a prime ray has multipliers supported on a fixed finite set `S`, its initial prime is outside `S`, and there are states

\[
1\le z_i\le H,\qquad z_{i+1}+d=m_i z_i
\]

such that no prime in `S` divides any `z_i`. The offset `d` is independent of the cap `H`; even `d=0` is allowed. The theorem

`PrimeRayFiniteBlock.prime_block_length`

proves

\[
\boxed{N<Hp_0.}
\]

This improves the paper's earlier `N < H(p₀+1)` estimate. The proof uses the paired state `(z_i, p_i mod p₀)`, whose range has `H*p₀` elements. Smooth/free factorization gives unique predecessors, and coprimality permits backward cancellation in the modular coordinate. Any state collision propagates back to a return to the initial state, which would make a larger prime divisible by `p₀`. Thus all `N+1` paired states are distinct.

The more general theorem `prime_block_length_of_coprime` uses exactly the two coprimality properties needed by this argument and does not require an explicit support set.

## 3. Why the endpoint theorem needs no extra smoothness assumption

First, finite backward induction proves that the integer remainders

\[
r_i=Dp_i-CA_i
\]

satisfy `1 ≤ r_i ≤ D+E`. The recurrence `r_(i+1)+D=m_i*r_i` then gives `m_i≤2D+E=R`.

Set `Q=D*R!` and track the natural-number state

\[
h_i=\gcd(A_i,Q).
\]

These positive states are nondecreasing and at most `Q`. On a block where they are constant, `G=gcd(D,A_i)` is also constant. If a prime `q` divides a block multiplier, then `q≤R`, so `qG` divides `Q`. It also divides `m_i*A_i`. The unchanged gcd forces `qG` to divide `A_i`, and the common gcd transfers this divisibility to every index in the block. Hence `q | A_i/G` and `q ∤ D/G`.

After the prime labels exceed `R`, no such `q` divides a prime label. Dividing the exact remainder identity by `G` shows that `z_i=r_i/G` is free of every multiplier prime. This derives all hypotheses of the finite block theorem. The implementation is `EndpointGcdBlock.stable_gcd_block_length`; it uses gcd divisibility rather than a prime-valuation API.

The first label greater than `R`, if one exists, is at most `max(p₀,R²)`. Induction on the bounded monotone state `h_i≤Q` then yields the recursion above. The generic combinatorial induction is `FiniteMonotoneBlocks.last_le_cap`. Strict growth of the prime labels gives `N≤p_N`, so the same explicit cap bounds length.

The endpoint and finite block arguments are finite. They use no subsequence limit, compactness theorem, infinite-path principle, or S-unit theorem. The real-limit corollary below is derived afterward from this finite arithmetic theorem.

## 4. Infinite rays: existence and irrationality of the intercept limit

`ExplicitEndpointBound.no_infinite_bounded_remainders` proves that an infinite prime ray cannot admit natural-number sequences `A_i,r_i` with

\[
A_{i+1}=m_i A_i,\quad
r_{i+1}+D=m_i r_i,\quad
Dp_i=CA_i+r_i,\quad
1\le r_i\le H
\]

for fixed natural `C,D,H` with `D>0`. It derives `m_i≤D+H`, applies the finite global cap to every prefix, and obtains a contradiction by taking a longer prefix.

The sixth module connects this discrete obstruction to real analysis. With `A₀=1`, define

\[
x_i=\frac{p_i}{A_i},\qquad y_i=\frac{p_i-1}{A_i}.
\]

The recurrence makes `x_i` strictly decreasing and `y_i` nondecreasing. The nonnegative sequence `x_i` therefore has a real limit `x`, and every prefix satisfies

\[
\frac{p_i-1}{A_i}\le x<\frac{p_i}{A_i}.
\]

If `x=C/D` were rational with positive denominator, these inequalities would give integers `r_i=Dp_i-CA_i` in `1,…,D`, contradicting the discrete obstruction.

The theorem `PrimeRayIrrationalLimit.irrational_of_tendsto` proves irrationality of any stated normalized limit. The theorem `PrimeRayIrrationalLimit.exists_irrational_limit` also establishes existence:

\[
\boxed{\exists x\in\mathbb R,\quad x\text{ is irrational and }\frac{p_i}{A_i}\longrightarrow x.}
\]

Its hypotheses are exactly `A₀=1`, primality of every `p_i`, `m_i≥2`, and the two recurrence identities. Multipliers can be unbounded and can contain arbitrary prime factors.

### Ordered Euler-product corollary

The seventh module formalizes the product corollary. Define the finite partial
product, including the initial prime, by

\[
P_N=\prod_{i=0}^{N}\frac{p_i+1}{p_i}.
\]

`PrimeRayEulerProduct.partialProduct_eq_normalized` proves the exact identity

\[
P_N=\frac{(p_0+1)A_N}{p_N}=\frac{p_0+1}{p_N/A_N}.
\]

This finite identity requires only `A₀=1`, positive labels through `N`, and
the two recurrences on the finite prefix. It does not need primality or
`m_i≥2`. Its definition includes `N=0`, when the product has its single initial
factor. Dividing off that factor gives the equivalent telescoping formula
`∏_{i=1}^N (p_i+1)/p_i=A_N*p₀/p_N`.

Under the infinite prime-ray hypotheses above, the normalized limit satisfies
`x≥p₀−1≥1`. The theorem `PrimeRayEulerProduct.positive_ordered_product_limit`
therefore proves `P_N→(p₀+1)/x` with a positive limit. The theorem
`PrimeRayEulerProduct.exists_positive_irrational_product_limit` uses
irrationality of `x` and the nonzero natural numerator `p₀+1` to conclude

\[
\boxed{\exists y\in\mathbb R,\quad y>0,\quad y\text{ is irrational},\quad
\prod_{i=0}^{N}\frac{p_i+1}{p_i}\longrightarrow y.}
\]

This is an explicit `Tendsto` statement for the sequence of finite products
in ray order. A separate `HasProd`/`tprod` formulation is not claimed.
Irrationality of a product combining several different rays does not follow
from these single-ray conclusions.

## 5. Files and dependency boundary

| Module | Main responsibility |
|---|---|
| `PrimeRayFiniteBlock.lean` | Paired-state injectivity and the strengthened `N < H*p₀` block bound |
| `EndpointRemainderBounds.lean` | Backward remainder bounds, multiplier cap, coefficient bound |
| `EndpointGcdBlock.lean` | Derivation of free normalized remainders on a constant-gcd block |
| `FiniteMonotoneBlocks.lean` | Explicit recursion for paths with bounded monotone states |
| `ExplicitEndpointBound.lean` | Complete finite endpoint theorem and discrete infinite-ray corollary |
| `PrimeRayIrrationalLimit.lean` | Real interval bounds, existence of the normalized limit, and its irrationality |
| `PrimeRayEulerProduct.lean` | Exact finite telescoping and a positive irrational ordered Euler-product limit |

The seven modules use ordinary Mathlib imports. They do not import an Erdős 1052 ancestor module or introduce an axiom for an unresolved reduction child. The proofs contain no `sorry` or `admit`.

## 6. Reproduction and acceptance status

Pinned environment:

- Lean `4.33.1`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

Run:

```bash
python3 verify.py --mathlib /path/to/mathlib --lean-bin /path/to/lean-4.33.1-linux/bin
```

The script checks both pins, rebuilds all seven modules into a fresh output directory, treats warnings as errors, and audits the axioms of every theorem declaration. It records source SHA-256 hashes, compiler exit codes, elapsed times, and complete compiler logs in `verification.json` and adjacent log files. The only permitted theorem dependencies are Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms.

Local kernel acceptance and official repository CI acceptance are separate claims. The verification manifest records local checks only; no official CI acceptance is claimed.

The complete seven-module rebuild and the audit of all 32 theorems passed on 2026-12-01. The immutable record is [verification.json](verification/20261201T023927Z/verification.json), with the full [axiom audit](verification/20261201T023927Z/AxiomAudit.log) alongside it.

The earlier [six-module, 29-theorem record](verification/20261201T020134Z/verification.json)
is preserved. All six earlier `.lean` source hashes remain byte-identical;
the Euler-product file adds three theorems without modifying them. The
[incremental provenance record](EULER_PRODUCT_ADDITION.json) verifies that
comparison and identifies the new source and accepted record.

## 7. Relation to earlier paper results

The source proof is in `research_resume_20261201/task3/EXPLICIT_ENDPOINT_CHAIN_BOUND.md`. That paper uses a sharper valuation-based bad-edge budget `R+D`. This Lean unit deliberately uses the coarser gcd budget `D*R!` and a different explicit recursion; it does not claim to formalize the paper's sharper constants. It does prove the same endpoint-finiteness conclusion with an explicit elementary cap, and strengthens the independent block lemma.

This endpoint bound has different hypotheses from the earlier forest compactness theorem `A(L₀,K₀)`. In particular, neither `D` nor `E` has been bounded solely from a leaf bound in the unresolved multiple-component case. The general implication `L bounded ⇒ K bounded` therefore remains open.

Prepared with ChatGPT assistance for the ongoing project. Attribution to prior forest and endpoint work is retained in the surrounding submission provenance.
