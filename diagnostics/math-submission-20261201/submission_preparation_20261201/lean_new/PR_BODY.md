## Purpose

The current Erdős 1052 forest reduction leaves open whether a fixed leaf bound forces a bound on exceptional internal vertices. A single growing prime-chain component with a fixed positive endpoint defect admits a stronger, completely finite treatment. This submission provides that arithmetic theorem in Lean, together with general irrationality theorems for normalized limits and ordered Euler products of infinite prime rays.

## Results

For a finite prime ray `p_(i+1)+1=m_i*p_i`, `m_i≥2`, let `A_(i+1)=m_i*A_i`. A positive endpoint identity

`D*p_N=C*A_N+E`, with `D,E>0`,

forces an explicit uniform bound depending only on `p₀,D,E`. Set

`H=D+E`, `R=2D+E`, `Q=D*R!`,

`B₀=max(p₀,R²)`, `B_(k+1)=(R*B_k)*R^(H*R*B_k)`.

The main theorem proves `p_i≤B_Q` for every prefix label, `N≤B_Q`, and `m_i≤R`. It assumes neither smooth multiplier support nor coprimality of `C,D`.

The proof includes a stronger finite block lemma `N<H*p₀` for smooth/free blocks whose initial prime lies outside the multiplier support. It pairs a bounded free remainder with the prime label modulo that block's initial prime, proves backward uniqueness, and obtains injectivity by excluding a return to the initial state. After the labels exceed `R`, the endpoint bridge derives the required freeness and initial-prime coprimality on blocks of constant `gcd(A_i,D*R!)`.

For infinite prime rays with `A₀=1`, the normalized limit `x=lim p_i/A_i` exists and is irrational. Multipliers may be unbounded and may contain arbitrary prime factors. A hypothetical rational limit gives positive integer remainders bounded by its denominator, contradicting the finite arithmetic theorem.

The seventh module proves exact finite telescoping, including the initial
prime: `∏_{i=0}^N (p_i+1)/p_i=(p₀+1)/(p_N/A_N)`. Consequently these ordered
finite products tend to the positive irrational number `(p₀+1)/x`.
The finite identity itself only requires positive labels and the recurrences;
the irrational-limit theorem retains the full prime-ray hypotheses. The
convergence statement is explicitly `Tendsto` for ordered partial products,
without claiming an additional `HasProd` or `tprod` formulation.

## Verification

- Seven Lean modules, 32 theorem declarations.
- Lean `4.33.1`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Every module rebuilt from source in a fresh directory with warnings treated as errors.
- All compiler exit codes are zero.
- Every theorem was audited with `#print axioms`; dependencies are contained in `{propext, Classical.choice, Quot.sound}`.
- No proof placeholders or added axioms.
- `verify.py` reproduces the checks and records exact source SHA-256 hashes.

Verification record: `verification/20261201T023927Z/verification.json`.
The prior six-module record is retained, and all six prior source files remain
byte-identical. `EULER_PRODUCT_ADDITION.json` records the addition and hashes.

## Scope and provenance

The explicit endpoint recursion intentionally uses the coarse gcd budget `D*R!`; it does not claim the sharper `R+D` budget of the accompanying paper. The finite block bound is stronger than that paper's earlier `H*(p₀+1)` estimate.

The generic forest implication `L bounded ⇒ K bounded` remains open. No claim is made that `D,E` are controlled by leaf count alone, that a product of several irrational ray products must be irrational, or that these supporting theorems prove the unresolved parent reduction.

Prepared with ChatGPT assistance in the ongoing project. Local kernel acceptance is established; official repository CI acceptance is not claimed by this record.
