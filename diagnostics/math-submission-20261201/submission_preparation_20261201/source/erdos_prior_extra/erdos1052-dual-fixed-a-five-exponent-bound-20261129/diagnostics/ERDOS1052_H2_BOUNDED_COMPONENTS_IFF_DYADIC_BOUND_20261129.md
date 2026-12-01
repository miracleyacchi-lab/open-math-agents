# Erdős 1052 H2: uniform dyadic upper bound ⇔ uniform odd-component-count bound

**2026-11-29 JST. Mathematically proved structural reduction, NOT H2 solved.**
The argument applies to EVERY actual unitary-perfect number with a positive
power of 2, a positive power of 5 and all other odd prime factors simple.
It avoids enumerating forbidden exponent residues. No claim of
originality relative to classical finiteness literature is made.

## Precise theorem

Let `F` be **any collection** of triples `(a,e,P)` satisfying

- `a≥1, e≥1`;
- `P` is a finite set of DISTINCT odd primes different from 5;
- the UNCHANGED unitary-perfect balance

```text
(2^a+1)(5^e+1) ∏_(p∈P)(p+1)
   = 2^(a+1) 5^e ∏_(p∈P)p.                   (E)
```

Then the following statements are **equivalent**:

(A) There is an integer A such that `a≤A` for all triples in F.

(B) There is an integer K such that `|P|≤K` for all triples in F.

In particular, the original H2 (a *uniform* a upper bound over
all actual numbers satisfying its residual hypotheses) is logically
equivalent to a **uniform upper bound on the number of distinct simple
odd prime factors other than 5 in that exact H2 family**. This
equivalence does NOT supply either bound on its own.

## Proof of A ⇒ B: an exact valuation identity

Because a≥1 makes `2^a+1` odd, and `5^e+1≡2 mod4`
for any e≥1, take v₂ of both sides of (E):

```text
1 + Σ_(p∈P) v₂(p+1) = a+1,
hence     a = Σ_(p∈P) v₂(p+1).
```

Every p∈P is odd, hence v₂(p+1)≥1. Therefore

```text
|P| ≤ a.
```

A≤A₀ implies |P|≤A₀, and (A)⇒(B) follows.

This direction is already contained in the original
kernel-accepted ancestor `FiveDivisor.support_card_le`.

## Proof of B ⇒ A: contradiction by finite-coordinate limits

**Assume |P|≤K for a fixed K, but a is unbounded.**
We can choose a sequence of solutions `(a_j,e_j,P_j)`
with `a_j→∞`. Then

```text
H_j := (1+5^(−e_j)) ∏_(p∈P_j)(1+1/p)
     = 2 − 2/(2^a_j+1) → 2.
```

Pass to an infinite subsequence where `|P_j|=k`
is CONSTANT, for some `0≤k≤K`. Order its k
distinct odd primes increasingly:

```text
p_(j,1) < p_(j,2) < ... < p_(j,k).
```

By repeatedly taking infinite subsequences, for EACH of the
finitely many k prime coordinates arrange that either:

- `p_(j,i)` is constant equal to an odd prime `p_i`; or
- `p_(j,i)→∞`.

The same finite/infinite subsequence selection for e_j
gives either `e_j=e_0≥1` eventually or `e_j→∞`.

Let S be the finite set of the *constant* prime coordinates
(their values remain distinct). All diverging prime
coordinates have `1+1/p_(j,i)→1`. Thus, along the
subsequence, H_j converges to one of these TWO types:

```text
CASE 1, e_j=e_0:
   (1+5^(−e_0)) ∏_(p∈S)(1+1/p) = 2.

CASE 2, e_j→∞:
   ∏_(p∈S)(1+1/p) = 2.
```

**Case 1 is impossible.** Clearing rational denominators gives

```text
(5^e_0+1) ∏_(p∈S)(p+1)
  = 2·5^e_0 ∏_(p∈S)p.
```

If S is nonempty, the LHS has v₂≥1+|S|≥2,
while the RHS has v₂=1. Contradiction.
If S is empty, `5^e_0+1=2·5^e_0` would force
`5^e_0=1`, again contradicting e_0≥1.

**Case 2 is impossible.** If S is empty, the product
equals 1 rather than 2. If S is nonempty, clear
denominators to obtain

```text
∏_(p∈S)(p+1) = 2∏_(p∈S)p.
```

Let q=max(S), a prime. It divides the RHS.
It divides NONE of the LHS factors: for p=q,
q∤q+1; for any other odd prime p<q,
`0<p+1<q` (because distinct odd primes
differ by at least 2). Contradiction.

Both possible limits contradict H_j→2.
Therefore no solution sequence with |P|≤K can have
unbounded a. An absolute A(K) **exists**.

**Important:** this proof establishes existence, not
an explicit useful numeric A(K), and certainly not
an absolute K covering all actual H2 solutions.

## Equivalent uniform gap, without numerical exponent sieving

The same finite-coordinate argument proves a slightly stronger
standalone statement:

For every K there is a positive real `δ_K>0` such that
for ANY e≥1 and ANY set S of at most K distinct odd
primes ≠5,

```text
|(1+5^(-e))∏_(p∈S)(1+1/p) − 2| ≥ δ_K.
```

Indeed if this failed, choose a sequence whose values
approach 2 and pass to finite-coordinate subsequences
exactly as above, arriving at one of the two impossible
limit equalities. This also handles expressions ABOVE 2;
the argument is independent of the balance equation.

For a genuine unitary-perfect solution H<2, so

```text
2/(2^a+1) ≥ δ_K
⇒ 2^a ≤ 2/δ_K−1.
```

The theorem gives an a bound conditional ONLY on the
uniform cardinality bound K, not on the unbounded
source-root sizes or e.

## Concrete exact illustration for K≤6 and e≥41

If |P|≤6, then the product is maximized by taking
the six smallest allowed odd primes other than 5,
namely `3,7,11,13,17,19`. Since e≥41,

```text
H(P,e)
 ≤ (1+5^-41)(4/3)(8/7)(12/11)(14/13)(18/17)(20/19)
 = 838190317153930664062500000018432
   / 420086507801897823810577392578125
 ≈ 1.99528026153413
 < 2^10/(2^9+1) = 1024/513.
```

But `2^(a+1)/(2^a+1)` strictly increases in a,
and at a=9 equals 1024/513. Thus

```text
e≥41 and |P|≤6   ⇒   a≤8.
```

This explicit small-K bound is merely an illustration,
and is NOT an improvement over strong published lower
bounds on the number of odd components of UNKNOWN
unitary-perfect numbers. It does not apply to all
H2 solutions because |P|≤6 has not been established.

The exact rational arithmetic (including small-K
bounds for K=0..6) is independently reproducible in
`diagnostics/erdos1052_component_count_gap_audit.py`.

## Why this matters for the requested FULL H2 proof

The user correctly noted that excluding any finite
list of infinite dyadic residue classes a≠d*(odd)
always leaves arbitrarily large prime-indexed
values a=2p available as arithmetic candidates.
That route alone cannot establish H2.

The equivalence above identifies a truly GLOBAL
alternative: prove that all actual H2 unitary-perfect
numbers have at most K distinct simple odd primes,
**for ONE fixed K independent of n, a and e**.
If achieved, the mathematical compactness argument
automatically yields the desired uniform a bound.

There is presently NO proven such K. Published work
such as Wall (1988) gives a LOWER bound on odd components
for any new unitary-perfect number, not an UPPER bound.
The theorem therefore reframes, but does NOT solve,
the open Erdős 1052 H2 subproblem.

Original published parent:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
Erdős problem:
https://www.erdosproblems.com/1052
Wall (1988):
https://www.fq.math.ca/Scanned/26-4/wall.pdf

## In-principle EFFECTIVE extraction of A(K) by finite rational intervals

The compactness proof above can be turned into an **algorithm that
terminates for each fixed K**, although its complexity may be
astronomical and it has NOT been run for general K.

For increasing finite cutoffs M≥3 and E≥1:

1. Enumerate the finite set of odd primes q≤M, q≠5.
   For EVERY subset `T` of those primes with |T|≤K,
   compute the exact rational
   `R(T)=prod_(q∈T)(1+1/q)`.

2. Suppose a true set S has `S∩[1,M]=T`. At most
   K−|T| omitted primes exceed M. Consequently

   ```text
   1 ≤ prod_(p∈S,p>M)(1+1/p)
     ≤ (1+1/(M+1))^(K−|T|) =: U(T,M).
   ```

3. For **each** integer e=1,...,E, the possible normalized
   H-values lie in the exact rational closed interval

   ```text
   I(T,e)=[(1+5^-e)R(T), (1+5^-e)R(T)U(T,M)].
   ```

   For **all remaining e>E**, they lie in

   ```text
   I(T,∞)=[R(T), (1+5^(-(E+1)))R(T)U(T,M)].
   ```

4. For each M,E, check with exact rational arithmetic
   whether **every** such interval avoids the number 2.
   If yes, its minimum rational distance from 2 is a
   computable `δ_K>0`, yielding
   `2^a≤2/δ_K−1` for any genuine (E) solution with |P|≤K.

The earlier subsequence contradiction proves that this
finite interval-enumeration search eventually HALTS:
otherwise choose M,E→∞ with at least one interval
containing 2 for each pair. Select a representative
T and e-category for each such interval. The
upper/lower interval widths tend uniformly to zero
because |T|≤K, M→∞ and E→∞. Thus the corresponding
finite products approach 2; extracting finite-coordinate
subsequences creates one of the two impossible exact
limit equalities proved above.

No prime-factor-support congruence constraints are
needed for this generic algorithm, which is why the
required universe of subsets can be astronomically
large. An effective in-principle A(K) does NOT yield
an absolute A unless the still-unproved bound K for
all original H2 solutions is independently established.
