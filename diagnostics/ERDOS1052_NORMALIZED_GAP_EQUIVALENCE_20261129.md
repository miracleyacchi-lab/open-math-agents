# Erdős 1052 H2 — exact normalized abundance-gap equivalence

**2026-11-29 JST — research-only. Original H2 remains UNSOLVED.**

## Exact original balance

For `n=2^a5^e∏_{p∈P}p`, with a>0, e>0 and P a
finite set of distinct odd primes not equal to 5, the unchanged
published unitary-perfect balance is

```text
(2^a+1)(5^e+1)∏_{p∈P}(p+1)
 = 2^(a+1)5^e∏_{p∈P}p.                           (E)
```

Define the **five-normalized support abundancy**

```text
H(P,e) := (1+5^(-e)) ∏_{p∈P}(1+1/p).
```

Dividing (E) by `2^a5^e∏p` gives the exact identity

```text
H(P,e) = 2^(a+1)/(2^a+1) = 2 - 2/(2^a+1).       (N)
```

For the original residual H2 class (e≥41,8∤e and its
remaining exact premises), **the following statements are
logically EQUIVALENT**:

(1) There exists one integer A such that `a≤A` for
every actual solution in the H2 class.

(2) There exists one real/rational δ>0 such that

```text
H(P,e) ≤ 2-δ
```

for every actual solution in that class.

Proof: (1) implies (2) with `δ=2/(2^A+1)`;
(2) and (N) give `2^a+1≤2/δ`,
which bounds a uniformly. If the actual H2 class is
empty, both universally quantified statements are
vacuously satisfied. This equivalence is exact and
does not require a lower bound on e.

**Why normalization matters:** the earlier condition
`∏(1+1/p)≤2-δ` with δ just barely positive is
not enough to bound a when e may stay fixed (e.g. 41).
The factor `1+5^-e` corrects that issue. The old
`δ>2/(5^41+1)` unnormalized threshold is only one
SUFFICIENT strategy, not an equivalent characterization.

## Exact finite-prefix sufficient criterion

Let `B=100,000,000` and let the previously
mathematically derived, two-C++-implementation audited
uniform full reciprocal tail upper bound be

```text
β := 1816920646113/819200000000000
   ≈ 0.002217920710587158  (<1/450).
```

For all actual P in the original balance,
`∏_{p>B}(1+1/p)≤1/(1−β)`.

Define

```text
H_B(P,e) := (1+5^-e)∏_{p∈P,p≤B}(1+1/p).
K_B := 2*(1−β)
     = 817383079353887/409600000000000
     ≈ 1.9955641585788257.
```

If one could prove the **UNIFORM UNPROVED finite-prefix
inequality** for some constant ε>0:

```text
∀ actual H2 solution n,  H_B(P,e) ≤ K_B − ε,
```

then

```text
H(P,e) ≤ (K_B−ε)/(1−β)
       = 2−ε/(1−β),
2^a ≤ 2(1−β)/ε−1.
```

This is an explicit H2 upper bound, conditional on
the missing finite-prefix estimate.

Two particularly small exact gaps suffice:

```text
ε = 1/10^6  => a ≤ 20
ε = 1/10^8  => a ≤ 27.
```

The script `diagnostics/erdos1052_normalized_gap_criterion.py`
checks these implications by exact rational arithmetic.

### Even stronger: ε=10^-8 would make H2 empty

Within a≤27, the independently audited exact finite
certificate table excludes all even a=2,4,...,26
under the official e≥41,8∤e.

The original H2 congruences allow odd a≤27 only in

```text
a∈{1,7,13,19,25}.
```

Each is excluded by exact source/successor arithmetic:

- a=1: 3|2^a+1 forces 3∈P, which costs v₂(3+1)=2>a.
- a=7: `2^7+1=3·43`, `11|43+1`, `3|11+1`;
  3 occurs twice on the LHS.
- a=13: `2^13+1=3·2731`, `683|2731+1`,
  `9|683+1`; 3² appears on the LHS.
- **a=19 (new explicit certificate):**
  `2^19+1=3·174763`,
  `43691|174763+1`, 43691 is prime and 2 mod3;
  hence `3|43691+1`, making a second 3.
- **a=25 (new explicit certificate):**
  `11|2^25+1`, 11 is prime and 2 mod3;
  `3|11+1` creates a second 3 beside source 3.

All nontrivial stated primes are proven by exact
trial division. The new a19/a25 instances are valid
for **any e**, not only e odd.

Thus `ε=10^-8` finite-prefix inequality (IF proved)
would yield a≤27 AND eliminate all a≤27, hence
establish the H2 branch EMPTY. **The finite-prefix
inequality is not proved.** This is a conditional
reduction, NOT a proof of H2.

## An abstract existence equivalence using uniform convergence

The prime successor forest plus smooth terminal leaves
also gives a uniform tail majorant tending to zero:

```text
β(B) ≤ 2π(B)/B
       +4 Σ_{k≥1,t≥0, 2^k5^t>B} 1/(2^k5^t)
          → 0  as B→∞.
```

The first term tends to zero by the classical
`π(B)/B→0`; the second is the tail of a convergent
double geometric series.

Hence H2 is ALSO equivalent to the following
finite-prefix *existential* gap condition:

```text
∃B, ε>0 :
  ∀ actual H2 solutions,
  H_B(P,e) ≤ 2(1−β(B))−ε.
```

Proof of converse: if a≤A, let δ=2/(2^A+1).
For sufficiently large B the uniform tail satisfies
β(B)<δ/2. Then `H_B≤H≤2−δ`, so the gap below
`2(1−β(B))` is at least `δ−2β(B)>0`.
In the other direction the preceding rational
inequality forces an upper bound on a.

**This is NOT a finite decision procedure.** The support
membership of small primes may depend on parents
larger than B, and the same unbounded exponents (a,e)
must satisfy ALL source-root multiplicative-order
constraints. The finite-prefix gap is a universal
statement about actual candidates, not merely a
bounded integer-programming calculation.

## Rigorous source and scope

The underlying finite source generation and
prime-successor forest are adapted to the original
1989 S. W. Graham factor-chain framework, now applied
to the special H2 five-only-repeated-odd-prime shape.
See *Unitary Perfect Numbers with Squarefree Odd Part*,
Fibonacci Quarterly 27(5) (1989), pp. 317 onward:
https://www.fq.math.ca/Scanned/27-5/graham.pdf

Erdős Problem #1052 is currently listed OPEN:
https://www.erdosproblems.com/1052

**No unconditional upper bound on a, no H2 proof,
and no claim of original mathematical priority.**

## Two new infinite odd-a exponent obstructions (formal candidates)

The source-successor certificates for a=19 and a=25
actually extend to **every odd multiple** a=19t or
a=25t, t odd, independently of the parity of e.
This follows from the elementary divisibility
`x^d+1 | x^(dt)+1` for odd t.

- For a=19t, the fixed prime chain
  `174763|2^19+1`, `43691|174763+1`
  forces a supported q=43691≡2 mod3, contradicting
  the 3-source uniqueness for odd a.
- For a=25t, the bad-mod3 prime 11 divides
  `2^25+1`, so it is forced into the support.
  Its successor factor 12 contains a second 3.

These infinite families have been added as two EXTRA
standalone Lean candidates:
`no_odd_multiple_two_exponent_nineteen` and
`no_odd_multiple_two_exponent_twentyfive`.
Together with the original five candidates, the pinned
checker now requires **seven** named theorem reports.
**No kernel acceptance for these seven new declarations
has yet been observed.** Previously accepted auxiliary
theorems remain separate.
