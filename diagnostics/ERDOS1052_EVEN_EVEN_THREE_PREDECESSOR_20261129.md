# Erdős1052 H2: unique predecessor of 3 and source parity in the even-even branch

**Date 2026-11-29 JST.** These are *mathematical necessary conditions*,
not a proof of the original H2 upper bound. They build on the
exact cutoff-128 theorem that 3 is forced in the five-only-repeated-odd-prime
branch (see `ERDOS1052_THREE_FORCED_CUTOFF128_20261129.md`).
The five supplemental `Erdos1052ThreeSupportRigidity.lean` lemmas
are proof CANDIDATES; no new pinned-kernel acceptance is asserted.

## Exact assumptions

Write `n=2^a5^e∏_{p∈P}p` with P distinct odd primes ≠5,
a,e positive and EVEN, e≥2, and assume the exact unitary-perfect
balance (E).

Because 2^a+1 and 5^e+1 are both 2 mod3, **3 divides neither
source**. The cutoff-128 proof implies 3∈P.

## Exactly one bad prime and unique immediate predecessor

Since 3∈P and cannot be a source, the factor 3 on the RHS of (E)
must come from a successor `b+1`, for some b∈P:

```text
b≡2 (mod3),  3|b+1.
```

The published ancestor theorem `FiveSupport.no_pair_bad`
forbids two different primes in P with residue 2 mod3.
Thus **b is the unique supported prime congruent to 2 mod3**,
and b is the unique immediate predecessor of 3.

Since RHS of (E) has only one copy of 3, `9∤b+1`.
Therefore

```text
b mod9 ∈ {2,5}.
```

This is a global *one-branch* condition on the full
prime-support forest, not merely a bounded search result.

## New parity identity for the number of simple primes

Let `G=P\{3,b}`, so every g∈G is 1 mod3.
Put `u=(b+1)/3`; since 9∤b+1, u is nonzero mod3.

Remove the single factor 3 from both sides of (E) and
reduce modulo3. Because a,e are even,

```text
(2^a+1)(5^e+1)≡2·2≡1 (mod3),
3+1=4≡1 (mod3),
g+1≡2≡-1 (mod3),
(2^(a+1)5^e b∏_{g∈G}g)≡2·1·2·1≡1 (mod3).
```

Consequently `u·(-1)^|G|≡1 (mod3)`, i.e.

```text
(b+1)/3 ≡ (-1)^|P|  (mod3).
```

Equivalently,

```text
|P| EVEN ⇔ b≡2 (mod9),
|P| ODD  ⇔ b≡5 (mod9).
```

This is an additional necessary condition for every hypothetical
H2 even-even example. It is not a uniform bound on |P| or a.

## Source-root classification by the exponent of 5 in 2^a+1

Let `f=v5(2^a+1)`. For a even, the first source
`A=2^a+1≡2≡-1 mod3`.
Remove the factor `5^f≡(-1)^f mod3`; the remaining
odd primes q≠5 in A are squarefree under the published
`simple_prime` theorem, and each lies in P. There can
be at most ONE of residue 2 mod3, namely b.
Reduction modulo3 then forces

```text
b | 2^a+1  ⇔  f is EVEN.
```

For e even, the odd quotient `(5^e+1)/2 ≡1 mod3`,
and 3 divides neither source. At most one source prime q can
be 2 mod3, so the source `5^e+1` has **no bad odd-prime
factors**. In particular b never divides 5^e+1.

Thus there is an exact dichotomy:

- **f even:** b is a **root** forced by `2^a+1`, and b→3.
- **f odd:** b divides neither source and therefore has a
  larger supported predecessor c>b. This predecessor is
  1 mod3, and its descendant path includes c→b→3.

If 4|a, then f=0 and b is a 2-source root.
If a≡2 mod4, LTE gives `f=1+v5(a/2)`; the root-vs-child
alternative depends on the parity of v5(a/2).
This structure must be respected by any future
boundary-aware finite-prefix search.

## Positive control: the already-known fifth unitary-perfect number

The known number
`146361946186458562560000 =
2^18·5^4·3·7·11·13·19·37·79·109·157·313`
has

```text
a=18, e=4,
P={3,7,11,13,19,37,79,109,157,313},
b=11≡2 (mod9), |P|=10 even,
f=v5(2^18+1)=1 odd.
```

Indeed b=11 divides neither source but divides 109+1=110,
and 109≡1 mod3. Thus the dichotomy predicts the known
support path `109→11→3`. The independent standard-library
auditor
`diagnostics/erdos1052_even_even_three_predecessor_audit.py`
checks this exact balance and the source parity samples.

The example is **previously known**, not a new unitary-perfect
number. See Charles R. Wall's 1975 paper, *The Fifth Unitary
Perfect Number*, Canadian Mathematical Bulletin 18, 115–122,
https://doi.org/10.4153/CMB-1975-021-9.

## Next decisive issue

The classification still allows b as a root or as a
non-root descending from a very large prime.
To finish the original H2, one must make these
source/ancestor conditions force a **uniform upper bound
on a**, rather than only constrain which roots and paths
are permitted. The cutoff-128 theorem removes the
3-free branch but leaves all 3-divisible scenarios open.

## Negative source-factorization controls (important distinction)

The source-order parity classification above is a theorem
**conditional on the exact unitary-perfect identity**.
It is NOT a statement about the factorization of `2^a+1`
for every even integer a independent of the balance.

For example:

```text
2^14+1 = 5·29·113,
29 and 113 are distinct primes, each 2 (mod3).

5^8+1 = 2·17·11489,
17 and 11489 are distinct primes, each 2 (mod3).
```

The unchanged ancestor's `no_pair_bad` allows
at most ONE supported prime congruent to 2 (mod3).
The corresponding source closure would force two,
so **both exponent seeds are already IMPOSSIBLE**
for an actual solution of the balance; they are
not examples contradicting the classification.

Indeed for every odd t, divisibility of x^d+1
into x^(d*t)+1 yields the stronger infinite-family
auxiliary restrictions

```text
a != 14*t (for ANY parity of e);
e !=  8*t (for ANY parity of a).
```

The first improves earlier odd-e-only exclusions;
the second is already covered by the official H2
hypothesis 8∤e. We added the generic two-bad-source
and a=14×odd candidate theorems to
`Erdos1052ThreeSupportRigidity.lean`, with an updated
seven-declaration pinned checker. **No owner-machine Lean
acceptance is claimed yet.**

The revised exact integer audit marks a=14 and e=8
as negative controls, rather than incorrectly treating
their source factorizations as admissible cases.
