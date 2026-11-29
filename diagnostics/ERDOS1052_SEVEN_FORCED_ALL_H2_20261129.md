# Erdős 1052 H2: prime 7 is forced in ALL residual H2 parity branches

**2026-11-29. Research-only mathematical proof with exact rational certificate. Original H2 uniform a bound remains OPEN. No new Lean kernel acceptance is claimed.**

## Theorem

Assume a,e≥1, P is a finite set of distinct odd primes other than 5, and the unchanged unitary-perfect identity
\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]
For every **a≥7 and e≥6**, it follows that **7∈P**. In particular **every original H2 candidate** has 7∈P: its e≥41 and 8∤e premises, together with the exact small-a argument below, imply a≥7.

This extends the earlier three-source-only case from the parent PR #35 to the formerly difficult both-even case. It does NOT bound a uniformly.

## Unique bad-mod-3 chain

By the mathematically proved B=128 global 3-forcing theorem in research PR #27, every such balance with e≥2 has 3∈P. Comparison of prime valuations in (E) shows:

* Every ordinary odd prime q≠5 dividing either source or any p+1 belongs to P with total left-hand multiplicity EXACTLY ONE.
* Edges p→q for q|p+1 strictly descend (q<p); each q has at most one supported parent.
* At most one p∈P is 2 mod3, since 3|p+1 would occur twice otherwise. If 3 is not itself sourced, it must have a unique parent b≡2 mod3.

In the latter case b≥11 (2,5 excluded) and b≠17 (because 9|18). Let C consist of b and ALL its upward ancestors. Unique parents make C a single chain. Put G=P\C. If 3 is sourced, let C=∅, G=P.

**All primes in G are 3 or 1 mod3, and G is itself ordinary-successor closed**: a p∈G with child q∈C would itself be an ancestor of b and lie in C. The prime 3 has no parent within G (its sole possible parent is b), and 7∉G under the contradiction hypothesis 7∉P.

## Global F(G) upper bound from B=1000

Using exact trial division and two INDEPENDENT descendant-closure implementations (recursive DFS and bottom-up dynamic programming), all individually possible primes ≤1000 in G with 7 absent lie in the **complete** list
\[
S=\{3,19,31,37,61,73,79,127,151,157,199,313,379,397,487,499,607,619,631,739,757,991,997\}.
\]

The exact rational product is
\[
F_{\le1000}(G)\le
\prod_{p\in S}(1+1/p)
=\frac{54231647464214118919045120000000000}
{33304768454256353961362510982225303}.
\]

Every large supported p>1000 has a descending path either reaching a small supported vertex, or ending in a large leaf ℓ with no ordinary odd successor. Its ancestor reciprocal sum is bounded by twice the reciprocal of the initial vertex minus one, because r+1≥2q along every upward step q→r.

* Only **22** small q (all S except 3, which has no G-parent) can anchor large external parent chains: their total reciprocals contribute ≤22·2/1000=11/250.
* Every large terminal leaf satisfies ℓ+1=2^h5^t, h≥1, t≥0 and h+t odd (since ℓ≡1 mod3). Entire upward ancestor reciprocal contribution ≤4/(2^h5^t). Sum over **ALL** integer pairs with 2^h5^t>1000 (even if ℓ composite) gives the EXACT six geometric blocks

\[
\frac1{384}+\frac1{240}+\frac1{600}+
\frac1{375}+\frac8{1875}+\frac7{11250}
=\frac{2303}{144000}.
\]

Hence the FULL tail reciprocal sum is at most
\[
\beta=\frac{11}{250}+\frac{2303}{144000}
=\frac{8639}{144000}<1.
\]
Using \(\prod(1+x_i)\le(1-\sum x_i)^{-1}\) for nonnegative x_i with sum <1,
\[
F(G)=\prod_{p\in G}(1+1/p)\le
\frac{\prod_{p\in S}(1+1/p)}{1-\beta}
\approx1.7322689345472029,
\]
with the exact fraction retained in the certificate.

## Uniform upper bound for the exceptional C chain

If C is nonempty, b≥11 and b≠17; its first supported parent r₁ (if any) satisfies r₁≥43: if b=11 the candidate 2b−1=21 is composite and the next 4b−1=43; if b≥23 then r₁≥2b−1≥45. Ancestor sizes satisfy r_(i+1)−1≥2(r_i−1). Therefore all parents beyond b contribute reciprocal sum ≤2/(r₁−1)≤1/21. Consequently
\[
F(C)\le(1+1/b)\frac1{1-1/21}\le
\frac{12}{11}\frac{21}{20}=\frac{63}{55}.
\]
The same bound trivially applies when C=∅. Thus in the hypothesized 7-free case,
\[
F(P)=F(G)F(C)\le
\boxed{\frac{32799300386356699122238488576000000000000}
{16529944796700845871401299779904997211071}}
=:U\approx1.9842353250267961.
\tag{U}
\]

**This is a GLOBAL bound over ALL unbounded primes and ALL P**, not a truncated local optimization or finite exponent sieve.

## Exact contradiction for a≥7,e≥6

The original identity gives
\[
F(P)=\frac{2^{a+1}}{2^a+1}\frac{5^e}{5^e+1},
\]
strictly increasing in a and e. Exact rational comparison (no float dependence) gives
\[
U<\frac{2000000}{1007877}=F_{\rm required}(7,6).
\]
So every genuine balance with a≥7,e≥6 contains 7.

For the original H2 with e≥41 the stronger comparison is
\[
U<F_{\rm required}(7,41)
=\frac{5820766091346740722656250000000}
{2933120413217693567276000976627}.
\]

## Why EVERY H2 candidate has a≥7 (no reliance on finite a≤240 scans)

H2 has a≥1,e≥41,8∤e. The previously proved global theorem forces 3∈P. Compare the 2- and 5-adic budgets.

* a=1: source3 gives v₂(3+1)=2>a.
* a=2: 3 consumes ALL a=2 budget, so P={3}; the 5-budget forces e=v₅(5)+v₅(4)=1, contradicting e≥41.
* a=3: 2³+1=9 has 3², contradicting ordinary squarefreeness.
* a=4: 2⁴+1=17 forces 17∈P, but 17+1=18 has 3².
* a=5: 2⁵+1=3·11 forces 3 and 11; 11+1 duplicates 3.
* a=6: partition e (as 8∤e):
  - **e odd:** 3 is sourced, so all other p∈P are 1 mod3. 3 consumes 2 of a's six 2-adic units, whence |P|≤5; the five smallest eligible primes 3,7,13,19,31 have \(F(P)\le40960/22971< F_{\rm required}(6,3)\le F_{\rm required}(6,e)\).
  - **e≡2 mod4:** 13|5^e+1, forcing 13→7; the 2-adic costs of 3,13,7 already sum 2+1+3=6. Because both exponents are even, 3 is NOT sourced and needs one extra distinct bad-mod-3 parent, pushing cost >6.
  - **e≡4 mod8:** 313|5^e+1, forcing 313→157→79. Their 2-adic costs 1+1+4 plus 3's cost2 sum to8>a=6.

Thus a≥7, and the global inequality (U) proves 7∈P for **all** original H2 candidates.

## Reproducibility and honest validation level

Companion: \`diagnostics/erdos1052_seven_forced_all_h2.py\`. It uses standard-library exact integers/Fraction, verifies the 23 small primes with two independent algorithms, computes every infinite-tail geometric block, factors C, and certifies the rational comparisons and small-a witnesses. The equivalent independently run local script reported \`H2_SEVEN_FORCING_ALL_PARITY_ARITHMETIC_ACCEPTED\`.

**Still missing:** The original H2 theorem is \(\exists A\ \forall n,\ v_2(n)\le A\) under the exact original conditions. Forcing 7 (and 3) is only a necessary structural theorem; no such A is established. A new Lean kernel proof has NOT been executed. Keep this PR **Draft**, not a solved submission.

References: [original upstream Lean H2 parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean), [B=128 3-forcing PR #27](https://github.com/miracleyacchi-lab/open-math-agents/pull/27), [Erdős 1052](https://www.erdosproblems.com/1052).
