# Erdős 1052 H2 — what is missing for a genuine uniform upper bound

**Research status (2026-11-29): no unconditional upper bound on
a=v₂(n) has been proved.** This note gives two *exact, testable*
quantitative sufficient conditions and an explicit counterexample
to a weaker proposed root-order-only argument. It is not
an official solution submission.

## The original balance and H2 scope

For a hypothetical unitary-perfect integer
`n=2^a 5^e∏_{p∈P}p` with only 5 a repeated odd prime,

```text
(2^a+1)(5^e+1)∏(p+1) = 2^(a+1)5^e∏p.     (E)
```

The official residual H2 requires e≥41, 8∤e and several
other congruences; its missing conclusion is
`∃A ∀admissible n, a≤A`.

A rearrangement of (E) gives the exact support product

```text
F(P) = ∏_{p∈P}(1+1/p)
     = [2^(a+1)/(2^a+1)] [5^e/(5^e+1)].
```

It increases in both a and e.

## A concrete sufficient product-gap theorem

By exact rational arithmetic,

```text
F(a=17,e=41) < 199999/100000 = 1.99999
                            < F(a=18,e=41).
```

Therefore, **if one could prove the UNIFORM estimate**
`F(P) ≤ 199999/100000` for **every actual H2 support**,
the exact balance would force `a≤17`.

But the existing finite arithmetic certificates
(`diagnostics/erdos1052_exact_finite_a_2_to_78.py`,
`diagnostics/erdos1052_a22_product_bound.py`)
exclude ALL even a=2,4,...,16 when e≥41, 8∤e.

For odd a≤17, the H2 congruences leave only a=1,7,13:
- a=1: the source `2+1=3` forces 3∈P, whose successor 4
  already consumes two powers of 2, exceeding a=1.
- a=7: `2^7+1=3·43`, `11|43+1`, `3|11+1`;
  prime 3 is duplicated between a source and a successor.
- a=13: `2^13+1=3·2731`, `683|2731+1`,
  `9|683+1`, contradicting squarefree 3 support.

Thus, **a global upper bound of 1.99999 on the support
product, if proved, would actually rule out the entire
residual H2 class.** No such global upper bound is known.

## Two more explicit sufficient lemmas

Fix the finite cutoff B=100000 and split the support:

```text
P_small = {p∈P | p≤B}, P_tail={p∈P | p>B}.
```

The following **UNPROVED** pair would be sufficient:

(A) `∏_{p∈P_small}(1+1/p) ≤ 1991/1000`
for every actual H2 support.

(B) `∑_{p∈P_tail}1/p ≤ 1/250`
for every actual H2 support.

Indeed `log(1+x)≤x`, so the tail factor satisfies

```text
∏_{p∈P_tail}(1+1/p)
   ≤ exp(∑1/p) ≤ exp(1/250)
   ≤ 1/(1−1/250)=250/249.
```

Hence `F(P) ≤ (1991/1000)(250/249)
=1991/996 < 199999/100000`. Combined with
the previous paragraph, this would solve the H2 case.

**Neither (A) nor (B) has been proven.** In particular,
a finite mixed-integer solver reporting a value near
1.990115 among q≤100000 is neither an exact proof of (A)
nor a control on the unbounded tail (B).
The global tail bound (B) is arguably the central analytic
barrier; any use of a divergent series over all primes
would be invalid.

Reproducible exact rational threshold checks:
`diagnostics/erdos1052_quantitative_gap_reduction.py`.

## A stronger *exact* local countermodel: 40 primes

An earlier 34-prime forest already disproved the idea
that local successor closure and no-collision alone imply
a product <2. The stronger **40-prime** forest in
`diagnostics/erdos1052_40prime_root_order_countermodel.py`
also satisfies for **each root q separately** either

```text
v₂(ord_q(2))=2
  OR
v₂(ord_q(5))=1 with 3∤(ord_q(5)/2).
```

That is, every root has an individually plausible
odd-e H2 source profile and every possible 5-source
also passes the basic 3∤e test.

All 40 integers are exactly prime; all successor
factors are independently fully factored with no
q≠2,5 square or repeated successor; every p≠3
is 1 mod3. Nevertheless,

```text
F(P) =
2361183241434822606848000000000000000000000000000
/1180099510157067414095288865830460908382172055793
> 2.
```

**This is not a unitary-perfect solution or an actual H2
support.** Two roots individually force globally
forbidden source-exponent classes:

- Root 313 has multiplicative orders
  `ord_313(2)=156`, `ord_313(5)=8`.
  For odd e it cannot be a 5-source, so it would
  require `a=78*(odd)`, which the previously owner-
  kernel-accepted `no_odd_two_multiple_78` excludes.
- Root 12703 has `ord_12703(2)=2117` (odd),
  `ord_12703(5)=4234=2*2117`. It cannot be a
  2-source and would force `2117=29*73|e`.
  Since e is odd, the **original H2 29-mod-58
  condition** prohibits 29|e.

This exact countermodel distinguishes the crucial
difference between *individual order profiles*
and *simultaneous compatibility with all H2 exponent
exclusions*. No numerical optimization result is
needed to verify its >2 product.

## A warning on the finite-root strategy

A previously derived conditional reduction says:
if every H2 source root belonged to one FIXED finite
prime set R, then the full support lies in the
finite descending successor closure C(R), giving
`a≤Σ_{p∈C(R)}v₂(p+1)`.

That remains mathematically correct but the
unproved root hypothesis is strong: it would also
bound e, since `5^e+1` has just one factor 2 and
every odd prime divisor would belong to C(R) and
occur with exponent one. Thus

```text
5^e+1 ≤ 2·∏_{p∈C(R)}p.
```

Proving a fixed finite root set therefore goes
beyond H2's requirement to bound just a, and may
be unnecessarily difficult.

**Current priority:** a uniform support-product gap,
particularly an actual unbounded-tail bound satisfying
(B), or another structural argument that directly
bounds a without also assuming e or root sizes bounded.

This note contains *no claim of a solved upper bound*.

## Much weaker gap target suffices for H2's upper bound

The previous `1.99999` target is **stronger than necessary**:
it would make the H2 residual branch empty after the
small-a certificates. The official assigned H2 needs only
a uniform upper bound on a, even if some admissible n exist.

Let `E_0=5^41`. For all e≥41 and positive a, the exact
balance forces

```text
F(P) ≥ 2*[2^a/(2^a+1)]*[E_0/(E_0+1)].
```

If one could prove a uniform support-product estimate
`F(P) ≤ 2−δ` with

```text
δ > 2/(E_0+1)
  = 2/45474735088646411895751953126
  ≈ 4.3980465 × 10^-29,
```

then define `t=(1−δ/2)*(1+1/E_0)`.
The strict inequality ensures `0<t<1`, and the
balance yields

```text
2^a/(2^a+1) ≤ t,
2^a ≤ t/(1−t).
```

This is an **explicit finite uniform upper bound on a**
conditional on the **UNPROVED** global gap estimate.
For example, the extremely weak numerical gap

```text
F(P) ≤ 2 − 10^-27
```

would already force **a≤90**. This follows from the
exact integer-rational checks

```text
F(90,41) < 2−10^-27 < F(91,41),
```

and monotonicity in a,e. No assertion is made that
the premise holds for actual H2 supports. This is a
precise research target substantially weaker than the
earlier 1.99999 bound.

Important qualification: a generic bound `F(P)<2`
or even `F(P)≤2−10^-30` is **insufficient by itself**
to bound a, because at fixed e=41 the exact ratio
approaches `2−2/(5^41+1)` as a→∞, which lies below
`2−10^-30`.

The missing work is not finite arithmetic but a
**uniform, global analytic/combinatorial estimate on
all source-compatible supports**. The exact verifier
`diagnostics/erdos1052_quantitative_gap_reduction.py`
checks both 1.99999 and 2−10^-27 thresholds.

Even the weaker gap `F(P) ≤ 2−10^-28` would imply the
explicit uniform bound **a≤94**, by the exact inequalities
`F(94,41)<2−10^-28<F(95,41)`. This threshold is closer
to the critical gap but remains **unproved**.

## Critical finite-cutoff correction: external predecessors

**An important logical caveat on earlier small-prime MILP searches:**
A prime q≤B that is incompatible with BOTH source orders
cannot be discarded simply because no selected p≤B satisfies
q|p+1. It might have its unique predecessor **p>B**.

This invalidates the naive reading of an optimization over primes
≤100000 in which every root-incompatible small q is required
to have a predecessor also ≤100000. Such a calculation is a
finite-model relaxation with an *artificial boundary condition*,
NOT an unconditional upper bound on the real
`P∩[1,100000]` of a possible unitary-perfect number.

**Explicit exact witness from the 40-prime set:** with B=10000,
the prime q=1999 lies below B but

```text
2^333 ≡ 1 (mod 1999),  5^999 ≡ 1 (mod 1999)
```

(both exponents odd), so it is incompatible with either
source for every a,e. Its UNIQUE supported predecessor is
p=15991, **outside the cutoff**:

```text
15991+1=8×1999, 15991>10000.
```

Thus a truncated root filter would wrongly discard q=1999.
The full 40-prime forest itself is NOT a unitary-perfect number;
this example tests the **boundary logic**, not existence.

### Newly formalized unconditional boundary implication

The accepted `support_prime_has_origin` theorem gives an
elementary statement valid for ANY cutoff B:

If q∈P, q divides neither 2^a+1 nor 5^e+1, and no
p∈P with p≤B has q|p+1, then

```text
∃p∈P, p>B and q|p+1.
```

A Lean candidate
`non_source_prime_requires_external_parent` was appended
to `diagnostics/Erdos1052ExactSupportGeneration.lean`
on this derivative research branch. It invokes the
already owner-kernel-accepted origin lemma, and the
isolated checker
`diagnostics/check_erdos1052_support_boundary_pinned.sh`
audits all four named theorem axiom reports.
The new fourth theorem is **not yet kernel accepted**.

### Boundary-aware combinatorial strengthening

For each *actual* large predecessor p>B, let Q_p denote
the distinct small primes q≤B with q≠2,5 and q|p+1.
Then, because the q are distinct primes,

```text
product(q∈Q_p) q | p+1,
thus  p ≥ product(q∈Q_p)q − 1.
```

A single huge parent may create several small descendants.
A rigorous finite-plus-tail proof must account for
this possibility; it cannot assume a separate large parent
for each boundary q. The product divisibility is elementary
but has **not yet** been kernel formalized here.

Therefore the previously reported finite MILP optimum
approximately 1.990115 cannot be used as a rigorous
bound for *arbitrary actual H2 supports*, even before
considering the infinite prime tail. Any future
proof of sufficient condition (A) must incorporate
boundary predecessors and simultaneous exponent constraints.

## A provable UNIFORM part of the infinite prime tail

The finite-cutoff correction above suggests a productive
way to split the unbounded tail rather than treating every
large supported prime in the same way.

Assume at least ONE of a or e is odd, so the already proved
3-source rigidity forces 3∈P and every other p∈P
to satisfy p≡1 (mod3). All odd successor prime factors
other than 5 stay inside P; none can repeat across
successor factors.

A standard-library exact sieve computes the **complete
list of individually eligible primes p≤B** (prime p,
p=3 or p≡1 mod3, all odd q≠5 dividing p+1 eligible
with multiplicity one, and no two descendant paths
colliding). The verified counts are

```text
B=100000      eligible primes = 450
B=1000000     eligible primes = 1615.
```

These counts are genuine UPPER bounds on the number
of actual supported primes ≤B, because each p∈P
must satisfy every eligibility test. This argument
DOES NOT rely on requiring all predecessors to
lie below B: the test concerns only descendants,
which are automatically smaller than p.

Let

```text
X_B = { p∈P : p>B and
        there exists q∈P with 3≤q≤B, q≠5, q|p+1 }.
```

By no shared odd successor, every p∈X_B has at least
one q≤B assigned to it, and two DISTINCT p cannot
be assigned the same q. Thus X_B injects into
P∩[1,B], and

```text
|X_B| ≤ |P∩[1,B]| ≤ 1615   (B=1000000).
```

Since all p∈X_B are ≥B+1, we obtain the rigorously
uniform and unbounded-exponent inequality

```text
sum_{p∈X_B} 1/p ≤ 1615/1000001 < 1/250.
```

Likewise

```text
prod_{p∈X_B}(1+1/p)
  ≤ (1+1/1000001)^1615 < 1.002.
```

These are **exact rational inequalities**, checked by
`diagnostics/erdos1052_uniform_boundary_tail.py`.
The combinatorial injection proof applies to all real
supports satisfying the stated 3-source condition,
with NO bound on a or e. This is a *new genuine partial
tail estimate*, not just finite sampling.

**Exact remaining gap:** the rest of the large support

```text
Y_B = {p∈P : p>B and every odd q≠5 dividing p+1
                 is also >B (or absent)}.
```

is NOT controlled by this estimate; its primes may
form large-only predecessor chains or source roots,
and their total reciprocal contribution may be
unbounded under the currently used necessary
conditions. Thus the bound for X_B does NOT establish
a bound for the full tail P_{>B}, does NOT prove
the earlier sufficient condition (B), and does NOT
yet imply a uniform upper bound for a.

The case **a and e both even** is also excluded from
the 1615 bound: in that parity branch the no-bad-mod3
support restriction does not necessarily hold. One
must handle it separately rather than silently
claiming the estimate for all H2 cases.

## Stronger bound for **all** parity branches, cutoff 10 million

The preceding 1615-count used the condition that 3 is
a source (at least one of a,e odd). The published ancestor
also proves `FiveSupport.no_pair_bad`: in **every**
actual five-only-repeated-odd-prime unitary balance,
there is at most ONE supported p≡2 (mod 3), even if
a and e are both even.

This permits an all-parity extension of the exact
recursive-successor sieve. Independently of residues,
the algorithm checks each prime p≤10 million for
squarefree successors, existence of all odd q≠5
descendants and absence of repeated descendant
primes. Results of deterministic C++17 sieve:

```text
B=1,000,000:
  eligible total 7,399
  eligible p=3 or p≡1 (mod 3): 6,005
  eligible p≡2 (mod 3): 1,394

B=10,000,000:
  eligible total 31,420
  eligible p=3 or p≡1 (mod 3): 26,080
  eligible p≡2 (mod 3): 5,340
```

**Every actual supported prime p≤B must be individually
eligible**, since the successor factors strictly decrease
and the ancestor's squarefree support forbids all
repeated odd successors. And the ancestor's
`no_pair_bad` says P has at most one p≡2 (mod3).
Consequently for **every** parity combination,

```text
|P∩[1,10^7]| ≤ 26080 + 1 = 26081.
```

Define `X_{10^7}` as the set of supported parent
primes p>10^7 having at least one supported odd prime
q≤10^7 (q≠5) dividing p+1.
Again, a shared q cannot occur for two parents, so
the injection into the small support is valid.
Therefore the **genuine uniform partial tail estimates**

```text
sum_{p∈X_{10^7}} 1/p
   ≤ 26081/10000001
   ≈ 0.00260809973919 < 1/250,

prod_{p∈X_{10^7}}(1+1/p)
   ≤ 10000001/9973920
   ≈ 1.002614919711 < 1.003
```

hold for **all original H2 parity branches**, and in
fact for every simple-five unitary balance without
the special e≥41 condition.

The finite counts were computed by a full
least-prime-factor sieve (not a probabilistic
primality test), with recursive descendant collision
checking. The 1,000,000 counts agree with an
independent standard-library Python implementation;
the 10,000,000 counts have a deterministic
standalone C++17 source with explicit assertions.
The final rational inequalities are independently
verified by `fractions.Fraction`.

Reproduce:

```bash
g++ -std=c++17 -O3 -Wall -Wextra -Werror \
  diagnostics/erdos1052_full_parity_boundary_envelope.cpp \
  -o /tmp/erdos1052-boundary
/tmp/erdos1052-boundary 1000000
/tmp/erdos1052-boundary 10000000
python3 -I -X utf8 diagnostics/erdos1052_full_parity_boundary_bound.py
```

**What remains UNBOUNDED:** the set of supported
primes p>10^7 that have NO odd successor q≤10^7.
This includes large-only prime chains and possible
source roots. The last displayed estimates are NOT
upper bounds for the complete tail
`P∩(10^7,∞)`, and therefore NOT a proof of the
uniform upper bound on a. They rigorously isolate
one controllable part of the infinite tail.

These are mathematical consequences of the original
prime-support facts plus **finite exact computational
enumeration**, but are not yet separate Lean
kernel-accepted theorems.
