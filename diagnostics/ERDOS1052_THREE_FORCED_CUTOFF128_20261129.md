# Erdős 1052 H2: the prime 3 is FORCED in the sole-repeated-five branch

**2026-11-29 JST. New conditional structural theorem, not the complete
Erdős 1052 H2 uniform upper bound.** A fully explicit elementary proof
and an independent exact Python arithmetic certificate are supplied.
This new theorem is **NOT yet Lean-kernel accepted**.

## Precisely stated theorem

Let a,e be positive integers, e≥2, and let P be a finite set
of distinct odd primes, none equal to 5. Suppose

```text
(2^a+1)(5^e+1) ∏_{p∈P}(p+1)
 = 2^(a+1) 5^e ∏_{p∈P}p.                 (E)
```

**Then 3∈P.**

In particular, every hypothetical unitary-perfect
`n=2^a5^e∏_{p∈P}p` with 5 its only repeated odd prime
must be divisible by 3. This applies to the exact
original H2 residual e≥41 class, independently of
the additional 8∤e and congruence assumptions.

This does **not** establish H2's still missing upper
bound a=v₂(n)≤A, nor establish finiteness of all
unitary-perfect numbers. The general question whether
every unitary-perfect number is divisible by 3 is
historically open; this proves a special restricted
shape only, and no priority claim is made.

## Proof from the published balance

Assume for contradiction 3∉P. Since an odd a makes
3|2^a+1 and an odd e makes 3|5^e+1, the published
source-support closure implies both a and e are EVEN.

Every p∈P is then 1 modulo 3: if p≡2 (mod3),
3|p+1 and successor closure would force 3 into P.
Thus every p∈P is an odd prime ≥7, ≡1 (mod3).

The ancestor's `FiveSupport.simple_prime` and
`no_pair_bad` and the independently owner-accepted
prime-successor lemmas show:
- all odd primes q≠5 dividing a successor p+1 lie in P;
- no odd q≠5 can occur twice in a successor or across
  two distinct successor factors;
- any odd successor q of odd p has q<p.
Hence every prime forms part of a finite descending
successor tree with a UNIQUE upward predecessor.

### Small primes ≤128

Individually examine every prime p≤128 with p≡1 mod3.
A prime p is allowed only if all odd q≠5 dividing p+1
have exponent exactly 1, are recursively allowed, and
no descendant can occur twice. Because successors
strictly decrease, this is an exact finite induction.

The **complete list** of individually eligible primes is

```text
S = {7,13,19,31,37,61,73,79,103,127}.
```

Thus `P∩[1,128]⊆S`, and multiplying the positive
factors `1+1/p` gives an EXACT rational upper bound:

```text
F_small ≤ ∏_{p∈S}(1+1/p)
        = 6710886400/4601725747.
```

### ALL primes above 128

Let B=128. Every supported p>B has a descending
successor path that either first enters [1,B], or
ends at a terminal supported leaf ℓ>B.

**Path entering the small prefix.** Every small
q∈P has at most one upward predecessor. The
ancestors on such a path satisfy
`r_(j+1)−1 ≥ 2(r_j−1)`.
If its first large ancestor r_0>B, the sum of
reciprocals of all large ancestors is at most
`2/B=1/64`. There are at most |S|=10
possible small q, so all paths of this type
contribute ≤10/64=5/32.

**Path ending in a large leaf.** A leaf ℓ has
no odd-prime successor q≠5, hence

```text
ℓ+1=2^k5^t, k≥1, t≥0.
```

Since 3∉P every supported ℓ≡1 mod3. As
2≡5≡−1 mod3, this forces **k+t odd**.
Every ancestor chain of ℓ has reciprocal sum at
most `2/(ℓ−1)`, which is ≤`4/(2^k5^t)`
because `ℓ>B≥128`.

Summing over ALL k≥1,t≥0 with k+t odd and
2^k5^t>128, including composite ℓ candidates
to keep the bound generous, yields the exact
double geometric sum

```text
t=0, odd k≥9:                 1/96
t=1, even k≥6:                1/60
t=2, odd k≥3:                 2/75
t=3, even k≥2:                4/375
t≥4 (both parities):          11/2250
-------------------------------------
TOTAL                         499/7200.
```

Therefore the **ENTIRE infinite reciprocal tail**
for this no-3 branch satisfies

```text
Σ_{p∈P,p>128}1/p
 ≤ 5/32 + 499/7200
 = 203/900 < 1.
```

For finitely many nonnegative terms x_i with sum s<1,
`∏(1+x_i)≤1/(1−s)` (expand the finite product and
compare subset products with powers of s). Thus

```text
F_tail = ∏_{p∈P,p>128}(1+1/p)
      ≤ 900/697.
```

Combining with the exact small prefix:

```text
F(P)=∏_{p∈P}(1+1/p)
 ≤ (6710886400/4601725747)·(900/697)
 = 6039797760000/3207402845659
 ≈ 1.88308050177559.             (U)
```

### Contradiction in all remaining exponent cases

On the other hand, divide the original balance (E)
by `2^(a+1)5^e∏p` to obtain

```text
F(P) = [2^(a+1)/(2^a+1)]·[5^e/(5^e+1)].
```

The RHS is strictly increasing with a and e.

1. **a even and a≥6**, with e even and e≥2:
   `F(P)≥F(6,2)=320/169≈1.893491124`,
   strictly **greater than** (U). Contradiction.
2. **a=4:** 17=2^4+1 is prime, so 17∈P by the
   ancestor's source closure. But 17≡2 mod3 and
   3|17+1, forcing 3∈P. Contradiction.
3. **a=2:** the exact 2-adic valuation of (E)
   gives `a=Σ_{p∈P}v₂(p+1)=2`.
   Every odd supported p contributes at least
   one, so |P|≤2. Since all p∈P are 1 mod3
   and ≥7, even the MOST generous upper bound
   is `F(P)≤(8/7)(14/13)=16/13`.
   But `F(2,e)≥F(2,2)=20/13`, contradiction.

The no-3 hypothesis has now been eliminated for
all positive a and all e≥2. Therefore **3∈P**.

## Exact verification

`diagnostics/erdos1052_three_forced_cutoff128.py`
uses two independent prime-successor closure procedures,
full trial division, a fully explicit 5-term geometric
series, and exact `fractions.Fraction` inequalities.

To reproduce:

```bash
python3 -I -X utf8 diagnostics/erdos1052_three_forced_cutoff128.py
```

Expected concluding line:
`ERDOS1052_THREE_MUST_DIVIDE_SOLE_REPEATED_FIVE_UNITARY_PERFECT_CERTIFICATE_ACCEPTED`.

This is a **human-checkable mathematical proof with an
exact finite integer certificate**. The new theorem has not
yet been expressed as one kernel-accepted Lean declaration.
No original H2 proof PR has been submitted.

## Implication for future upper-bound research

Since the other parity branches already force 3 directly
from a source, all remaining H2 cases have 3∈P.
In the previously difficult **a/e both even** branch,
3 cannot divide either source. Its unique predecessor
must therefore be exactly one supported prime b with
b≡2 (mod3), and no other supported prime has that residue.
This gives a new structural split worth formalizing
next. It is still NOT an upper bound on a.
