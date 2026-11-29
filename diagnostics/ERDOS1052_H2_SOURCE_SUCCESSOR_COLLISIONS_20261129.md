# Erdős 1052 H2: same-source prime–successor collisions

**2026-11-29 JST**. Research-only supplemental deductions. The original
H2 demands a **uniform upper bound** for a=v₂(n) and remains UNSOLVED.
The new Lean declarations are CANDIDATES until the owner-machine
pinned checker returns a kernel/axiom acceptance verdict.

## Exact ancestor and one-prime budget

Under the unchanged parent and its one-repeated-odd-prime hypothesis,

```text
n = 2^a * 5^e * product_{p in P} p,
(2^a+1)(5^e+1) product_{p in P}(p+1)
   = 2^(a+1)5^e product_{p in P}p,    (E)
```

where P is a set of distinct odd primes not including 5.

The already merged `FiveSupport.simple_prime` proves that any
prime q≠2,5 dividing any one selected source F in the left side
cannot have q² dividing F. A prime q that divides an external
source F=2^a+1 or F=5^e+1 **and** p+1 for p∈P would occur
at least twice on the left of (E), but only once on the right.
This contradiction is independent of the parity of e.

Call this a **source–successor collision**; it differs from both:
- cross-factor collisions between `2^a+1` and `5^e+1`;
- successor triangles involving two distinct factors `p+1`,`r+1`.

## Universal odd-multiple theorem

Let b be 2 or 5. Suppose distinct primes p,q outside {2,5} satisfy
`p | b^d+1`, `q | b^d+1`, and `q | p+1`.
Then every odd t satisfies:

- b=2: **a≠d*t**, for all parities of e.
- b=5: **e≠d*t**, for all values of a.

Proof: because t is odd, `b^d+1 | b^(d*t)+1`.
The source forces p into P and retains q as a prime divisor
of the source. But q also divides p+1, causing a duplicate
copy of q on the LHS. This contradicts `simple_prime`.
No finite scan is needed for this universal implication.

## Exact witnesses

| Source b | d | p prime | q prime | Implication |
|---:|---:|---:|---:|---|
| 2 | 38 | 457 | 229 | a≠38*t for any odd t |
| 2 | 42 | 1429 | 13 | a≠42*t for any odd t |
| 2 | 78 | 313 | 157 | a≠78*t for any odd t |
| 5 | 254 | 18797 | 13 | e≠254*t for any odd t |
| 5 | 2162 | 12973 | 13 | e≠2162*t for any odd t |

For each row: p and q are primes; `pow(b,d,p)=p-1`,
`pow(b,d,q)=q-1`, and `(p+1)%q=0`.
These are deterministic exact integer checks, not probable-prime tests.

The e=254 example has a **redundant conclusion**:
18797≡2 (mod 3), and the already merged
`FiveSupport.prime_support` result can also exclude its
occurrence in `5^e+1`. The source–successor method remains valid,
but this is not credited as a new independent obstruction.

The e=2162 example is more instructive:
p=12973 and q=13 are both 1 (mod 3), so the *single-factor*
mod-3 support restriction alone does not eliminate them.
The exponent seed e=2162 survives the previous
**displayed finite exponent-divisibility filter**:
e≥41, 8∤e, and e mod(2h)≠h for each h in
{5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}.
This does NOT establish that e=2162 survives every other
published or derived global support obstruction.

## New infinite prime-support residue condition

If e=2t with odd t (equivalently e≡2 mod4), then
13 | (5²+1)=26 | (5^e+1). Hence 13 is a source prime.

For **every p in P**, `13 ∤ p+1`; otherwise the factor
`5^e+1` and the successor `p+1` supply two copies of 13.
Equivalently:

```text
e ≡ 2 mod 4  ==>  every p in P satisfies p % 13 != 12.
```

This is a uniform restriction on the entire potential prime
support, not a finite list of forbidden exponents. It does not
bound a=v₂(n).

The source file has **nine** named supplementary Lean declarations,
including both universal odd-multiple lemmas, four finite instances,
and the mod-13 support restriction. It is deliberately isolated
from previously unverified research files.

## Independent arithmetic and Lean reproduction

```bash
python3 -I -X utf8 diagnostics/erdos1052_source_successor_audit.py

cd ~/open-math-agents
git fetch origin research/erdos1052-source-successor-collisions-20261129
mkdir -p .oma
git show FETCH_HEAD:diagnostics/check_erdos1052_source_successor_pinned.sh > .oma/check-source-successor.sh
bash .oma/check-source-successor.sh > .oma/source-successor-result.txt 2>&1
echo "EXIT_CODE=$?"
grep -E 'ACCEPTED|error:|FAILED|Missing Lean|Unexpected axiom' .oma/source-successor-result.txt | tail -80
```

Expected success marker (not yet observed):
`ERDOS1052_SOURCE_SUCCESSOR_NINE_LEMMAS_LEAN_KERNEL_ACCEPTED`.

The previous cross-factor **five** lemmas were already
confirmed by the owner machine with `EXIT_CODE=0` and
`ERDOS1052_CROSS_FACTOR_FIVE_LEMMAS_LEAN_KERNEL_ACCEPTED`
(see the parent research PR #18). Do not confuse that accepted
file with these nine new unverified declarations.

## Bounded scan

The standard-library-only script also enumerates same-source
collision witnesses for prime p≤250000 and minimal seed d≤2500.
This bounded scan is a regression check and exploration aid.
No finite scan establishes the assigned H2, whose key missing
step is a uniform bound on the dyadic exponent a.
