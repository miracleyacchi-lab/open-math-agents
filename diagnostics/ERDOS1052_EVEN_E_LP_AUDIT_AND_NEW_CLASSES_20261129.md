# Erdős 1052 H2 — correct even-e source classes and new cross-source collisions

**2026-11-29 JST. Original H2 remains unsolved.** This note audits
an externally supplied suggested LP proof and develops exact new
source/successor exclusions. Every statement is tied to the **unchanged**
ancestor balance, not a guessed strengthening of H2.

## Critical errors in the suggested "H2 solved by LP" argument

1. **"For every even e, 13 | 5^e+1" is FALSE.**
   The exact multiplicative order of 5 modulo 13 is 4, so
   `13 | 5^e+1` **iff** `e≡2 (mod4)`.
   For example, e=4 yields `5^4+1=626=2·313` and
   `626 %13=2`.
   The original H2 requires `8∤e`, so even e splits
   into **two distinct branches**:
   `e=2·odd` (13 source) and `e=4·odd` (313 source).
   For odd e, 3 is the five source.

2. The pasted LP code **does not implement its claimed zero
   capacity for the prime 13**: it builds `q_consumers`
   and gives every factor q the inequality
   `sum_{p:q|p+1}x_p ≤ 1`, even q=13. There is no
   `≤0` constraint on q=13, no `x_13=1` mandatory
   source factor, and no forced 313→157→79 chain
   for e≡4(mod8).

3. The pasted LP only includes p=3 or p≡1 (mod3),
   which **excludes the entire valid even-even branch**
   requiring one unique p≡2 (mod3) to supply the 3
   in the support. The previously known fifth
   unitary-perfect number, with (a,e)=(18,4),
   has 11∈P, 11≡2(mod3), and satisfies the
   exact original balance. Therefore this LP model
   is NOT a relaxation containing every even-e H2 case.

4. The claimed optimal value `1.9817661920` is a
   **floating-point** result of `scipy.optimize.linprog`.
   No exact rational feasible dual is supplied in the
   pasted program. It cannot by itself certify an
   absolute mathematical upper bound.

5. Most importantly, the LP truncates at p≤10^6 and
   assumes all child primes have predecessors among
   those selected there. Real H2 supports may have
   **external parents above 10^6**. The condition
   `x_p ≤ x_q` for child q of selected p is correct;
   but it does not justify deleting a small q whose
   required parent is beyond the cutoff, nor does
   the LP's small-prefix optimum cap the large tail.

   The independently audited *full-parity* uniform
   reciprocal tail at B=10^6 is at most

   ```text
   beta_1M = 617869221/51200000000
           ≈ 0.01206775822265625.
   ```

   Even **pretending** the supplied LP decimal were a
   rigorous bound, its combination with the actually
   proved tail bound gives approximately `2.00597`,
   ABOVE the original finite-prefix target
   `2(1−β_100M)≈1.995564`. Thus the text's assertion
   that the missing tail is <0.001 and harmless has
   not been established.

6. The pasted argument about Fermat primes is not a
   substitute for a 3-source / odd exponent proof.
   In fact when e is odd, the already owner-kernel-
   accepted congruence restriction **a≡2(mod4)**
   handles the dyadic parity branch directly; there
   is no need to assume every Fermat number is prime.
   The paste also confuses a restriction on `v₂(a)`
   with an unrestricted statement about all 4|a.

**Verdict:** the uploaded LP outputs are useful exploratory
data, but they do NOT prove H2. The 92-root exact
dual in earlier PR #29 is a valid **internally rooted
finite-case** certificate, not an upper bound for an
arbitrary actual truncated support.

## Mathematically sound forced source chains

For all e≥1, the source depending on e satisfies

| Class | Source forced into P | Unique-successor consequences |
|---|---|---|
| e odd | 3 | no p∈P can have 3|p+1 |
| e=2·odd | 13 | 13→7, and no other p can have 7|p+1 |
| e=4·odd | 313 | 313→157→79, and no other p≠157 can have 79|p+1 |

In the first two classes the listed source prime
must not also divide any successor factor.
In e=4·odd the source 313 also excludes
p+1 divisible by 313 for every p∈P.

These are genuine consequences of the published
unitary-perfect balance and squarefree odd support.

## Two new infinite dyadic-exponent exclusions above the finite a≤240 scan

For EVERY odd t, and e even with 8∤e,
we obtain the following TWO forbidden dyadic classes:

```text
a ≠ 750*t,     a ≠ 778*t.
```

**Case a=750t, e=2·odd:**
13 divides BOTH `2^a+1` and `5^e+1`,
so q=13 occurs twice in the sources.

**Case a=750t, e=4·odd:**
3001 is prime, divides `2^750+1` and
hence `2^a+1`. The successor
`3001+1=3002=2·19·79` supplies 79.
Independently 313 divides `5^e+1`,
and its forced successor chain
`313→157→79` supplies 79 again.
Thus 79 occurs in two DIFFERENT successor
factors, contradicting squarefree odd support.

**Case a=778t, e=2·odd:**
51349 is prime, divides `2^778+1`
and hence `2^a+1`. Its successor
`51349+1=51350=2·5²·13·79`
contains 13, which is already present
in the source `5^e+1`.

**Case a=778t, e=4·odd:**
The same 51349 successor contains 79,
which is also in 157+1 from the forced
five-source chain `313→157→79`.
Again a duplicate.

All primes 13,19,79,157,313,3001,51349 are
verified by exact trial division, and the
source divisibilities hold for arbitrary odd
multipliers because `x^d+1|x^(d·t)+1`.
The script `diagnostics/erdos1052_a750_a778_even_e_certificates.py`
verifies the finite prime/modular seeds and
tests several odd multipliers independently.

These classes lie beyond the already checked
finite a≤240 region and include explicit
**displayed-exponent admissible pairs**
`(a,e)=(750,44),(750,46),(778,44),(778,46)`.
The former example e=42 used in an early
exploratory note is NOT displayed-H2 admissible
because `42 mod 12=6`, forbidden by the
published e residue condition; e=46 fixes this.

We have NOT claimed that these pairs would
otherwise satisfy all global prime-support
or source-factor constraints; their contradictions
show they cannot occur under the balance.

The additional mathematically valid e=2·odd,
a=258·odd witness is **not counted as an
independent new global exclusion**, because
13 already divides `2^258+1`, so this a
family has an even more direct same-source /
successor collision. Exact valid but redundant.

## Scope and next priority

These are infinite arithmetic progressions of
dyadic exponents, **not a uniform upper bound
on a** and not an H2 proof. The decisive
missing theorem remains a global bound on
normalized finite-prefix abundancy for all
ACTUAL source-exhaustive, collision-free,
budget-matched support forests, correctly
allowing external predecessors above cutoff.

We have NOT changed the original H2
statement or submitted any "solved" claim.

## Exact integral feasible countermodels to the CORRECTED local LP

We do not need to trust an LP solver to demonstrate that the
suggested local relaxation cannot produce the required
universal support-product bound. A second independently
trial-divided Python certificate stores TWO **binary feasible**
finite prime sets, each p≤1,000,000, with all p+1
odd-prime descendants present, no repeated q≠2,5,
and the appropriate forced source prime included.

### Even e≡4 mod8, odd a (66 primes)

- 3 and 313 both belong to the forest, as the
  2-source and 5-source prime factors respectively.
- Neither 3 nor 313 has any selected prime parent,
  so no successor reuses those already consumed sources.
- Every other p is 1 mod3, exactly as the accepted
  odd-a 3-source theorem requires.
- ALL odd successor prime factors occur to exponent
  exactly one and have a unique parent.
- Yet the exact support product is

```text
7662477704329444291791735135751545918093695610918010880000000000000000000000000000000000000000000000000000000000000000
/3826302658929744754638461529999513427159716604299903463887056142660527880448550967423162190105323914851414107992734173
≈ 2.002580137367575  > 2.
```

### Even e≡2 mod4, even a (70 primes)

- The **mandatory 13** is selected and has NO parent;
  its full descendant 13→7 is included.
- 3 is included and has exactly one supported predecessor
  b=11, which is the **only** p≡2 mod3. This respects the
  published `no_pair_bad` restriction and the new
  forced-three theorem for the even-even branch.
- ALL other odd successors have unique parents and
  every prime's entire descendant closure is selected.
- Still the EXACT product is

```text
12554203470773361527671578846415332832204710888928069025792000000000000000000000000000000000000000000000000000000000000000
/5667525739245270363987006421365470416787444735381991847353328139973268494813101101853872341487786304239097296721478478693
≈ 2.215111858044278 > 2.
```

These **are not unitary-perfect numbers**. In fact
the true unitary-perfect normalized support abundance
under positive exponents must be below 2; these local
mock forests exceed it. Their source roots have NOT been
shown globally compatible with one common exponent pair,
and full source exhaustion and the two valuation budgets
have NOT been imposed.

The exact verifier
`diagnostics/erdos1052_corrected_even_e_lp_countermodels.py`
uses only deterministic trial division and exact
`fractions.Fraction` products, and checks the FULL
binary graph constraints directly without any LP package.
It proves that **even correctly enforcing the 13/313
source occupancy and the right parity-dependent
mod-3 support restriction cannot by itself prove
a finite support-product upper bound below 2**.

This defeats the proposed idea that adding one
missing "13 budget=0" constraint to the pasted
LP immediately yields a complete H2 proof. New global
source-root exponent compatibility, all source factors,
and exact dyadic/five valuation budgets are still essential.
