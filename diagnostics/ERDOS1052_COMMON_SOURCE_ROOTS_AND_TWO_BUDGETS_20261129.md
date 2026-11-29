# Erdős1052 H2 — exact 47-prime common-exponent countermodel and two-budget closure criterion

**Research, 2026-11-29. Original H2 is OPEN.**
This supplements the entirely exact 14-coordinate dual bound for
internally rooted forests ≤100,000 in
`ERDOS1052_EXACT_INTERNAL_ROOT_DUAL_100K_20261129.md`.

## Why root orders alone do not close the finite-prefix problem

A second numerical exploration extended the same properly
successor-CLOSED, no-collision forest model from 100,000 to
1,000,000. The result contains a **47-prime exact witness**
using 14 individually source-compatible roots, with every
root compatible with ONE common pair (a,e):

```text
a = 3149241772646884164364116498962973363834,
e = 5841817.

Roots = {3,823,1993,38953,49957,63949,72949,
         102397,125149,126949,255847,635197,
         639949,819157}.
11 roots divide 2^a+1; 3 roots divide 5^e+1.
```

Both huge exponents pass every **DISPLAYED ORIGINAL H2
EXPONENT-ONLY condition**, including e≥41, e≡1 mod6,
8∤e, all original finite forbidden e divisors,
dyadic factorization exclusions and displayed
a-mod-6/10/14 restrictions.

Full exact-rational abundancy:

```text
F(P) =
12379400392853802748991242240000000000000000000000000000000000000
/6191044562869833471992969629213982983215278521458774502472942823

2(1−β) = 817383079353887/409600000000000
         ≈ 1.99556415858

2(1−β) < F(P) ≈ 1.9995657061 < 2.
```

This shows that **source-order compatibility of all roots
with one common exponent pair**, plus descending prime
successor closure, no repeated odd successor and the
stated H2 exponent congruences are STILL INSUFFICIENT
to prove the missing finite-prefix product bound.

This is **NOT a unitary-perfect number**, because the
ACTUAL source factors have not been fully included and
their ordinary prime occurrences are not disjoint:

- `277` is prime and divides one of `2^a+1` or
  `5^e+1`, but 277 is absent from the mock support.
- 13 is already a non-root successor prime of another
  included prime, yet `13|2^a+1` too, creating an
  impermissible ordinary-prime duplicate.
- The successor two-adic cost is only **127**, while
  the assumed exponent a is the above 40-digit integer.
- The successor five-adic cost is only **37**, while
  the assumed exponent e is **5,841,817**.

All these negative findings are proven by exact
trial-division primality tests, modular exponentiation,
prime-factorization and rational arithmetic in the
standard-library-only file
`diagnostics/erdos1052_47prime_common_source_mock.py`.
The original identity (E) is not satisfied, so **this
does NOT disprove Erdős 1052 or its H2 reduction**.

### Critical optimization audit

A FIRST exploratory solver mistakenly omitted the constraint
`selected_parent ⇒ selected_odd_prime_child`. It reported
an invalid 63-prime set with abundance>2. The independent
strict prime-factor audit detected this missing successor.
The claim was withdrawn before committing a certificate.
The corrected source-descendant model has all closure
and no-collision implications; the exact 47-prime
certificate is independently audited without trusting the
optimizer. The local 100,000 exact dual certificate was
also independently rederived with complete closure.

## Exact structural theorem: only TWO valuation budgets remain

The true, fully source-closed prime forest gives a
particularly useful complete fixed-exponent criterion.

Let `A=2^a+1`, `B=5^e+1`, and let P be the full
odd-prime ≠5 closure of ALL ordinary prime factors in
both A and B, including recursively all ordinary odd
prime factors of p+1 for each p∈P.

**Assume unique prime ownership:** every q≠2,5 WHICH OCCURS
appears to total exponent exactly one across A,
B, and the entire successor product. This requires
source squarefreeness, complete source exhaustion,
no source/source overlap and no source/successor
or successor/successor collision.

Under those assumptions, for EVERY prime q other
than 2 and 5 the q-adic valuations on BOTH sides
of the unitary-perfect identity agree automatically.
Since v₂(A)=0, v₂(B)=1, v₅(B)=0, and 5∉P,
the ORIGINAL identity

```text
A·B·∏_{p∈P}(p+1)
  = 2^(a+1)5^e∏_{p∈P}p
```

is **equivalent**, by unique prime factorization, to
just TWO additive equations:

```text
  sum_{p∈P} v₂(p+1) = a,
  v₅(2^a+1) + sum_{p∈P}v₅(p+1) = e.      (BUDGETS)
```

The forward direction follows by comparing valuations.
The reverse direction uses **all** prime valuations:
unique prime ownership settles q≠2,5 and (BUDGETS)
settles q=2,5. Every term is a finite positive integer.

This is a mathematically exact **fixed-(a,e)
characterization**, not a proof that there are
finitely many exponent pairs and not H2's missing
global upper bound.

An independent exact standard-library test
`diagnostics/erdos1052_two_valuation_budget_equivalence.py`
checks **all 160 pairs** 1≤a≤20,1≤e≤8, comparing
the original full integer equality with
`unique_ownership AND both_budgets`.
They agree for all 160 and reproduce exactly the
three ALREADY KNOWN examples in that box:
60, 87360, 146361946186458562560000.
The first two have e=1 and do not belong to the
e≥41 H2 residual class.

## The missing theorem for the ORIGINAL H2 upper bound

The 100,000 finite dual and the 1,000,000 mock show
that **neither** of these approximations suffices:
1. separately valid root orders and a closed collision-free
   selected successor forest;
2. even a common pair (a,e) serving every selected root,
   if other sources are allowed to be omitted and the
   2/5-adic budgets are not enforced.

A successful finite-prefix theorem must include:
- ALL prime divisors of the actual giant sources,
  not merely hand-selected roots;
- ordinary-prime disjointness across BOTH sources and
  ALL successors;
- exact 2- and 5-adic budgets;
- possible parents above any finite cutoff.

The original H2 remains open because none of these
conditions has yet been shown to imply one uniform
upper bound on a=v₂(n) for all unbounded e.

## Verification levels

- Exact finite 100,000 dual: standalone rational proof
  certificate checked independently, **not Lean accepted**.
- Exact 47-prime near-miss mock: trial division, modular
  exponentiation, fractions; **not an actual solution**.
- Exact two-budget fixed-pair theorem: elementary
  mathematical proof and 160-pair integer regression.
- No CI run has been observed completed as of this
  research checkpoint; no original-problem formal
  proof claim is made.

Original published parent:
`lefttosolve2/open-math-agents/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean`.
