# Erdős 1052 H2 — current exact finite-root dual & prime-budget research handoff

**2026-11-29 JST. OFFICIAL H2 OPEN.** The original pinned theorem
requires an ABSOLUTE a=v₂(n) upper bound independent of n and
e=v₅(n)≥41. This branch DOES NOT establish such an A.

## Already accepted auxiliary Lean components

The owner has supplied successful pinned checker results for:
14 original odd-five auxiliary lemmas; 5 cross-factor
lemmas (PR #18); 9 source-successor lemmas (PR #19);
3 exact support-generation lemmas (PR #23); 3 odd-a
mod-three lemmas (PR #24); and 7 three-rigidity
auxiliary lemmas (PR #27): **41 primary accepted
auxiliary declarations**. The exact full no-3 cutoff128
mathematical theorem remains an arithmetic certificate,
not a single Lean theorem. Separate e67/e94 results
are not included in the 41.

The seven normalized-gap and 19/25 infinite-multiple
candidate declarations in parent research PR #28
have NOT been owner-kernel accepted as of this record.

## Existing global structural/analytic reduction

The squarefree odd prime support forest is descending,
each non-5 odd prime has one source or one parent,
and its full finite closure is uniquely determined
for each fixed (a,e). The original balance gives

```text
H(P,e) = (1+5^-e) prod_{p∈P}(1+1/p)
       = 2-2/(2^a+1).
```

Therefore a uniform a upper bound is equivalent to
a uniform positive gap H(P,e)≤2−δ for all ACTUAL H2 n.

A rigorously derived, independently computer-audited
all-parity uniform reciprocal tail for primes >10^8 is

```text
β = 1816920646113/819200000000000 < 1/450.
```

A sufficient BUT UNPROVED target is one finite-prefix gap:
`(1+5^-e) prod_{p∈P,p≤10^8}(1+1/p)
≤2(1−β)−10^-8`, which would imply a≤27
and together with exact low-a exclusions make H2 empty.
No such universal finite-prefix inequality has been proved.

## THIS BRANCH: new exact 100k rational dual certificate

A deterministic standard-library source-order and
recursive-successor sieve for odd e identifies
450 locally eligible primes and 92 possible
source roots below 100,000.

A sparse **14-coordinate exact rational LP dual**
is given explicitly in
`diagnostics/erdos1052_exact_internal_root_dual_100k.py`.
It checks 92/92 source-root subtree inequalities
and the rational bound

```text
sum dual = 344981846697/500000000000
         < exact 15-term lower bound on log(39911/20000).
```

Consequently **every closed collision-free forest
whose FULL set of prime roots is internally sourced
and all of whose primes are ≤100000** has support
product <39911/20000=1.99555.
This has been verified independently of numerical
LP optimization by exact fractions.

Because an actual H2 odd-e solution (if any)
requires F(P)>1.99555, it follows that some
**source-root prime r>100000 must divide
2^a+1 or 5^e+1**. This is a computer-assisted
source-root LOWER bound, not an upper bound on a.

**Boundary caveat:** for the actual finite prefix
P∩[1,100000], a small prime may have a parent
outside 100000; it is then NOT an internal source
root. The dual result cannot be applied as a global
finite-prefix bound without accounting for those
external parents.

## New exact 47-prime COMMON-source near-miss

`diagnostics/erdos1052_47prime_common_source_mock.py`
independently verifies a forest of 47 primes,
all successors descending and squarefree,
with 14 roots simultaneously compatible with
ONE explicit pair of huge exponents (a,e) satisfying
the DISPLAYED ORIGINAL H2 exponent-only filters.
Its exact product is strictly between
`2(1−β)≈1.995564` and 2.

**This forest is NOT unitary-perfect!** The true
sources force extra prime 277, source prime 13
appears as a nonroot successor too, and the
two-adic successor budget is 127 versus the
40-digit a, while the five-adic successor
budget is 37 versus e=5,841,817.
It demonstrates that common root-order signatures
do NOT replace full source exhaustion or budgets.

A preliminary 63-prime exploratory optimizer was
INVALID because it omitted parent⇒child closure;
the error was caught in an independent strict audit
and that mock was never committed as a proof.
The corrected 47-prime mock IS closed and is
fully checked by the standalone exact arithmetic code.

## Exact two-budget equivalence

Once P is the FULL prime successor closure of
ALL odd q≠5 dividing the two source factors,
and every such ordinary prime occurs exactly
once across both sources and all successor factors,
the unitary-perfect balance is equivalent to the
TWO equations

```text
sum_{p∈P} v₂(p+1)=a,
v₅(2^a+1)+sum_{p∈P}v₅(p+1)=e.
```

All other prime valuations agree by unique prime
ownership. This is an elementary fixed-pair
prime-factorization equivalence, NOT a bound on
the unbounded exponent pairs.

`diagnostics/erdos1052_two_valuation_budget_equivalence.py`
rechecks 160 fixed exponent pairs; equality with
the original full integer unitary balance holds in
every one, giving exactly the known controls
60, 87360, 146361946186458562560000.

## Reproducibility

Three Python-stdlib exact certificates, no numerical
optimizer or probable-prime oracle needed:

```bash
python3 -I -X utf8 diagnostics/erdos1052_exact_internal_root_dual_100k.py
python3 -I -X utf8 diagnostics/erdos1052_47prime_common_source_mock.py
python3 -I -X utf8 diagnostics/erdos1052_two_valuation_budget_equivalence.py
```

Or from a Windows Git Bash main checkout, run the
branch-pinned scratch-only script
`diagnostics/check_erdos1052_exact_dual_and_budgets.sh`.
The dedicated Actions workflow is included, but
no completed CI status or new Lean kernel acceptance
is claimed for these three mathematical certificates.

## Decisive next task

Derive an ACTUAL universal upper bound on the
normalized finite-prefix product by enforcing
source exhaustion, ordinary-prime uniqueness,
BOTH valuation budgets, and possible externally
parented small primes, simultaneously. It is
mathematically incorrect to assert H2 solved from
a standalone local forest LP optimum or a fixed
finite source-order table.

No official solved-claim branch or PR is warranted.

Research-only draft PR:
https://github.com/miracleyacchi-lab/open-math-agents/pull/29

Original pinned reduction:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean

## Owner-machine exact arithmetic validation — 2026-11-29 JST

The repository owner ran the branch-pinned `check_erdos1052_exact_dual_and_budgets.sh`
from Git Bash and reported the following actual output:

```text
EXIT_CODE=0
EXACT_DUAL_ALL_92_ROOT_CONSTRAINTS_ACCEPTED
EXACT_COMMON_A_E_SOURCE_COMPATIBLE_47_PRIME_FOREST_ACCEPTED
EXACT_TWO_VALUATION_BUDGET_EQUIVALENCE_160_PAIRS_ACCEPTED
ALL_THREE_EXACT_RESEARCH_CERTIFICATES_ACCEPTED
```

All THREE exact arithmetic certificates have now been independently reproduced
on the owner's machine. These are standard-library exact integer/Fraction
checks; none of them is a new Lean proof of H2, and the 47-prime control
is deliberately NOT a unitary-perfect number. Prior status statements
that these certificates had only run in the research sandbox are superseded.
