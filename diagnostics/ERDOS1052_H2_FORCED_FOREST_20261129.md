# Erdős 1052 exact forced-forest reconstruction and global budget audit
2026-11-29 JST. Research checkpoint. **H2 is unsolved.**

## Exact pinned target
The current upstream main parent has blob
`bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. PR
https://github.com/lefttosolve2/open-math-agents/pull/42923
is merged. Its H2 is the original uniform a-bound in the branch
e>=41, 8 not dividing e, with its displayed exclusions, and 5 as
the sole repeated odd prime. No original premise or conclusion
is modified here.

## Global structural theorem (elementary proof, formalization candidate)

Let P be the distinct odd primes other than 5 in the exact balance
(2^a+1)(1+5^e) product_{p in P}(p+1)
=2^(a+1) 5^e product_{p in P}p.

For every q in P there is exactly one occurrence of q as a prime
factor on the left side. This occurrence is either in one of the
two external source factors or in p+1 for a unique p in P.
If q divides p+1, q<p: q is odd and p+1 even, so (p+1)/q
is a positive even integer and q< p follows from p>=3.
The directed graph with edge p -> q for such divisors thus has
no cycles, with unique incoming edge at each non-root. Each root
comes from an external source. Every odd prime factor other than
5 of a source or successor is in P by the merged simple_prime.

In particular, the complete P is exactly the finite recursive
closure of the ordinary prime divisors of the two sources.
Proof of the reverse inclusion: if a support prime were outside
the closure, take the largest such prime. It is not a root;
it has a strictly larger predecessor. By maximality this predecessor
is in the closure, so its successor q belongs there too, a contradiction.

Consequently fixed (a,e) determine **at most one** simple support P
and therefore at most one possible n. This is stronger than treating
the unknown support as an arbitrary finite set. It does not prove
there are finitely many exponent pairs.

This argument is closely related to the factor-chain method in
Graham (1989) and is not claimed to be a previously unknown
mathematical theorem. The exact H2-specific computational
reconstruction and candidate formalization are the outputs here.

## Exact rejection tests on partial forests
Every discovered root forces its full descendant tree. A prime
may not be used twice (even across sources or their descendants);
a square of an ordinary odd prime is forbidden. Compute the total
2- and 5-adic weight t,f already spent in the sources and known
successors. Necessarily t<=a+1 and f<=e. Every missing prime costs
at least one extra factor of two in its successor.

Set K equal to the currently forced support, and
R_K=(1+2^(-a))(1+5^(-e)) product_{p in K}(1+1/p).
It must be <=2. For an upper bound, put m=a+1-t and list
the m smallest eligible remaining primes in increasing order.
Eligibility is tested using only necessary conditions: no known
support prime or 2 or 5, no odd-e bad residue, no odd square
or reuse of an already-forced prime in its successor, and no
individual violation of the remaining valuation budgets.
All genuine remaining primes obey these restrictions, so their
product of abundancy factors is at most the product for the
m smallest eligible primes. If the upper bound is strictly
below 2, reject. If fewer than m eligible primes have been
enumerated within the finite search bound, do NOT apply that
upper bound. All comparisons are exact integer products.

For each source the script enumerates all its prime divisors
<=100000 via multiplicative orders. After removing those and
2,5, a residual >1 and <=100000^2 is proved prime by the absence
of a smaller prime factor; larger residuals remain unknown.
Every discovered successor is then factored by exact trial
division, guaranteed to cover its square root. Integer
abundancy comparisons use BigInt, not floats. When both
sources are fully factored, the unique candidate can be
accepted or rejected by the original balance. Incomplete
forests not refuted by necessary conditions are unresolved.

## Actual executed scan
Bounds a=1..512, e=41..512; exact displayed H2 filters from
the pinned source, not a claim about all global conditions.
All categories disjoint, first applicable rejection wins.

| Category | Count |
|---|---:|
| Pairs passing displayed H2 exponent filters | 22320 |
| Internal source/descendant collision | 12444 |
| Source 5 prime mod-3 violation | 6510 |
| Collision across forced forests | 1115 |
| 2/5-adic budget exceeded | 115 |
| No remaining two-adic budget for missing root | 63 |
| Rational abundance upper bound below 2 | 39 |
| Unresolved | 2034 |
| Solutions in examined H2 box | 0 confirmed |

20286 pairs rejected by necessary conditions, approximately 90.89%
of this finite box; **2034 unresolved** (312 odd e, 1722 even e).
This percentage is NOT proof completion and does not exclude
all pairs in the box. In particular the first unresolved examples
have a=43, e=44,46,58,62,82,92. No a<=42 remains unresolved
in this particular box. This is not an unrestricted upper or lower
bound on a, nor a proof about any e>512.

Regression cases (a,e)=(2,1),(6,1),(18,4) each return
exact_solution, corresponding to known unitary-perfect numbers
60, 87360 and 146361946186458562560000. These are outside H2.
This checks that the algorithm does not reject known valid cases
of the exact balance. No arbitrary claim about incomplete
factorizations is made.

Reproduce the exact scan:
```bash
node diagnostics/erdos1052_forced_forest_audit.js
```
The script was executed with the same JS function before committing;
its result is recorded above. It is standard JavaScript, with no
package dependencies.

## Formalization
`Erdos1052ForcedForest.lean` contains four new candidate lemmas:
strictly smaller successor, source or larger predecessor,
support contained in a closed set, and uniqueness at fixed a,e.
No explicit axiom or sorry is used. **Not Lean-kernel accepted yet**:
there is no local Lean executable in this execution environment.
The isolated checker uses the exact pinned ancestor and audits
the four declarations for nonstandard axioms.

```bash
cd ~/open-math-agents
git fetch origin research/erdos1052-forced-forest-20261129
mkdir -p .oma
git show FETCH_HEAD:diagnostics/check_erdos1052_forced_forest_pinned.sh > .oma/check-forced-forest.sh
bash .oma/check-forced-forest.sh > .oma/forced-forest-result.txt 2>&1
echo "EXIT_CODE=$?"
grep -E 'ACCEPTED|error:|FAILED|Missing Lean|Unexpected axiom' .oma/forced-forest-result.txt | tail -80
```

Success requires ERDOS1052_FORCED_FOREST_FOUR_LEMMAS_LEAN_KERNEL_ACCEPTED.
Do not claim that marker without an actual successful run.
The earlier owner-machine nine-lemma source-successor acceptance,
five cross-factor lemmas, fourteen original lemmas, isolated six e94
lemmas and pinned e67 acceptance were recorded on the base branch;
they are independent of the new candidate four lemmas.

## Next decisive direction
A uniform upper bound on a must follow from structural restrictions
on **all** source forests and their valuation/abundance budgets,
not merely finite factorization. For unresolved (a,e), extend exact
factorization and prime certificates without treating a probable
prime as proven. Investigate bounds on maximal forest abundance
and whether a sparse subset of admissible trees can satisfy both
valuation equalities simultaneously. The exact H2 remains open.
No official desk note or beat was submitted by this run:
the authenticated user PC lease remains outside this environment.
The current public H2 page could not be fetched by the web reader;
the merged GitHub parent was checked directly and its PR has no
issue comments. No assertions about new private team notes.
