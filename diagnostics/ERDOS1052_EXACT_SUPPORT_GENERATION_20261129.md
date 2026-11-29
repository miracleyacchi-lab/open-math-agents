# Erdős 1052 H2 — exact source-generated prime support (research, 2026-11-29)

**Mathematical status:** a general structural theorem under the
unchanged unitary-perfect identity, plus exact fixed-pair integer
audits. The accompanying Lean file contains **three proof
candidates awaiting the pinned Lean kernel check**. This is **not**
a proof of the assigned H2 uniform upper bound on a and **not** a
proof that unitary-perfect numbers are finite.

## Original identity and hypotheses

Write
`n=2^a·5^e·∏_{p∈P}p` with a≥1, e≥1 and P a finite
set of distinct odd primes other than 5. Under the original
unitary-perfect condition, the published parent reduction gives:

```text
A = 2^a+1, B = 5^e+1,
A*B*∏_{p∈P}(p+1) = 2^(a+1)*5^e*∏_{p∈P}p.       (E)
```

The **actual residual official H2** further assumes e≥41,
8∤e, and other conditions. The structural theorem here does not
need those stronger assumptions. For e=1 the shape still satisfies
(E) but 5 is *not* a repeated prime, so those examples are
positive arithmetic controls, not examples in residual H2.

## Exact support reconstruction theorem

Let R(a,e) be the set of primes q other than 2 and 5
dividing either A or B. Starting from R, repeatedly append
every prime q other than 2 and 5 dividing p+1 for every prime p
already included. Call the resulting set C(a,e).

**Theorem (uniqueness):** If a unitary-perfect n of the above shape
exists with exponents a and e, then

```text
P = C(a,e).
```

In particular, **there are no free additional odd-prime factors**.
For each fixed exponent pair (a,e), there is at most ONE
such number, namely
`n=2^a5^e∏_{p∈C(a,e)}p`. This is an exact decidability
statement for each fixed pair, **not** a uniform decision
procedure for all unbounded pairs.

### Proof, all steps elementary and exact

1. From the RHS of (E), each q∈P divides the LHS. Since q is
   prime, it divides A, B or one factor p+1 with p∈P.
   The companion Lean candidate
   `support_prime_has_origin` expresses precisely this fact.
2. Every q≠2,5 dividing A or B must belong to P: the merged
   parent `FiveSupport.simple_prime` already proves this.
   Similarly, q≠2,5 dividing p+1 for p∈P must belong to P
   (already owner-kernel-accepted successor-closure lemma).
   Consequently C⊆P.
3. If q is an odd prime dividing p+1, where p is an odd prime,
   then q<p. Indeed p+1 is even; since q≥3 and odd, its
   cofactor (p+1)/q must be a positive even integer, at least
   2, hence q≤(p+1)/2<p.
   This is `odd_prime_successor_lt` in the candidate file.
4. Suppose P\C≠∅ and choose a **largest** q in P\C.
   By step 1 q must divide a source (forcing q∈C), or must
   divide p+1 for some p∈P. In the latter case p>q by
   step 3. Maximality implies p∈C. Closure then forces
   q∈C, contradiction. Hence P⊆C.
5. This argument also proves that the generation process is
   **finite**: starting from finitely many source primes,
   every successor is strictly smaller than its parent.
6. If the generated candidate P=C satisfies (E), its
   `n=2^a5^e∏P` has `σ*(n)=2n` by the usual
   unitary-divisor product formula. This is a direct
   equivalence for fixed a,e≥1. The squarefree P condition
   is preserved by the construction.

Under (E), each odd q≠5 can appear with total exponent at most
one across A, B and the successor product. Therefore each
vertex in the directed prime-successor graph has **one source
or one incoming predecessor**, never both. Edges strictly
decrease, so this is a disjoint forest rooted in source primes.
Any repeated source/successor occurrence, including q² in a
factor, immediately rules out the exponent pair.

The formal candidate
`support_in_every_source_successor_closed_set` gives
the maximal-counterexample argument above for an *arbitrary*
closed set S, not just a particular computational implementation.

## Exact integer audit with positive and negative controls

Run:

```bash
python3 -I -X utf8 diagnostics/erdos1052_exact_support_closure_audit.py
```

This uses only the Python standard library, exact trial division,
no probable primes and no floating-point tests. It checks all
160 pairs 1≤a≤20 and 1≤e≤8, computes the closure C(a,e),
checks the exact equality (E), and independently exhausts
all 1,920 small-support candidate configurations with
1≤a≤5, 1≤e≤3, and P⊆{3,7,11,13,17,19,23}.

Exactly **three** exponent pairs in the 160-pair box satisfy
the complete equality:

| a | e | n (exact positive control) |
|---:|---:|---:|
| 2 | 1 | 60 |
| 6 | 1 | 87360 |
| 18 | 4 | 146361946186458562560000 |

All three match the established list of five known unitary-perfect
numbers in [Erdős Problem 1052](https://www.erdosproblems.com/1052)
and [OEIS A002827](https://oeis.org/A002827).
The independent 1,920-configuration enumeration finds only
(a,e,P)=(2,1,{3}) in its limited range, as expected.

**The finite check is not a proof that no unknown solutions exist
outside the examined exponent box**. Nor does a known solution
with e=4 violate the official H2 branch e≥41.

## Formalization / owner reproduction

- `diagnostics/Erdos1052ExactSupportGeneration.lean`
  contains three auxiliary declarations:
  `support_prime_has_origin`,
  `odd_prime_successor_lt`,
  `support_in_every_source_successor_closed_set`.
- Pinned Lean checker: `diagnostics/check_erdos1052_support_generation_pinned.sh`.
  It fetches the exact official parent and audits all three axiom
  reports, rejecting errors and `sorryAx`.

```bash
cd ~/open-math-agents
git fetch origin research/erdos1052-exact-support-closure-20261129
mkdir -p .oma
git show FETCH_HEAD:diagnostics/check_erdos1052_support_generation_pinned.sh > .oma/check-support-generation.sh
bash .oma/check-support-generation.sh > .oma/support-generation-result.txt 2>&1
echo "EXIT_CODE=$?"
grep -E 'ACCEPTED|error:|FAILED|Missing Lean|Unexpected axiom' .oma/support-generation-result.txt | tail -80
```

Expected success marker, **NOT YET observed**:
`ERDOS1052_SUPPORT_GENERATION_THREE_LEMMAS_LEAN_KERNEL_ACCEPTED`.

**Remaining gap:** H2 demands a universal A bounding
`a=v₂(n)` over *all possible e≥41 and all possible n*.
Exact support generation for each fixed (a,e) does not
supply such a bound. The new uniqueness result may be useful
for subsequent structural and finite computations, but
must not be submitted as a proof of H2.

## User-confirmed pinned Lean kernel acceptance — 2026-11-29

The owner supplied the Git Bash output for the exact pinned checker:

```text
SUPPORT_EXIT=0
PARENT_BUILD_ACCEPTED
ERDOS1052_SUPPORT_GENERATION_THREE_LEMMAS_LEAN_KERNEL_ACCEPTED
```

The checker requires the original upstream parent build, compiles the new
Lean source, rejects `error:` and `sorryAx`, and audits the three
named `#print axioms` reports against the standard permitted axioms.
This **confirms owner-machine Lean acceptance of the three auxiliary
lemmas**, not the official H2 upper-bound conjecture. Earlier statements
in this file saying these lemmas were unverified are historical and
superseded by this checkpoint.
