# Smallest-child path refinement and mandatory prime budget

2026-11-29 JST. Original assigned H2 remains open. This report is a mathematical derivation supported by an executed exact rational computation, not a claim of an accepted Lean proof of H2.

## Exact parent and scope

Read the current upstream parent on main, blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. PR #42923 is merged (merge cc913ee9e59872de1983bc519cb412219c9a636f). H2 imposes e>=41, 8 does not divide e, and the other listed congruence conditions. Nothing in H2 has been changed. The proof below treats odd e only, under the genuine unitary-perfect balance and squarefree ordinary prime support P. It uses the previously proved odd-e condition a=2 mod 4 and the preceding mathematical global-bound result forcing 3,7,19,31,79. These last mandatory-prime consequences are not yet fully formalized.

## 1. Improved path bound

For every p in P, any ordinary child q | p+1 is smaller than p. Every ordinary prime appears at most once in the entire left side of the unitary balance, by FiveSupport.simple_prime. Thus every vertex has indegree at most one, and there are no cycles. Select specifically the smallest ordinary child at every non-leaf. The resulting edges cover all vertices by disjoint paths ending at distinct original leaves.

When e is odd, 3 is isolated, and all other support primes are 1 mod 3. Read each non-3 path backwards from its leaf. If a selected edge is p -> q, set k=(p+1)/q. Then:

* k is 2 mod 6 (even, and 2 mod 3).
* q does not divide k (otherwise q^2 divides p+1).
* Every prime r != 2,5 dividing k is 1 mod 3, strictly greater than q, and occurs to exponent one. This follows from closure, the smallest-child choice, and the squarefree balance.
* If a candidate prime x is absent from P, no such r can equal x, and neither can p.

This restriction on the full path, rather than a list of finite exponent residues, is new relative to the preceding audit.

Write f(q)=(q+1)/q and B(q)=(q+1)/(q-1). As in the previous proof, B bounds the entire remaining path starting at q. For the refinement use K=80, depth D=5, q cutoff C=10^6. For q<=C and positive depth, maximize over all even k=2 mod 6 with 2<=k<K satisfying the above conditions, and with p=kq-1 prime. The recursive path factor is at most

  f(q) * max( B(Kq-1), all recursively computed admissible p-path bounds ).

The first term covers every k>=K by monotonicity of B. It also covers stopping the path since B>1. At depth zero or q>C use B(q). In the omitted-prime calculation, discard that leaf if present and skip any listed ancestor equal to the omitted prime; using the unmodified generic bound for the large-prime/depth tail remains a safe overestimate.

Enumerate possible smooth leaves q=2^u 5^v-1, q prime and 1 mod 3, in u=1..15, v=0..7 (26 leaves). All primality decisions in the JS certificate use exhaustive trial division. For omitted pairs, the sum of increments for B(q) is at most

  S=5/2^15+1/5^7=423393/2560000000.

Every finite product of corresponding B factors is at most 1/(1-S), as proved by the geometric expansion in the previous report. Multiply the path bounds, tail, and isolated 3 factor 4/3. This applies to arbitrary finite support and arbitrary a,e in the odd-e case.

The executed exact rational bound is strictly below 2.003966 (decimal truncated 2.003965405845). Compare previous truncated bound 2.006427247. The bound on support alone is still greater than 2.

## 2. Eleven additional forced primes

In the genuine balance, v2(1+5^e)=1, v2(2^a+1)=0 for a>=1, and every p in P is odd. Therefore

  a = sum_{p in P} v2(p+1).

The previously forced 3,7,19,31,79 require a>=16; since a=2 mod 4, this implies a>=18.

The exact rational audit multiplies each omitted-prime bound by (1+2^-18)(1+5^-41). Each of the following eleven inequalities is strictly below 2, proving that the omitted prime must in fact belong to P:

| prime omitted | upper bound on full abundance, truncated |
|---:|---:|
| 13 | 1.860796990993 |
| 37 | 1.936735324505 |
| 61 | 1.972824784741 |
| 73 | 1.977653825313 |
| 103 | 1.986054577463 |
| 127 | 1.987133022926 |
| 157 | 1.987413873603 |
| 199 | 1.988782778084 |
| 313 | 1.997086442213 |
| 397 | 1.999100086778 |
| 499 | 1.996934095027 |

Consequently every such solution has the sixteen distinct ordinary primes

  P0={3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}

in its support. Their successor 2-adic weight sums to 38, and 5-adic weight to 7. In particular a>=38, with no upper cutoff on the unknown exponents.

The bound includes the previously established odd-e mandatory support as a mathematical premise; the previous leaf-cover proof and the new refined path-cover argument, infinite-tail inequality, enumeration and omitted-prime conclusions must still be formalized in Lean.

## 3. Three global consequences for the two-exponent

Use the now-mandatory support and squarefree ordinary prime balance. For odd e, a=2 mod4.

* If 3 | a, write a=6t with t odd. Then 13 | 2^6+1 | 2^a+1, while 13 | 103+1. Since 103 is mandatory this repeats 13 on the left, contradiction.
* If 13 | a, write a=26t with t odd. Then 157 | 2^26+1 | 2^a+1, while 157 | 313+1. Since 313 is mandatory this repeats 157, contradiction.
* If 11 | a, write a=22t with t odd. The prime 2113 divides 2^22+1, hence 2^a+1, hence belongs to P. But 7 divides both 2113+1 and 13+1, with 13 mandatory and distinct from 2113. This repeats 7, contradiction.

Thus 3,11,13 do not divide a. These are uniform exclusions that follow from global forced support, not from enumerating a bounded box.

## 4. Reproduction and formal status

- diagnostics/erdos1052_smallest_child_bound.js: exact BigInt rational computation, trial division, all certificate assertions passed in this run (1151 distinct primality tests, 2509 memoized path-bound nodes across twelve calculations).
- diagnostics/erdos1052_smallest_child_bound_result.json: recorded actual output.
- diagnostics/Erdos1052SmallestChild.lean: eight new proof candidates, including source/successor collision, three divisibility consequences conditional on mandatory membership, and conditional 38-weight lower bound. No sorry or new axioms introduced. These statements are intentionally conditional: they do not assert that the sixteen memberships have already been formalized.
- diagnostics/check_erdos1052_smallest_child_pinned.sh: reproduce in the official pinned environment, audit axioms. Lean/lake not installed in this run; kernel verification of the eight new declarations is pending.
- The exact public H2 page could not be fetched in this run; prior supplied notes and merged parent were used. No authenticated Left to Solve beat, note or submission was performed.
- Exploratory (non-certificate) floating-point branch-and-bound of admissible prime prefixes up to 200000 was also attempted. Many branches remained unresolved, so this search is not a proof and no numerical rejection count from it is treated as a rigorous result.

## 5. Objective status

Previously confirmed 20 auxiliary Lean declarations remain confirmed by the supplied logs; no new kernel success is claimed. The odd-e global path upper bound has improved from 2.006427247... to 2.003965405845..., the mandatory ordinary prime support has increased from 5 to 16, and three all-a divisibility exclusions follow. This does not supply the needed uniform upper bound on a and does not cover even e. The exact H2 assignment is retained; no official submission or claim of novelty beyond the existing literature is made.

Next attack: use mandatory predecessor constraints and exact source/valuation budgets in the global path optimization. Treat e even separately; 8 does not divide e, so v2(e) is 1 or 2. Continue attempting an all-a bound, rather than counting individual congruences as completion.
