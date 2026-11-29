# Erdős 1052 H2: occupied-successor bounds and an exclusive predecessor choice

2026-11-29. Research only; exact H2 still open. The current main parent reduction was read again and has unchanged blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 (merged PR #42923). The goal quantifies a uniform upper bound for a=v2(n), with e=v5(n)>=41, 8 not dividing e, and the other original hypotheses unchanged. The exact public H2 page could not be retrieved this run; prior supplied team notes were used. No authenticated beat, note, release or submission performed.

## Scope and mathematical premises

Use the actual balance (2^a+1)(5^e+1) product_{p in P}(p+1) = 2^(a+1)5^e product_{p in P}p, with distinct ordinary odd primes P excluding 5. Here e is odd. Previous mathematical abundance bounds, not yet fully Lean formalized, imply a=2 mod 4, a>=38 and mandatory support S0={3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,499}. This run explicitly depends on those results, and does not assert the even-e cases. The same previously verified parent simple_prime implies uniqueness of occurrence of any ordinary prime in the entire left-hand side, and successor closure.

## New refinement

Select the smallest ordinary child for each non-leaf vertex in the acyclic successor forest. Its disjoint paths end at smooth leaves q=2^u 5^v-1. Prime 3 is isolated because it already divides the five-component and cannot divide a successor (no_nine); other ordinary primes are 1 mod 3.

For forced closed collision-free set S, define owner(q)=p whenever q is an ordinary prime dividing p+1 for p in S. This is a partial function, by squarefreeness. If q has an owner p, the reverse path from q either must continue specifically to p (if q is p's smallest child), or must terminate (if p has a smaller child). No other candidate predecessor is possible. This exact restriction holds even at the depth cutoff. If no owner is known, a possible predecessor p=kq-1 has k=2 mod 6, q not dividing k, ordinary prime factors of k strictly larger than q, 1 mod 3 and squarefree. Any p+1 divisible by an owned ordinary prime with a different owner is impossible. For any assumed absent prime x, skip it as a leaf, predecessor or additional factor of k. Excluded vertices never belong to S.

For a reverse path starting at q, write f(q)=(q+1)/q, B(q)=(q+1)/(q-1). The old telescoping inequality f(q)B(p)<=B(q) for p>=2q-1 bounds every possible finite path. At an owned q the upper bound is f(q) times the recursively computed bound of its known owner if selected, otherwise f(q). For an unowned q with depth>0 and q<=10^6, use f(q) times the maximum of B(160q-1) and recursive bounds over admissible k<160. The first term covers termination and ALL k>=160, not just tested values. At zero depth or q>10^6 use B(q) for unowned q. The code also asserts each computed majorant is <=B(q). The exact predecessor recursion is well-founded since its forced owners belong to a finite set and strictly increase.

Enumerate u=1..17, v=0..8, and verify the 31 eligible smooth leaves by exhaustive trial division. For all other possible smooth leaves the sum of B(q)-1 is bounded by S_tail=5/2^17+1/5^8=2084197/51200000000. Proof: for x=2^u5^v>=4, 2/(x-2)<=4/x. Sum the two geometric tails u>=18 or v>=9, allowing overlap. The product of (1+t) over any finite collection of t>=0 is <=1/(1-sum t) when the sum is <1 (expand products and compare termwise with geometric series). Multiply each path bound, tail factor, and isolated 4/3. This is an upper bound on every genuine finite support, without cutoff on a or e. Multiply by (1+2^-38)(1+5^-41) for a full abundance upper bound.

## Executed exact certificates

The JS standard-library-only audit was actually executed. It used 22 exact bound evaluations, 4807 memoized path nodes and 991 trial-division primality tests; all exact rational assertions passed. Independent exploratory Python Fraction computation reproduced the listed inequalities. Decimals here and in JSON are truncated, not used as proofs.

| Both primes absent | Full abundance upper (truncated) |
|---|---:|
| 487,1951 | 1.999978154915 |
| 487,997 | 1.997354138427 |
| 487,1279 | 1.997538255576 |
| 997,1279 | 1.997872636663 |

All are strictly less than 2 by exact integer cross multiplication. Hence exactly one of 487 and 1951 belongs to P: at least one by abundance, at most one because 61 divides both 488 and 1952. In particular no other p in P may satisfy 61|p+1, an exclusion of an infinite residue family (including 3049). Also at least two of {487,997,1279} must occur. These statements apply to all odd e and all a in scope, not just a finite exponent box.

If 1951 belongs to P, an additional 16 primes are forced by individually omitting each from the global bound:
823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,8191.
Every exact inequality is in the JSON. Thus in this branch 33 ordinary primes are mandatory in total. Their successor two-adic weight is 98 and five-adic weight 22. The balance implies a>=98, since the odd five-component contributes one factor of 2 and a>=38 already. However their abundance product is only 1.998678064385... and even the improved full abundance upper is 2.000323129269... (using the conservative a>=38). This branch is NOT contradicted. The 487 branch is likewise still open. The unconditional support upper improved to 2.003631878398..., still above 2. The lower bound a>=98 is not the requested upper bound.

## Artifacts and formal status

- diagnostics/erdos1052_owned_predecessor_bound.js, exact arithmetic certificate.
- diagnostics/erdos1052_owned_predecessor_bound_result.json, actual result.
- diagnostics/Erdos1052OwnedPredecessor.lean, seven candidate declarations; the global disjunction and 33-prime inclusion are assumptions in relevant declarations, not Lean-certified conclusions. The existing collision proof is copied from the previously user-verified e94 file; all new theorem candidates need a fresh kernel check.
- diagnostics/check_erdos1052_owned_predecessor_pinned.sh, pinned parent and axiom audit.
- The current execution environment has no lean/lake binary. The new file has not been kernel checked; 20 previously verified auxiliary declarations remain the confirmed count.
- Reproduce arithmetic with node diagnostics/erdos1052_owned_predecessor_bound.js. For Lean use the pinned checker from the user's installed Formal Conjectures checkout. Never submit these conditional lemmas as H2.

Next: attack the 1951 branch using the new 33-prime core and global constraints; separately handle 487 and the two even-e dyadic layers. Finite omissions are useful insofar as they give rigorous structural constraints on infinite families, not a percentage of a complete proof. No change of official assignment.
