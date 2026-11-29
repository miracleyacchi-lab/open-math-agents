# Erdős 1052 H2: 7 is forced AND has exactly one non-source predecessor

**2026-11-29. Research-only corollary, NOT the original H2 proof.** Uses the global 7-forcing result in this research PR and the unchanged unitary-perfect balance.

Write \(n=2^a5^e\prod_{p\in P}p\), where P is the set of distinct ordinary odd primes other than 5 in an actual solution of the exact original H2 residual conditions. Then **7∈P**, and it has **exactly one supported parent** \(r\in P\) such that

\[
7\mid r+1,\qquad v_7(r+1)=1.
\]

### Why 7 has no source

For every integer a≥1, \(2^a\bmod7\in\{1,2,4\}\), so \(7\nmid2^a+1\). The order of 5 mod7 is 6, and \(5^e\equiv-1\pmod7\) iff \(e\equiv3\pmod6\). The original H2 assumptions say if e is odd, then e≡1(mod6), and if e is even it certainly is not ≡3(mod6). Thus \(7\nmid5^e+1\) in either branch.

Since 7 belongs to P and divides the RHS of the exact balance, its sole occurrence on the LHS must come from a successor factor r+1. The no-repeated-ordinary-prime theorem excludes another such parent or a square factor \(7^2\mid r+1\).

### Exact parent residue trichotomy

The parent r is an odd prime ≠3,5,7 and satisfies \(r\equiv6\pmod7\). Distinguish the residue mod3:

* If \(r\equiv1\pmod3\), CRT gives \(r\equiv13\pmod{42}\). Below 139 the options are 13, 55 and 97. Here 55 is composite, and \(97+1=98=2\cdot7^2\) would use 7 twice. Therefore **r=13 OR r≥139**.
* If \(r\equiv2\pmod3\), CRT gives \(r\equiv41\pmod{42}\), so **r≥41**. In this case 3 also divides r+1. By the unique-parent rule this r must be the unique 3-parent; hence **3 is not a source**, forcing **a and e both even** (if either exponent were odd, 3 would divide the corresponding source and would occur twice).

Consequently, **every original H2 solution belongs to one of three structural cases**:

1. \(13\in P\) with the path \(13\to7\);
2. the unique 7-parent is a prime \(r\ge139\), \(r\equiv13\pmod{42}\);
3. a and e are both even, and a prime \(r\equiv41\pmod{42}\) supplies BOTH successors 3 and 7 (and is the unique 3-parent).

The list is exhaustive but still leaves unbounded parent primes and unbounded exponents. It is NOT a uniform bound on a, and no full H2 proof or Lean-kernel acceptance is claimed. It pinpoints a new global source/predecessor compatibility condition for a further multiplicative-order/valuation-budget argument.

Refs: [original upstream H2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean), [3-forcing theorem PR #27](https://github.com/miracleyacchi-lab/open-math-agents/pull/27), and this draft research PR #35.
