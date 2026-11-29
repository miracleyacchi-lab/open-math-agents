# Erdős 1052 H2: a factorial dyadic bound from odd-component count

**2026-11-29. Research-only. Original H2 remains OPEN.** This strengthens the explicit abundance-gap recurrence in research PR #34, itself continuing PR #33. The claim is conditional on each number's odd support size; it does not establish one global component bound.

## Theorem

Let \(a,e\ge1\), and let \(P\) be a set of \(k\ge1\) distinct odd primes different from 5. Assume the **unchanged** unitary-perfect balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p.
\]

Then the following bound holds for **every** \(a,e,P\), without any prime/exponent cutoff:

\[
\boxed{a\le 5\cdot 2^k k!}.
\]

In particular, for each fixed \(K\ge1\), if \(a>5\cdot2^K K!\), then \(|P|>K\). Using \(k!\le k^k\), one also has \(\log a\le\log5+k\log(2k)\), and hence an unbounded sequence with \(a\to\infty\) must have \(k\ge(1-o(1))\log a/\log\log a\).

This is **not H2**, because an absolute upper bound on \(k\) over all original H2 solutions remains unproved.

## Proof (valid for arbitrary e and arbitrarily large primes)

Normalize the original identity as
\(H(e,P):=(1+5^{-e})\prod_{p\in P}(1+1/p)=2-2/(2^a+1)\).

PR #34 gives a complete induction showing \(|H(e,P)-2|\ge\delta_k\) for every such \(e,P\), where

\[
\delta_0=\tfrac45,\qquad
M_k=\lceil4/\delta_{k-1}\rceil,\qquad
\delta_k=\min\{\delta_{k-1}/2,\;1/(4M_k^{2k})\}.
\]

Briefly: remove the largest support prime; if it is at least \(M_k\), induction keeps a margin from 2. Otherwise all denominators are bounded by \(M_k\). The rational gap is nonzero (if \(H=2\), then \((5^e+1)\prod(p+1)=2\cdot5^e\prod p\), which is impossible modulo 4 for \(k\ge1\)). For large \(5^e\), compare the prime-only product with 2; for bounded \(5^e\), use its integer numerator. See PR #34 for the complete quantitative induction.

**Exact simplification of the recurrence.** Since \(0<\delta_{k-1}\le1\) and \(M_k\ge4/\delta_{k-1}\),
\[
\frac1{4M_k^{2k}}\le\frac{\delta_{k-1}^2}{64}
\le\frac{\delta_{k-1}}2.
\]
Thus the second entry always realizes the minimum. We have \(M_1=5\), \(\delta_1=1/100\). For \(k\ge2\), put \(D_k=1/\delta_k\in\mathbb N\). Then
\[
D_1=100,\qquad D_k=4(4D_{k-1})^{2k}\quad(k\ge2).
\]

Write \(B_k=\log_2 D_k\). It follows that
\[
B_k=2kB_{k-1}+4k+2,\quad
\frac{B_k}{2^k k!}
=\frac{\log_2 100}{2}+\sum_{j=2}^{k}\frac{4j+2}{2^j j!}.
\]

The infinite positive series is exactly
\[
\sum_{j=2}^{\infty}\frac{4j+2}{2^j j!}
=4\exp(1/2)-5.
\]

Two **rigorous rational comparisons** suffice:
* \(100^3=1{,}000{,}000<2^{20}=1{,}048{,}576\), hence \(\log_2(100)/2<10/3\).
* For \(j\ge3\), the ratio between successive terms of \(\sum_j1/(2^j j!)\) is \(1/(2(j+1))\le1/8\). Thus \(\exp(1/2)\le3/2+1/8+(1/48)/(1-1/8)=277/168<5/3\).

Therefore for **every \(k\ge1\)**,
\[
\frac{B_k}{2^k k!}
<\frac{10}{3}+4\frac53-5=5,
\qquad D_k<2^{5\cdot 2^k k!}.
\]

For any genuine unitary-perfect balance \(H<2\), and the gap theorem yields
\[
\frac2{2^a+1}=2-H(e,P)\ge\delta_k=\frac1{D_k}.
\]
Consequently \(2^a+1\le2D_k<2^{1+5\cdot2^k k!}\). Because \(a\) is an integer, \(a\le5\cdot2^k k!\), as claimed.

## Exact independent computational regression

Companion Python script: \`diagnostics/erdos1052_factorial_component_bound.py\`. It checks the starting rational recurrence, \`100**3 < 2**20\`, the \`277/168<5/3\` rational estimate, and \`D_k<2^(5*2^k*k!)\` via integer bit lengths, for \(1\le k\le6\). Output:

| k | bits(D_k) | exact recurrence A(k) | factorial upper bound |
|---:|---:|---:|---:|
|1|7|7|10|
|2|37|37|40|
|3|234|234|240|
|4|1886|1886|1920|
|5|18879|18879|19200|
|6|226565|226565|230400|

The arithmetic checks pass, but **the universal mathematical conclusion is from the proof, not those six instances.** A Lean kernel proof of this new factorial theorem has not yet been run. The stronger old special case \(e\ge41,\ |P|\le6\implies a\le8\) remains useful.

## Unresolved dependency

The official Lean H2 step requires an absolute \(A\) independent of the number and includes \(e\ge41\), \(8\nmid e\), and additional congruence hypotheses. It would follow from one universal bound \(|P|\le K\), but no such \(K\) has been established. The new theorem neither eliminates all unbounded \(a\) nor warrants a solved-claim submission.

Sources: [official upstream Lean parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean), [PR #33](https://github.com/miracleyacchi-lab/open-math-agents/pull/33), [PR #34](https://github.com/miracleyacchi-lab/open-math-agents/pull/34), [Erdős 1052](https://www.erdosproblems.com/1052).
