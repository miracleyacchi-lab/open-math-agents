# Erdős 1052 H2: global 31- and 37-forcing in the sourced-3 branch

**2026-11-29; exact integer/rational computer-assisted mathematical proof. NOT a solution of original H2. New Lean kernel acceptance not claimed.** This is a stacked continuation of research PR #36 (which proved source-3 forcing of 13 and 19) and PR #35 (7 forcing).

## Exact statement and assumptions

For integers \(a\ge7,\ e\ge6\), let \(P\) be a finite set of distinct odd primes excluding 5, and assume **the unchanged original unitary-perfect identity**
\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]
Assume additionally **a is odd or e is odd**, so the prime 3 occurs in a source factor.

**Theorem:** In every such actual solution, **31 and 37 both belong to P**.

Combined with independently proved theorems from PRs #35 and #36, this gives the global necessary condition
\[
3\cdot7\cdot13\cdot19\cdot31\cdot37\mid n
\quad\text{for }n=2^a5^e\prod_{p\in P}p.
\]
The bound holds for all unbounded exponents and unbounded prime sizes; **the assigned H2 upper bound on a is still unknown**.

## Source-3 structural facts

Because \(3\mid2^a+1\) when a odd and \(3\mid5^e+1\) when e odd, ordinary prime 3 is supported and has no parent \(p\in P\) (a second occurrence would violate squarefree ordinary support). Thus every supported prime except 3 is \(1\pmod3\). Each odd non-5 successor \(q\mid p+1\) lies in P and appears with total multiplicity one; all edges p→q strictly decrease and any q has at most one supported parent. These follow by comparing all ordinary-prime valuations in (E), without adding assumptions.

The preceding independent theorems force 13 and 19. Because \(13+1=2\cdot7\), **13 is already the unique allowed supported parent of 7**, so any other supported prime p with 7|p+1 is forbidden.

Likewise 19 can have at most one supported parent. After 31 is proved mandatory, 31 can have at most one supported parent as well. Neither premise needs that a parent lies below the finite cutoff: a **None** case explicitly handles every parent outside the cutoff (or absent).

## The complete-prefix and ALL-primes tail lemma

Fix a cutoff B and a hypothesized absent prime q0. Let S be the finite set of individually eligible primes p≤B for which:
* p is 3 or p≡1(mod3), p≠q0;
* all ordinary odd prime factors of p+1 have exponent 1 and occur in recursively descended, disjoint successor subtrees;
* no descendant is q0.

A hypothetical support P under (E) must satisfy \(P\cap[1,B]\subseteq S\). Two fully independent standard-library algorithms (recursive DFS and bottom-up disjoint-set dynamic programming) verify S exactly.

Under the forced 13→7 factor, no other finite parent of 7 is available. For each q∈{19,31} whose parent uniqueness we use, enumerate either **no finite supported parent**, or one of the finitely many eligible candidates p∈S with q|p+1. Within each case, ban every other parent candidate and every prime whose successor closure contains any banned prime. Then all actually supported small primes lie in the resulting set R, and \(\prod_{p\in P,p≤B}(1+1/p)\le\prod_{p\in R}(1+1/p)\).

Crucially, **large primes are not ignored**. Every p>B descends to a small supported prime or to a terminal leaf ℓ>B. Ancestor chains are unique and satisfy \(r_{j+1}-1\ge2(r_j-1)\). Since 3 is sourced, it cannot anchor a large chain; hence the boundary contribution is ≤\(2(|S|-1)/B\). A terminal leaf has \(\ell+1=2^h5^t\), h≥1,t≥0, h+t odd (because ℓ≡1 mod3), and its whole ancestor chain contributes ≤\(4/(2^h5^t)\). Therefore

\[
\beta(B) = \frac{2(|S|-1)}B
+4\sum_{\substack{h\ge1,t\ge0\\h+t\ {\rm odd}\\2^h5^t>B}}\frac1{2^h5^t}
\]
bounds **the entire reciprocal tail** for ALL finite actual supports, with arbitrarily large primes. If β<1 then \(\prod_{p>B}(1+1/p)\le(1-\beta)^{-1}\).

The script computes the terminal-leaf sum exactly by finite geometric blocks plus a rigorously summed infinite tail in t. It never truncates the infinite set of prime candidates and never uses float values to decide assertions.

## Case I: 31 is absent

Take B=5000. Two algorithms give **61** individually eligible small primes. There are seven individually possible finite parents of 19. Together with **None**, this gives 8 exhaustive cases. In every case, disallow all 7-parents besides 13 and all 19-parents besides the chosen one. Reject any candidate whose full descending closure contains a forbidden parent.

The exact Fraction maximum among the 8 cases is attained at finite 19-parent p=37, and satisfies
\[
\max_{\rm 8\ cases}\prod_{p\in R}(1+1/p)<\frac{48}{25}.
\]

The exact infinite tail is
\[
\beta(5000)=\frac{3187}{115200}<\frac3{100}.
\]

Therefore any actual 31-free source-3 support obeys the global
\[
F(P):=\prod_{p\in P}(1+1/p)<\frac{48/25}{1-3/100}
=\boxed{\frac{192}{97}}\approx1.97938144.
\]
But by (E), \(F(P)\ge F(7,6)=2{,}000{,}000/1{,}007{,}877\approx1.98436912\). Contradiction: **31 must occur**.

## Case II: 37 is absent

Now 31 is mandatory from Case I, and 13,19 are mandatory from PR #36. Take B=30000. The two algorithms give **195** individually eligible small primes. There are 18 possible finite parents of 19 and 17 of 31. Include **None** for either potentially external parent. Exactly \((18+1)(17+1)=342\) exhaustive ordered choices arise.

For every one of the **342** cases, exclude all finite 7-parents other than 13, all finite 19-parents other than the chosen one (if any), and all finite 31-parents other than the chosen one (if any). Exclude every prime whose downward closure hits any forbidden parent.

The maximum exact Fraction prefix product occurs at the case (parent19=151, parent31=61), with
\[
\max_{\rm 342\ cases}\prod_{p\in R}(1+1/p)<\frac{1953}{1000}.
\]
The complete unbounded-prime tail has
\[
\beta(30000)=\frac{794933}{57600000}<\frac7{500}.
\]
Consequently a 37-free actual support would satisfy
\[
F(P)<\frac{1953/1000}{1-7/500}
=\boxed{\frac{1953}{986}}\approx1.98073022
<\frac{2000000}{1007877}.
\]
Contradiction. Thus **37 must occur**.

The entire proof used finite enumeration ONLY for the explicit small-prefix cases, and analytic geometric bounds for the complete infinite tail. Nothing assumes all supported primes lie below B.

## Exact reproducibility and limitations

Run \`python3 -I -X utf8 diagnostics/erdos1052_force_31_37_three_source.py\` from any branch workspace having this script and the preceding \`diagnostics/erdos1052_force_13_19_three_source.py\`.

Observed exact audit output:
\`\`\`text
NO 31 ELIGIBLE_COUNT 61
NO 31 CASES_CHECKED 8
NO 31 WORST_PARENT_CASE (37,)
NO 31 EXACT_ALL_PRIME_TAIL_BETA 3187/115200
NO 31 SIMPLE_GLOBAL_PRODUCT_LT 192/97
NO 37 ELIGIBLE_COUNT 195
NO 37 CASES_CHECKED 342
NO 37 WORST_PARENT_CASE (151, 61)
NO 37 EXACT_ALL_PRIME_TAIL_BETA 794933/57600000
NO 37 SIMPLE_GLOBAL_PRODUCT_LT 1953/986
THREE_SOURCED_GLOBAL_31_AND_37_FORCING_EXACT_AUDIT_ACCEPTED
ORIGINAL_ERDOS1052_H2_REMAINS_OPEN
\`\`\`

All computations are integers or \`fractions.Fraction\`; no probabilistic primality tests, numerical optimizer or floating-point LP are used. It is a **computer-assisted elementary proof** with a small explicit finite-case certificate and a rigorously bounded infinite tail. It has not yet been compiled as a new Lean theorem on the owner's pinned checkout. No original upstream file was altered.

This does not resolve H2: a uniform upper bound on \(a=v_2(n)\) for **all** H2 classes (including a,e both even) is still missing. More finitely forced primes alone do not imply that global bound, although their unique-parent constraints may support a stronger abundance-gap argument.

Source: [original unchanged Lean parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean), [PR #36](https://github.com/miracleyacchi-lab/open-math-agents/pull/36), [Erdős problem #1052](https://www.erdosproblems.com/1052).
