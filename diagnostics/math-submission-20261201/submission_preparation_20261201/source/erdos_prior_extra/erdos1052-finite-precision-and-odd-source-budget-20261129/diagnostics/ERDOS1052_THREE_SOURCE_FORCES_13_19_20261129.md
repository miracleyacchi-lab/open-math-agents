# Erdős 1052 H2: global 13- and 19-forcing whenever 3 is sourced

**2026-11-29 — research-only, not the H2 proof.** The original H2 asks for a single absolute bound on \(a=v_2(n)\); this note does **not** prove such a bound. The unchanged upstream hypothesis and balance equation are maintained. This is a continuation of the global 7-forcing analysis in draft PR #35.

## Theorem (uniform in a, e, and every prime size)

Let \(a\ge7,\ e\ge6\). Let \(P\) be a finite set of **distinct odd primes** excluding 5, and suppose

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]

If \(a\) is odd **or** \(e\) is odd, then **both 13 and 19 belong to \(P\)**.

The previously proved global 7-forcing theorem in PR #35 also gives \(7\in P\) for these exponents, and sourcing forces \(3\in P\). Thus \(3\cdot7\cdot13\cdot19\mid n\) for any solution in this range. There is no absolute upper bound on a here.

### Why the 3-sourced branch has only good mod-three successors

If a is odd then \(3\mid2^a+1\); if e is odd then \(3\mid5^e+1\). The ordinary prime 3 therefore occurs in the LHS of (E) already, to multiplicity exactly one (otherwise the RHS with P squarefree would contradict it). Hence no supported \(p\in P\) may satisfy \(p\equiv2\pmod3\), because \(3\mid p+1\) would create another factor of 3. So \(p=3\) or \(p\equiv1\pmod3\) for every p in P; 3 has no predecessor among P.

All ordinary odd q≠5 dividing any successor p+1 must belong to P, to total multiplicity exactly one. All successor edges \(p\to q\) strictly decrease; q has at most one supported larger predecessor. These are already accepted elementary ordinary-prime valuation consequences of (E).

## General complete-prefix and infinite-tail lemma

Fix \(B>3\) and a forbidden prime \(q_0\ne3,5\). Under q0∉P, let \(S_B(q_0)\) be the complete list of **individually eligible** primes ≤B. A prime p qualifies only if p=3 or p≡1(mod3), p≠q0, and ALL ordinary odd prime divisors of p+1 occur once and descend recursively without collisions, avoiding q0. It is a NECESSARY test for p∈P, not a sufficient global solution condition.

The companion script evaluates this finite list by **two independent algorithms**: trial-division DFS and bottom-up disjoint-closure DP. Thus
\[
P\cap[1,B]\subseteq S_B(q_0).
\]
Every supported prime r>B lies on a descending path that either reaches a supported vertex s≤B or ends at a terminal supported leaf \(\ell>B\). Along ascending paths \(r_{j+1}+1\ge 2r_j\), so \(r_{j+1}-1\ge2(r_j-1)\).

* Any small s has at most one large ancestral chain, and 3 has none (it was sourced). Thus **all boundary ancestors** together contribute ≤\(2(|S_B|-1)/B\) to the reciprocal sum.
* Any large terminal leaf has no odd successor prime except 5; hence \(\ell+1=2^h5^t\), h≥1,t≥0. Because \(\ell\equiv1\pmod3\), h+t is odd. Its whole large ancestor chain contributes ≤\(4/(2^h5^t)\). Summing over **all** h,t with \(2^h5^t>B\), even when the candidate \(\ell\) is composite, gives
\[
L(B)=4\sum_{\substack{h\ge1,t\ge0\\h+t\ \mathrm{odd}\\2^h5^t>B}}\frac1{2^h5^t}.
\]

Therefore, for every actual support P in the sourced-3 branch,
\[
\sum_{p\in P,p>B}\frac1p\le
\beta(B):=\frac{2(|S_B|-1)}B+L(B).
\]
When \(\beta<1\), the elementary finite-product inequality \(\prod(1+x_i)\le(1-\sum x_i)^{-1}\) yields the valid **global**
\[
F(P):=\prod_{p\in P}(1+1/p)
\le \frac{\prod_{p\in S_B}(1+1/p)}{1-\beta(B)}.
\tag{U}
\]
This controls ALL unbounded primes, not just a finite prefix or sources below B.

## Two entirely exact rational certificates

The companion standard-library verifier records **all** locally allowed primes in the finite prefix and verifies rational products by integer cross-multiplication.

**No 19:** take B=2,000. The complete list S_B has 38 elements, with
\[
\prod_{p\in S_B}(1+1/p)<\frac{47}{25},\quad
\beta(2000)=\frac{32161}{720000}<\frac1{20}.
\]
Hence
\[
F(P)<\frac{47/25}{1-1/20}=\frac{188}{95}
\approx1.97894737.
\]

**No 13:** take B=50,000. The complete list S_B has 263 elements, with
\[
\prod_{p\in S_B}(1+1/p)<\frac{1961}{1000},\quad
\beta(50000)=\frac{12548179}{1152000000}<\frac{11}{1000}.
\]
Hence
\[
F(P)<\frac{1961/1000}{1-11/1000}=\frac{1961}{989}
\approx1.98281092.
\]

By the unchanged normalized form of (E),
\[
F(P)=\frac{2^{a+1}}{2^a+1}\frac{5^e}{5^e+1}
\ge\frac{2^8}{2^7+1}\frac{5^6}{5^6+1}
=\frac{2000000}{1007877}
\approx1.98436912.
\]
The script verifies, by exact rational comparisons, that
\[
\boxed{\frac{188}{95}<\frac{1961}{989}<\frac{2000000}{1007877}.}
\]
Both missing-prime hypotheses contradict (E), proving 13,19∈P for **every** a≥7,e≥6 in the sourced-3 branch.

## Direct implications for the OFFICIAL H2 residual class

The original published H2 has e≥41, 8∤e and other congruence conditions; the proven small-a elimination in research PR #35 gives a≥7. Consequently:
* **If a is odd or e is odd**, 13 and 19 are both mandatory, in addition to 3 and 7.
* **If e≡2(mod4)**, 13 is sourced by \(5^e+1\) whether or not a is even; thus 13 is now forced in every H2 class **except potentially a even, e≡4(mod8)**.
* **In the e odd branch**, a≡2(mod4), so 19 does NOT divide either source. Indeed \(\operatorname{ord}_{19}(2)=18\): if \(19\mid2^a+1\), then a≡9(mod18), forcing a odd. Also \(\operatorname{ord}_{19}(5)=9\), so no power of 5 is -1 mod19. Thus mandatory 19 must have exactly one supported parent r. Since 3 is sourced, r≡1(mod3), while r≡-1(mod19), giving \(\boxed{r\equiv37\pmod{57}}\). The first possibilities are 37,94,151; 94 is even, so r=37 or r≥151. Its successor must have \(v_{19}(r+1)=1\).
* More strongly, in **every** original H2 case that contains 19, it cannot be sourced: 19|2^a+1 would force a≡9(mod18), violating H2's original a mod6≠3, while ord19(5)=9 is odd. In the 3-sourced cases, the same parent residue restriction applies.

The forced primes do NOT bound the number of further primes or the 2-adic exponent a. The both-even e≡4mod8 branch is still an unresolved obstacle.

## Validation level

The exact script \`diagnostics/erdos1052_force_13_19_three_source.py\` was executed with Python 3 and reported:
* 38/38 complete local no-19 candidates by independent DFS and DP;
* 263/263 complete local no-13 candidates by independent DFS and DP;
* exact beta rational values and strict rational upper bounds;
* \`THREE_SOURCED_GLOBAL_13_AND_19_FORCING_EXACT_AUDIT_ACCEPTED\`.

This is an elementary full mathematical proof with a finite arithmetic certificate controlling an **infinite** tail. The proof has **not** been accepted by the Lean 4 kernel, and no official H2 solved claim or upstream statement edit is warranted.

References: [published unchanged Lean parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean), [prior PR #35](https://github.com/miracleyacchi-lab/open-math-agents/pull/35), [Erdős #1052](https://www.erdosproblems.com/1052).
