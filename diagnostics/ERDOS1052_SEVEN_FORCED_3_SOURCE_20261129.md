# Erdős 1052 H2: the prime 7 is forced whenever 3 comes from a source (e≥2)

**2026-11-29. Mathematical proof + exact finite/rational certificate. Original assigned H2 OPEN. No Lean kernel acceptance claimed for this theorem.** This generalizes the B=128 forest-and-tail method in draft PR #27.

## Precisely stated theorem

Let a,e≥1 with **e≥2**, and let P be a finite set of distinct odd primes excluding 5, with the **unchanged** unitary-perfect balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]

If **a is odd OR e is odd**, then **7∈P**.

The restriction e≥2 matters: 60=2²·3·5 has e=1 and 7∤60.

**H2 consequence:** H2 has e≥41 and 8∤e. Also, if e≡2(mod4), 13|5^e+1 (because 13|5²+1), and hence 13→7 forces 7∈P. Thus a hypothetical H2 solution with 7∉P must have **a even, e≡4(mod8)**. If a≡6(mod12), 13|2^a+1 (because 13|2⁶+1), also forcing 7, so a 7-free H2 solution must avoid that a congruence too.

## Proof: a globally uniform no-7 upper bound

Suppose 3 divides a source (2^a+1 or 5^e+1). Then 3∈P; no p∈P can satisfy 3|p+1, since the RHS has prime 3 to exponent at most one. Every p∈P\{3} is therefore 1 mod3. Assume **7∉P**.

The exact balance forces all odd q≠5 dividing p+1 to belong to P with multiplicity one; q<p, and no q can have two supported larger predecessors. For p≤128, apply this descendant closure recursively, excluding 7 and all non-3 primes ≡2 mod3. The **complete individually possible set** is

\[
S=\{3,19,31,37,61,73,79,127\}.
\]

It is independently enumerated by recursive DFS and bottom-up dynamic programming with exact full trial division in the attached script. In particular

\[
F_{\le128}:=\prod_{p\in P,p\le128}(1+1/p)
\le\prod_{p\in S}(1+1/p)=\frac{209715200}{134030847}.
\]

Now bound **every** supported prime >128, not merely a sample. Each descending successor path either reaches a small supported q≤128 or ends at a large terminal leaf ℓ>128 with ℓ+1=2^h5^t, h≥1,t≥0. Along an ascending chain, successive (p−1) at least double (since p+1 is even and divisible by the odd child), so all large ancestors of the first such node contribute at most 2/(node−1) to the reciprocal sum.

* Small-boundary paths: 3 is a source and can have no predecessor. At most |S|−1=7 other small primes anchor large chains, each of reciprocal sum ≤2/128. Contribution **≤7/64**.
* Large-leaf paths: ℓ≡1(mod3), so h+t is odd. Each leaf with ℓ+1=2^h5^t contributes at most 4/(2^h5^t), including its entire large ancestor chain. Sum over **all** h≥1,t≥0 with 2^h5^t>128 and h+t odd, including composite leaf candidates, to obtain exact geometric blocks

\[
\frac1{96}+\frac1{60}+\frac2{75}+\frac4{375}+\frac{11}{2250}
=\frac{499}{7200}.
\]

Therefore
\[
\sum_{p\in P,p>128}\frac1p\le\frac7{64}+\frac{499}{7200}
=\frac{2573}{14400}<1.
\]
The elementary inequality \(\prod(1+x_i)\le1/(1-\sum x_i)\) for nonnegative x_i of sum <1 yields
\[
F(P):=\prod_{p\in P}(1+1/p)
\le\frac{209715200/134030847}{1-2573/14400}
=\boxed{\frac{1006632960000}{528394275823}}=:U\approx1.90507923.
\tag{U}
\]

On the other hand the EXACT normalized balance gives
\[
F(P)=\frac{2^{a+1}}{2^a+1}\frac{5^e}{5^e+1},
\]
which increases strictly with a and e. Exact rational cross-multiplications show
\[
U<\frac{3200}{1677}=F_{\rm req}(7,2),\qquad
U<\frac{1600}{819}=F_{\rm req}(6,3).
\]
Thus 7 is **forced whenever 3 is sourced and either (a≥7,e≥2) or (a≥6,e≥3).**

## Complete handling of all small exponents

**a odd, e≥2.** Then 3|2^a+1. The cases a=1,3,5 are intrinsically impossible:
- a=1: source 3 consumes v₂(3+1)=2>a.
- a=3: 2³+1=9 has 3 twice, against the squarefree ordinary support.
- a=5: 2⁵+1=3·11 forces both 3 and 11; 11+1 is also divisible by3, a forbidden second occurrence.

Therefore a≥7. Inequality (U) forces 7∈P.

**e odd and e≥3.** Then 3|5^e+1. The exact balance forces a≡2(mod4): a odd gives 3 in both sources; if 4|a, 2^a+1 is odd and 2 mod3, has no factor5, hence has a prime factor q≡2 mod3, which is forced into P and duplicates the source 3 through q+1. So among a<10 only a=2,6 remain.

- a=2: the exact 2-adic budget \(a=\sum_{p\in P}v_2(p+1)\) and source3 imply P={3}, whence F=4/3, smaller than F_req(2,3).
- a=6: 3 consumes 2 budget units, so |P|≤5. The other supported primes are 1 mod3; the five smallest permitted primes are 3,7,13,19,31. Even their product is only \(40960/22971<F_{\rm req}(6,3)=1600/819\).

Hence a≥10, where (U) again forces 7∈P. The theorem follows for all cases.

## Computational audit and status

\`diagnostics/erdos1052_seven_forced_3_source.py\` verifies with Python standard-library integer/rational arithmetic: (i) the full ≤128 list by TWO independent algorithms; (ii) the five geometric leaf terms; (iii) the exact global rational U; (iv) both required lower bounds and small-a contradictions. Report:

\`SEVEN_FORCED_IF_A_ODD_OR_E_ODD_AND_E_GE_2_ARITHMETIC_ACCEPTED\`

The **unbounded** proof rests on the stated descent/uniqueness facts and geometric estimates; a finite test by itself is not a proof. No new Lean theorem has been compiled on the owner's pinned environment. Neither 7-forcing nor the preceding 3-forcing bounds a uniformly in the remaining even-even e≡4(mod8) branch. Keep this PR as **Draft**, not an official H2 solved submission.

Sources: [exact upstream H2 parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean), [previous 3-forcing research](https://github.com/miracleyacchi-lab/open-math-agents/pull/27), [Erdős problem 1052](https://www.erdosproblems.com/1052).
