# Exact deficit mass, its diagonalization, and why it does not yet compress charge

2026-11-30. Continuation of the one-solution attack. **The original H2 and the weighted compression estimate remain unproved.** This note proves a uniform normalized deficit budget, then identifies its precise limitation: with 3 kept last, it is comparable to the already-known reciprocal-prime budget. It does not treat an auxiliary deficit factor as an actual source obligation.

## 1. Exact state

Fix one exact solution

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.
\]

Here a,e≥1, and P consists of distinct primes other than 2 and 5. Put c=v₅(2^a+1). Retain all ordinary roots of both sources, and process ordinary vertices from parents toward children. At a legal frontier let

\[
S=2^A5^E,\qquad Q=\prod_{q\in\mathcal F}q,\qquad\Delta=S-Q.
\]

Initially

\[
S_0=2^a5^{e-c},\quad
Q_0=\frac{(2^a+1)(5^e+1)}{2\cdot5^c},\quad
\Delta_0=S_0-Q_0.
\]

For a current prime p, write p+1=MC, with M=2^h5^t and C the product of **all** ordinary children. Set R=Q/p. Then

\[
S'=S/M,\quad Q'=Q(1+1/p)/M,\quad
\boxed{\Delta=M\Delta'+R}. \tag{1}
\]

Every unprocessed vertex belongs to the complete remaining forest. Thus

\[
F(P\setminus U)=S/Q,
\]

where U is the processed set. Consequently Δ>0 while any vertex remains, and the last state is S=Q=1, Δ=0. Also

\[
\boxed{\gcd(\Delta,Q)=1},\tag{2}
\]

because S is a product of powers of 2 and 5 while Q contains neither stopping prime.

Equation (2) only excludes prime factors from the **current frontier**. It does not imply that Δ avoids all of P or is squarefree on P. Section 6 gives an actual exact-solution control disproving those stronger inferences.

## 2. A proved uniform budget for normalized deficit decrements

Choose a terminal leaf ℓ and keep it unprocessed until the end. This is a legal topological ordering: process its ancestors first, then every other available vertex, and finally ℓ. Write the states as i=0,...,m. The last processing step is i=m−1. At that stage

\[
Q_{m-1}=\ell,\quad S_{m-1}=\ell+1,\quad
\Delta_{m-1}=1,\quad M_{m-1}=\ell+1.
\]

For each earlier step define

\[
r_i=\frac{R_i}{\Delta_i}=\frac{Q_i}{p_i\Delta_i}.
\]

Because the following state is still nonempty, (1) gives 0<r_i<1 and

\[
1-r_i=\frac{M_i\Delta_{i+1}}{\Delta_i}.
\]

Multiplying these identities makes both the deficits and the stopping multipliers telescope. Since the product of **all** M_i equals S₀,

\[
\boxed{
\prod_{i=0}^{m-2}(1-r_i)
=\frac{S_0}{(\ell+1)\Delta_0}.}
\tag{3}
\]

Equivalently,

\[
\boxed{
\sum_{i=0}^{m-2}-\log(1-r_i)
=\log\!\left((\ell+1)\frac{\Delta_0}{S_0}\right).}
\tag{4}
\]

The source identity gives the exact value

\[
\frac{\Delta_0}{S_0}
=1-\frac{(1+2^{-a})(1+5^{-e})}{2}
=\frac{1-2^{-a}-5^{-e}-2^{-a}5^{-e}}2<\frac12.
\]

Hence

\[
\boxed{
\sum_{i<m-1}-\log(1-r_i)<\log\frac{\ell+1}{2}.}
\tag{5}
\]

If 3∈P, it is a leaf and can be chosen last. In that case

\[
\boxed{\sum_{i<m-1}-\log(1-r_i)<\log2,\qquad
\sum_{i<m-1}r_i<\log2.}\tag{6}
\]

The assumption 3∈P is explicit here. The identity for general ℓ does not need it. In the odd-e branch it follows immediately from 3∣5^e+1; other forced-core results may also supply it. No new proof of 3∈P in every branch is claimed in this note.

A quantitative corollary is that, for any fixed η∈(0,1), fewer than

\[
\frac{\log2}{-\log(1-\eta)}
\]

nonfinal steps can have r_i≥η when 3 is held last. This is a genuine uniform statement inside one solution, but it counts large **relative deficit decrements**, not large h+2t charges.

## 3. Why this uniform budget is not the missing coercivity

Let

\[
\delta_i=\Delta_i/Q_i=F(P\setminus U_i)-1.
\]

With 3 held last, every nonfinal remaining set contains 3, while its product is less than F(P)<2. Therefore

\[
\frac13\le\delta_i<1,
\qquad
r_i=\frac1{p_i\delta_i}.
\]

As p_i≠2,3,5 for a nonfinal step, p_i≥7, and

\[
\boxed{\frac1{p_i}<r_i\le\frac3{p_i}.}\tag{7}
\]

Using x≤−log(1−x)≤x/(1−x),

\[
\boxed{
\frac1{p_i}< -\log(1-r_i)
\le\frac3{p_i-3}\le\frac{21}{4p_i}.}
\tag{8}
\]

Thus the new-looking normalized deficit budget is, up to absolute constants, the old reciprocal-prime/abundance budget. A huge successor 2^h5^t can have a tiny contribution to it. Merely summing (1), or replacing log abundance by log deficit, has not created a weight penalty.

The final leaf is an especially sharp warning. Before the last step Δ=1, independently of the leaf's h and t. Its entire terminal charge disappears in the step 1→0. Holding 3 last removes this particular unbounded terminal charge (3+1=4), but does not alter the equivalence (8) for earlier vertices.

## 4. Simultaneous diagonalization of all scalar frontier updates

For any legal processed set U put

\[
M_U=\prod_{p\in U}2^{h_p}5^{t_p},\qquad
F_U=\prod_{p\in U}(1+1/p).
\]

Induction in (1) gives

\[
\boxed{S_U=S_0/M_U,\qquad Q_U=Q_0F_U/M_U,\qquad
\Delta_U=(S_0-Q_0F_U)/M_U.}\tag{9}
\]

In the coordinates (S,Q), the transition matrix is diagonal:

\[
\binom{S'}{Q'}
=\frac1M
\begin{pmatrix}1&0\\0&1+1/p\end{pmatrix}
\binom SQ.
\]

In the coordinates (Q,Δ), it is

\[
\frac1M
\begin{pmatrix}1+1/p&0\\-1/p&1\end{pmatrix}.
\]

These matrices commute algebraically. This does **not** mean that parent and child may be processed in either order: a legal frontier still imposes the graph dependency. It says that after the permitted primes have been specified, the rational scalar update is determined by only their abundance product and stopping product.

In particular, substituting (9) into r_i yields

\[
\boxed{r_i=
\frac{Q_0F_{U_i}}{p_i(S_0-Q_0F_{U_i})}.}\tag{10}
\]

The stopping multipliers cancel completely from this expression. The effect of h_i,t_i survives only through the arithmetic constraints on the actual prime p_i and its successors. A successful proof must use those constraints; the two-dimensional recurrence, treated merely as rational algebra, does not add an independent source-height inequality.

### Linear logarithmic potentials

For a scalar potential

\[
\Phi=\alpha A+\beta E+\gamma\log Q,
\]

one step satisfies exactly

\[
\Phi-\Phi'
=(\alpha+\gamma\log2)h
+(\beta+\gamma\log5)t
-\gamma\log(1+1/p).\tag{11}
\]

At the complete-source initial state, the same two coefficients multiply the leading a and e growth, since

\[
\log Q_0=a\log2+(e-c)\log5-\log2
+\log(1+2^{-a})+\log(1+5^{-e}).
\]

Thus an architecture that cancels both initial height terms also cancels both per-step charge coefficients. What remains is exactly an abundance potential. Keeping a positive charge coefficient leaves a corresponding O(a+e) initial budget.

This is a precise obstruction for this family of potentials, not a claim that every possible arithmetic potential is impossible. A potential using discrete prime-factorization information, source orders, or boundary multiplicity could evade it; proving its required behavior would be the new mathematics.

## 5. Algebra-only controls do not constitute H2 counterexamples

Take any smooth M=2^h5^t>4, put p=M−1, and consider the two-leaf algebraic forest {3,p}. It has

\[
S_0=4M,\quad Q_0=3p,\quad\Delta_0=p+4.
\]

Processing p first gives

\[
\Delta_0=M\cdot1+3,
\qquad r_0=\frac3{p+4}.
\]

Its charge h+2t can be arbitrarily large while r₀ is exponentially small. This is an infinite algebra-only control family: p is **not assumed prime**, and these initial roots are not asserted to be the two actual sources. It rigorously shows that positivity, integrality, and (1) alone cannot prove a fixed charge-per-deficit-mass inequality.

There is also the already certified prime p=4·5^39−1 from PR42, with charge80 and rate 3/(p+4). It gives a valid local successor-forest control, but still not a complete-source solution. No infinitude of smooth-successor primes is assumed or claimed.

## 6. Exact-solution warning against factoring Δ as a source

For the known exact solution

\[
(a,e)=(18,4),\quad
P=\{3,7,11,13,19,37,79,109,157,313\},
\]

largest-first processing gives

\[
\Delta:16357723,8152647,4050109,401211,4949,2403,113,51,11,1,0.
\]

After processing37,

\[
\boxed{\Delta=2403=3^3\cdot89.}
\]

The ordinary support contains3 exactly once. Hence an auxiliary deficit can have a third power of a supported ordinary prime without contradicting E. At that point3 is not in the frontier, so (2) remains valid. This concrete control forbids imposing ordinary-source squarefreeness on Δ or treating each of its factors as a new mandatory vertex.

This known solution has e=4 and is **not** a solution of the current H2 hypotheses e≥41. It is a valid control for any alleged identity or inference claimed solely from exact balance E.

## 7. Consequence for the continuing attack

A valid compression proof cannot stop at strict decrease of Δ, the uniform budget (6), or the diagonalized scalar evolution. All three retain full source information correctly, but (8) shows that their immediately available positive budget is still reciprocal mass.

The missing result must force sufficiently heavy binary-charge blocks either to create actual distinct branch obligations, or to violate an arithmetic property of the **permitted** frontier states. It must use something beyond the scalar recurrence, such as simultaneous full-source factorization plus nonreuse of ordinary primes. Counting factors of Δ, assigning the same external cofactor repeatedly, or using only a height-cancelled linear potential does not supply that bridge.

## 8. Verification and references

`defect_fraction_checks.py` rechecks the original equation, source partition, all transition identities, prefix diagonalization, coprimality, and the exact survival product for the three known controls (a,e)=(2,1),(6,1),(18,4). It also checks the auxiliary 3³ occurrence and the explicitly labelled algebra-only family. Output: `defect_fraction_checks.json`. Execution completed with exit0. These finite checks support the displayed controls; the general identities are proved above.

The input definitions and prior results are in:

- `../research_single_solution/budget_route.md`, especially Sections1 and4.
- `../research_single_solution/InternalDefect.lean` for previously checked one-step algebra.
- `../research_single_solution/source_completeness_probe.py` for the exact balance controls.
- [PR42](https://github.com/miracleyacchi-lab/open-math-agents/pull/42), for the certified large smooth-successor prime and the limits of local budgets.
- [PR43](https://github.com/miracleyacchi-lab/open-math-agents/pull/43), for the source partition and exchanged budgets.

No external write, new finite exponent exclusion, two-solution comparison, or fixed-e limit argument was used.
