# Graham bounds for all smooth terminal primes

2026-11-30. General inequalities for one complete solution, with exact
all-tail controls. This note does not prove the original H2.

## 1. Definitions and what is being extended

Let \(P\) be a finite set of distinct primes other than 2 and 5, closed
under taking ordinary prime factors of \(p+1\), with unique ordinary
supply. Thus

\[
p+1=M_p\prod_{q\in\operatorname{Ch}(p)}q,
\qquad M_p=2^{h_p}5^{t_p},\quad h_p\ge1,\ t_p\ge0,
\]

and the directed graph is a forest. Write \(G\) for its roots,
\(\mathcal L\) for its leaves, \(r=|G|\), \(L=|\mathcal L|\), and

\[
F(P)=\prod_{p\in P}\frac{p+1}{p},\qquad
\kappa(\ell)=\frac{\ell+1}{\ell-1}.
\]

For an exact balance with \(a>0,e\ge1\), this is the full union
\(D_2\sqcup D_5\). The roots
are exactly the ordinary factors of both complete sources. No additional
root can be inserted into a solution.

Graham's original proof partitions the support using chains from Mersenne
terminal primes, and bounds the chain products by a convergent telescoping
product. Here the chain estimate remains valid, while the terminal class
enlarges to

\[
\ell=2^h5^t-1\text{ prime},\qquad h\ge1,\quad t\ge0.
\tag{1}
\]

Primary source: S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd
Part*, Fibonacci Quarterly 27 (1989), 317–322, especially Section 2 and
Lemmas 1–4: <https://www.fq.math.ca/Scanned/27-5/graham.pdf>.
The exact root correction below was already derived in PR44, and the
general chain partition in PR49. They are restated and proved here for
the entire two-source forest and combined with explicit smooth-grid
bounds.

## 2. Exact root and branching corrections

For each internal vertex define

\[
\rho_p=\frac{M_p\prod_{q\in\operatorname{Ch}(p)}(q-1)}{p-1}.
\]

Then \(0<\rho_p\le1\), because

\[
(p-1)-M_p\prod(q-1)
=M_p\left(\prod q-\prod(q-1)\right)-2\ge0.
\]

Equality occurs exactly for one child and \(M_p=2\). Multiplying over
the forest and cancelling each non-root ordinary edge gives the identity

\[
\boxed{
F(P)=
\prod_{g\in G}\left(1-\frac1g\right)
\prod_{\ell\in\mathcal L}\kappa(\ell)
\prod_{p\notin\mathcal L}\rho_p.
}\tag{2}
\]

Thus for a nonempty forest,

\[
F(P)<\prod_{\ell\in\mathcal L}\kappa(\ell),
\qquad
r\le L,\qquad
L-r=\sum_{p:\,|\operatorname{Ch}(p)|\ge2}
\bigl(|\operatorname{Ch}(p)|-1\bigr).
\tag{3}
\]

One useful additive version, using \(\log(1+x)\le x\) and
\(\log u\le u-1\), is

\[
\log F(P)
\le2\sum_{\ell\in\mathcal L}\frac1{\ell-1}
-\sum_{g\in G}\frac1g
-\sum_{p\notin\mathcal L}(1-\rho_p).
\tag{4}
\]

These are actual identities and inequalities, not a hypothesized
compression estimate. The corrections in (4) depend on prime sizes; a
root count or branch count by itself does not replace them by a positive
absolute cost per root or per branch.

## 3. Chain partition and the complete infinite smooth tail

Order the leaves by their prime values. Assign every vertex to its least
descendant leaf. The vertices assigned to any leaf form an upward chain:
once two leaf paths merge, the larger leaf receives no vertex above that
merge. This partitions all vertices without duplication.

For a chain starting at \(q_0=\ell\), its successive primes satisfy
\(q_{i+1}-1\ge2(q_i-1)\), so \(q_i\ge2^i(\ell-1)+1\). Hence

\[
\prod_{i=0}^n\left(1+\frac1{q_i}\right)
\le\frac{2^n(\ell+1)}{2^n(\ell-1)+1}
<\kappa(\ell).
\tag{5}
\]

Every terminal prime other than 3 has \(h+t\) odd: even parity would
make \(2^h5^t-1\) divisible by 3. For \(t=0\), its exponent \(h\) is
an odd prime at least 3. Distinct leaves have distinct pairs \((h,t)\).

Separate the possible pure leaves with exponents 3 and 5; majorize all
remaining pure exponents by the odd integers at least 7. Since
\(\prod(1-x_i)\ge1-\sum x_i\) for finite \(0\le x_i\le1\)
(in each application below their sum is less than 1),

\[
\prod_{\substack{\ell\text{ leaf}\ t=0,\ \ell\ne3}}
\kappa(\ell)
\le\frac43\frac{16}{15}
\frac1{1-\sum_{j\ge0}2^{-6-2j}}
=\frac{1024}{705}.
\tag{6}
\]

For the mixed leaves, put \(x_{h,t}=2^{1-h}5^{-t}\). Over the entire
allowed parity grid, including composite candidates, the exact sum is

\[
\begin{aligned}
\sum_{\substack{h\ge1,t\ge1\\h+t\text{ odd}}}x_{h,t}
&=\left(\frac23\right)\left(\frac5{24}\right)
 +\left(\frac43\right)\left(\frac1{24}\right)\\
&=\frac7{36}.
\end{aligned}
\]

Therefore

\[
\prod_{\substack{\ell\text{ leaf}\t\ge1}}\kappa(\ell)
\le\frac1{1-7/36}=\frac{36}{29}.
\tag{7}
\]

In particular every finite complete forest omitting 3 satisfies the
unconditional, all-leaf-count bound

\[
\boxed{F(P)<\frac{12288}{6815}\approx1.80308.}\tag{8}
\]

The empty forest also satisfies this inequality. No five-adic budget or
leaf-count cutoff occurs in the argument.

This is a compact rederivation, not a new or improved constant. PR44,
Section 5, equation (17a), already proved the stronger bound

\[
F(P)<\frac{4194304000}{2469682845}<\frac{17}{10}
\qquad(3\notin P).
\tag{8a}
\]

Its sharper Mersenne factor is \(4194304/2902095\); its mixed-leaf factor
is \(1000/851\), obtained by separating the possible leaf 19 and
discarding the composite candidate 49. The present checker independently
repeats these rational comparisons. The simpler (8) is sufficient for the
next consequence, while (8a) should be used when the stronger numerical
estimate matters.

For comparison, allowing 3 with its full chain factor gives the weaker
universal bound \(F(P)<24576/6815\). If 3 is a source root, the exact
root correction in (2) improves it to \(F(P)<16384/6815\). These latter
constants exceed 2, so the mere convergence of the larger terminal class
does not solve H2.

### Consequence: 3 is forced in every exact balance with \(8\nmid e\)

For an exact balance,

\[
F(P)=R(a,e):=\frac{2^{a+1}}{2^a+1}\frac{5^e}{5^e+1}.
\]

If \(e\) is odd, 3 divides the five source and is already in \(P\).
If \(e\) is even and \(8\nmid e\), the forced five component in
`five_source.md` has 2-adic cost at least 4, so \(a\ge4\) and \(e\ge2\).
The function \(R\) increases with both variables, and

\[
R(a,e)\ge R(4,2)=\frac{400}{221}
>\frac{12288}{6815}.
\]

Equation (8) therefore rules out \(3\notin P\). This is a global
one-solution consequence; it uses neither a bounded exponent nor a finite
enumeration of possible supports.

This consequence is not advertised as a new exclusion: the stronger
PR44 bound (8a) already implies it by the same source-cost argument. It is
included as a short, explicit application of the general forest bound.

## 4. An explicit tail bound involving the actual prefix root count

Fix an integer \(B\ge3\), and write \(P_B=\{p\in P:p\le B\}\).
This is descendant-closed. Let \(r_B\) be its number of roots and let
\(r_B^{\rm src}\) count the true source roots lying in \(P_B\). Then

\[
J_B=r_B-r_B^{\rm src}
=\sum_{p\in P_B}\bigl(1-|\operatorname{Ch}(p)|\bigr)
-r_B^{\rm src}\ge0
\tag{9}
\]

counts exactly the small vertices whose unique parent is larger than
\(B\). It is not a number of freely insertable roots.

Each large vertex lies above such a boundary vertex or above a terminal
leaf \(\ell>B\). The chain above a boundary vertex begins at a prime
\(p>B\), so its product is at most \((B+2)/B\) by (5).

Define the completely explicit convergent grid sum

\[
S_B=\sum_{\substack{h\ge1,t\ge0\\2^h5^t>B+1}}
\frac2{2^h5^t}.
\tag{10}
\]

It majorizes all large-leaf terms, including composite candidates and
without even imposing the parity restriction. If \(S_B<1\), chain
covering gives

\[
\boxed{F(P)\le F(P_B)
\left(\frac{B+2}{B}\right)^{J_B}\frac1{1-S_B}.}\tag{11}
\]

Overlaps between the upward chains only enlarge the right side, so they
are harmless for this upper bound.

There is no uncomputed infinite range in \(S_B\). Let \(T\) be the
smallest nonnegative integer with \(2\cdot5^T>B+1\), and, for \(t<T\),
let \(h_t\) be the smallest positive integer with
\(2^{h_t}5^t>B+1\). Summing the geometric series gives the exact rational
formula

\[
\boxed{S_B=\sum_{t=0}^{T-1}\frac4{2^{h_t}5^t}
+\frac5{2\cdot5^T}.}\tag{12}
\]

If only some small roots have been proved to be source roots, subtracting
just those in (9) gives a larger, still valid upper bound on \(J_B\).
The previous global-followup research used a related additive tail bound.
Formula (11) states the multiplicative version directly.

## 5. A small exact certificate illustrating the global extension

Assume that no prime in \(P\) is \(2\pmod3\), and that 13 is a true
source root. These are actual structural hypotheses; the latter means 13
cannot occur as a descendant of another supported prime.

At \(B=10000\), enumerate all prime vertices allowed by these hypotheses
and their complete ordinary descendant closures. Reject a vertex if a
successor has multiplicity greater than one, if two successor closures
intersect, or if 13 is a proper descendant. This is an upper-envelope
enumeration: it includes every possible actual prefix, and may include
closures that cannot arise from the full source equation. Such extra
closures enlarge an upper bound and are never asserted to be solutions.

For each admissible terminal prime \(\ell\le B\), maximize the product
along a path whose every vertex has \(\ell\) as its least descendant
leaf. Call this exact rational maximum \(U_B(\ell)\). The least-leaf
partition from Section 3 yields

\[
F(P)\le
\left(\prod_{\ell\in\mathcal A_B}U_B(\ell)\right)
\left(\frac{B+2}{B}\right)^{|\mathcal A_B|}
\frac1{1-S_B}.
\tag{13}
\]

Here \(\mathcal A_B\) is the finite set of eligible small leaves. It
has 14 elements. The exact rational values are stored in
`global_graham_check.json`; rounded only for display, they give

\[
\prod U_B(\ell)\approx1.98030581573,\quad
S_B=0.001877265625,
\]

\[
\boxed{F(P)<1.98959288042<\frac{199}{100}.}\tag{14}
\]

This covers arbitrarily many leaves, arbitrarily large primes, and
arbitrary five-adic costs. In the original H2, (14) contradicts the exact
balance whenever \(a\ge8\), since
\(R(8,41)>199/100\).

**This structural exclusion in the original remaining H2 regime is not
claimed as new.** Theorem C of
`research_resolution/prior_global_followup.md` already forces the prime
103 when 3 has no internal parent; since \(103+1=8\cdot13\), it already
prohibits 13 from being a source in that case under its stated
\(e\ge41,a\ge14\) hypotheses. The direct certificate (14) above also
covers \(a\ge8\); this wider numerical range is not attributed to
Theorem C. The certificate here is an
independent, smaller verification of the same kind of global gap using
only exact path products and geometric series, with no LP solver.

The same \(B=10000\) calculation without the source-13 restriction gives
an upper bound exceeding 2. Thus this certificate does not settle the
general parentless-3 case, the \(e\equiv4\pmod8\) case, or H2.

## 6. Total leaf and source-root inequalities

With \(e=2^s v\), \(s\le2\), the five-source analysis and Phase 2 give
for original H2

\[
r=r_2+r_5\ge r_2+\tau(v),\qquad
L=L_2+L_5\ge3+\tau(v),\qquad
r\le L\le|P|\le a.
\tag{15}
\]

There is also a useful exact capacity estimate for smooth leaves. Give a
leaf \(\ell=2^h5^t-1\) weight \(w=h+2t\), and let \(W\) be any
upper bound on the sum of leaf weights. The number of integer pairs
\(h\ge1,t\ge0\)
with \(h+2t\le w\) is

\[
N(w)=\left\lfloor\frac{(w+1)^2}{4}\right\rfloor.
\]

If the weights of the distinct leaf pairs are ordered as
\(w_1\le\cdots\le w_L\), then
\(w_i\ge2\sqrt i-1\). Integration of the increasing function
\(\sqrt x\) gives

\[
\boxed{W\ge\frac43L^{3/2}-L.}\tag{16}
\]

An actual ordinary terminal prime has weight at least two: the only pair
of weight one is \((h,t)=(1,0)\), which would give \(\ell=1\), not a
prime. Thus \(2L\le W\). Combining this with (16) gives
\((4/3)L^{3/2}\le W+L\le(3/2)W\), and consequently

\[
\boxed{L^3\le\frac{81}{64}W^2.}\tag{17}
\]

For the full exact forest,
\(W=\sum_P(h_p+2t_p)=a+2(e-c)\),
\(c=v_5(2^a+1)\), is such an upper bound. For the binary forest the
existing budget gives \(W_2\le a\), so

\[
L_2^3\le\frac{81}{64}a^2.
\tag{18}
\]

This improves the previous coarse constant 8, but not the exponent
\(L_2=O(a^{2/3})\). Equations (15)–(18) still allow the odd part of
\(e\) to be a very large prime and do not supply an absolute upper
bound on \(a\).

## Verification and limits

Run `python -I -S global_graham_check.py`. All decisions use integer or
`Fraction` arithmetic. It verifies the global constants, every finite
prefix path and its exact maximum, the closed-form infinite tail, the
root-correction identity on known complete balances, and weight-counting
controls. It does not replace the proofs of the universal geometric and
forest statements by finite tests.

The missing general step remains an arithmetic constraint on the complete
source forests that forces a strict enough product gap, or quantitatively
forces repeated new leaves. Neither the root correction nor the
convergence of all smooth-leaf contributions alone supplies that step.

Formal status: the actual binary, five-source, and total lower bounds
3, 2, and 5 are now proved in `H2BinaryLeaves.lean` and
`ExactFiveForest.lean`, with literal original-n corollaries in
`UnitaryNormalization.lean`. The stronger divisor-count refinements and
the Graham, tail, and capacity inequalities presented in this note are
paper proofs with exact controls, not newly claimed Lean theorems.
