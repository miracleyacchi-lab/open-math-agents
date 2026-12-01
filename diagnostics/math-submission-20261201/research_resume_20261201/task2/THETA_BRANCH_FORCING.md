# Finite leaf cap and forced small structure in every odd-e exact forest

2026-12-01. Research-only. Original H2 remains unresolved. The statements here
apply to e odd; original H2 also includes even e. Prior prefix work may already
force some of the same small vertices. Novelty of those vertices is not claimed.

**Provenance update:** the full restored ledger
`../source/ERDOS1052_SHARED_LEDGER_20261201.md` was subsequently read. Its
sections 4 and 8 already record mandatory vertices 7,19,31,79 and a forced
103, among other stronger conditional branches. The small-vertex results here
are therefore independent analytic verifications, not newly discovered
exclusions. The present finite cap and its proof apply directly to all odd-e
exact forests and do not assume the older conditional 68-vertex set.

## 1. Exact setting and the potential used

Use exactly the balance, ordinary children, and counts of
`SOURCE_BUDGET_PACKING.md`. Put

\[
T(1)=1,\quad T(2)=4/7,\quad T(3)=1/7,\quad T(4)=11/14,
\quad h(p)=p-T(p\bmod5).
\]

The four-state lemma of `../task1/MOD15_PATH_POTENTIAL.md`, independently
checked here, says that for ordinary p,q both 1 modulo 3 and p=mq-1 with
even m>=2,

\[
 (1+T(p\bmod5))/m\le T(q\bmod5).                 \tag{1}
\]

Importantly m need not be smooth. When one child q of a branch is selected,
its effective multiplier is `M_p` times the product of the other children,
so (1) still applies.

For each nonleaf define

\[
\eta_p=\frac{M_p\prod_{q\in C(p)}h(q)}{h(p)}.
\]

Cancellation using supply uniqueness gives the exact identity

\[
F(P)=\frac43
 \prod_{\ell\text{ leaf},\,\ell\ne3}\frac{\ell+1}{h(\ell)}
 \prod_{r\text{ root},\,r\ne3}\left(1-\frac{T(r\bmod5)}r\right)
 \prod_{p\text{ internal}}\eta_p.                 \tag{2}
\]

The singleton component 3 contributes exactly 4/3. For every selected child q,
(1) implies

\[
\eta_p\le\prod_{c\in C(p)\setminus\{q\}}
                  \left(1-\frac{T(c\bmod5)}c\right).\tag{3}
\]

Thus unary eta<=1 and branch eta<1. In particular, if a supported vertex c
is a root or a child of a branching parent, (2) loses at least the factor
`1-T(c mod 5)/c`: for a branch choose a child different from c in (3).
All other internal and root factors remain at most one.

For comparison with the user's count argument, for a d-child vertex one may
omit a child with minimal `-log(1-T(q)/q)` in (3), obtaining

\[
-\log\eta_p\ge
\left(1-\frac1d\right)
\sum_{q\in C(p)}-\log\left(1-\frac{T(q)}q\right).
\]

This is a degree-sensitive weighted penalty. Distinct smallest children do
not by themselves give a positive uniform lower bound on its sum. No such
divergence claim is used below.

## 2. A universal cap below 21/10 with no primality search

Every leaf except 3 has the form ell=2^u 5^v-1 with u>=1, v>=0,
u+v odd and at least 3. The pair (1,2) is excluded because it gives 49.
All such pairs are distinct. Allow all remaining pairs, including composites:
this enlarges the upper bound and requires no primality computation.

Let

\[
\mathcal R=\{(u,v):1\le u\le10,\ 0\le v\le6,
\ u+v\ge3\text{ odd},\ (u,v)\ne(1,2)\},
\]

which has exactly 33 members. For ell=2^u5^v-1 put
`g(u,v)=(ell+1)/(ell-T(ell mod 5))`, and define the finite rational number

\[
C=\frac43\prod_{(u,v)\in\mathcal R}g(u,v),\quad
\epsilon=\frac5{2^{10}}+\frac1{5^6}
=\frac{79149}{16000000}.
\]

The elementary bound T<=1 gives

\[
g(u,v)-1=\frac{1+T(\ell)}{\ell-T(\ell)}
\le\frac2{\ell-1}\le\frac4{2^u5^v}.              \tag{4}
\]

The last inequality holds for `2^u5^v>=4`, which holds for every candidate
under consideration. Every actual leaf outside the rectangle has u>10 or
v>6. Extending each finite geometric sum to its elementary geometric upper
bound, and allowing overlap, gives

\[
\sum_{\text{outside actual leaves}}(g-1)
\le4\sum_{u>10,v\ge0}2^{-u}5^{-v}
 +4\sum_{u\ge1,v>6}2^{-u}5^{-v}
\le\epsilon.                                     \tag{5}
\]

No existence or convergence assumption on an infinite prime set is used:
(5) is an upper bound on any finite set of actual leaves. For a finite
collection of nonnegative x_i whose sum is <=epsilon<1,
`product(1+x_i)<=1/(1-epsilon)`. This follows from
`product(1-x_i)>=1-sum x_i` and `1+x_i<=1/(1-x_i)`.

Consequently the leaf product in (2), including its 4/3 factor, is at most

\[
U:=\frac{C}{1-\epsilon}<\frac{21}{10}.             \tag{6}
\]

The last comparison is a single rational cross multiplication, certified by
`branch_forcing_certificate.py` and `branch_forcing_certificate.json`.
The JSON lists every one of the 33 pairs, each exact factor, the resulting
numerator and denominator, and the positive integer `21*denominator-10*numerator`.
For orientation only, U is about 2.084256742; the proof uses the exact fraction.

The same bound can be used after removing a specified leaf factor, or after
retaining a local loss from (2). Such use does not presume that every candidate
label in the 33-pair product is prime.

## 3. The forced edge 13 -> 7

**Theorem.** Every exact balance with odd e>=3 contains 7 and 13, and

\[
C(13)=\{7\},\qquad M_{13}=2.                       \tag{7}
\]

First, the source argument in `SOURCE_BUDGET_PACKING.md` gives a even and
t=v_5(2^a+1) odd. Thus 5 divides 2^a+1 and a=2 modulo 4. If a=2, the mandatory
leaf 3 uses the whole 2-budget, so P={3} and e=1. Hence e>=3 gives a>=6.
Monotonicity in the two source exponents now gives

\[
F(P)\ge\frac2{(1+2^{-6})(1+5^{-3})}
=\frac{1600}{819}>\frac{84}{43};\quad
\frac{1600}{819}-\frac{84}{43}=\frac4{35217}.      \tag{8}
\]

If 7 is absent, its candidate factor `g_7=56/45` can be removed from (6),
giving F<27/16. If 7 is a root, or a child of a branch, (3) gives the factor
`1-(4/7)/7=45/49`, hence F<27/14. Both contradict (8).

Therefore 7 has exactly one parent and that parent has just one child.
Write p+1=M*7. The odd-cost rule u+v odd for smooth M=2^u5^v implies that
the only possibilities below 32 are 2,8,20. The case M=8 gives p=55 and is
impossible. The case M=20 gives p=139 and

\[
\eta_p=\frac{20(7-4/7)}{139-11/14}=\frac{40}{43}.
\]

For every M>=32, the bound T(p)<=1 gives

\[
\eta_p\le\frac{45M}{49M-14}
\le\frac{240}{259}<\frac{40}{43};                 \tag{9}
\]

the displayed rational function decreases with M. Thus any M!=2 would
give `F<(21/10)*(40/43)=84/43`, again contradicting (8). Only M=2 remains,
which is exactly p=13 with the child set in (7).

## 4. Further mandatory leaves and an analytic a>=14 certificate

The vertices 3,7,13 use 2+3+1=6 units of the exact 2-budget. If a=6 they
exhaust P, and the exact 5-budget again gives e=1. Hence a>=10. The next
possible value, a=10, has `2^10+1=1025=5^2*41` and t=2 even, contradiction.
Therefore

\[
\boxed{a\ge14\quad\text{for every odd }e\ge3.}     \tag{10}
\]

If the leaf 19 is absent, (6) can be divided by its factor `56/51`, giving
`F<1071/560<1600/819`, contradiction. If the leaf 31 is absent, its factor
`16/15` can be removed, giving `F<63/32`. But (10) implies

\[
F\ge\frac2{(1+2^{-14})(1+5^{-3})}
=\frac{409600}{206451}>\frac{63}{32}.              \tag{11}
\]

Thus every exact balance with odd e>=3 has all four leaves 3,7,19,31, as well
as the unary parent 13 of 7. These results use no finite cutoff on the
unknown support, no bound on K, and no bound on the number of branches.

## 5. A separate leaf-31 refinement from the composite 121

For any finite actual upward path starting at 61, let theta be its usual
normalized additive sum. If it has no parent then theta=0. A first multiplier
m=2 would give 121=11^2, impossible. If m=8, the possible parent is 487,
whose residue is 2 modulo 5, so (1) bounds theta by `(1+4/7)/8=11/56`.
All remaining possible effective multipliers satisfy m>=14 and give theta<=1/7.
This argument does not assume the multiplier is smooth and therefore covers
paths through branches. Hence theta_61<=11/56.

Starting instead at 31, a first multiplier 2 leads to 61 and gives

\[
\theta_{31}\le\frac{1+11/56}{2}=\frac{67}{112}.
\]

Any other first multiplier is >=8 and gives theta<=1/4, and the empty path
also satisfies the displayed bound. Thus the universal leaf-31 factor can
be improved from 16/15 to

\[
\frac{32}{31-67/112}=\frac{3584}{3405}
=\frac{16}{15}\cdot\frac{224}{227}.               \tag{12}
\]

In a selected-child path partition the path ending at leaf 31 is unique, so
(12) replaces its one factor. If 31 is absent, its contribution 1 is still
below the new factor. Thus (6) can always be sharpened to
`F<=U*(224/227)`. This is a replacement of the original four-state leaf-31
cap, and must not be multiplied a second time into a dynamic-programming
cap which has already included the obstruction 61 -> 121.

## 6. Limits and verification

The upper bounds (6) and (12) remain above 2, so they do not themselves
contradict the source target approaching 2. These structural constraints do
not bound the total leaf count or the exception count, and do not prove H2.
The rest of H2, in particular its even-e family, is not handled by this note.

Run `python3 -I -S branch_forcing_certificate.py` for the exact finite product
and all rational comparisons. The general no-cutoff argument is (4)-(5);
the executable certificate handles its finite arithmetic constant, not an
empirical sample of unknown forests. No Lean compilation or kernel audit is
claimed in this resumed runtime.
