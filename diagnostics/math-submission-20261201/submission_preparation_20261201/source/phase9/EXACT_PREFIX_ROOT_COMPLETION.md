# Exact prefix root products, source completion, and a finite attachment bound

**Status:** four new Lean files compile with Lean 4.33.1 and the pinned
mathlib. All 29 printed axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. These results are necessary
conditions for the original `ExactData`, with no bound on the number of
leaves or exceptional internal vertices. They do **not** exclude leaf
divergence or prove H2.

The new point is that the denominator of a complete finite prime prefix
is exactly its **root product**, after cancellation. This root product
is generally much smaller than the product of all prefix primes used
in the phase8 certificate. The two complete sources then give an
effective bound on how long that exact prefix can remain unchanged.

## 1. Definitions and the hypotheses actually used

Let `E : ExactData a e P`. Thus `P` is a finite set of distinct ordinary
primes, meaning primes different from 2 and 5, and

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
 =2^{a+1}5^e\prod_{p\in P}p.                 \tag{1}
\]

The actual forest has all ordinary factors of `p+1` as its children.
Exact balance supplies closure, unique parenthood, and ordinary
squarefreeness. At every actual vertex,

\[
p+1=M_p\prod_{q\in C(p)}q,\qquad
M_p=2^{h_p}5^{t_p},\qquad
h_p=v_2(p+1)\ge1,\quad t_p=v_5(p+1)\ge0.     \tag{2}
\]

These are the actual valuation multipliers, not arbitrary coefficients
attached to a displayed graph. As before, `K` counts the **internal**
vertices with `M_p != 2`; it does not count every branching vertex.

For a natural cutoff `T`, put

\[
S_T=\{p\in P:p\le T\},\qquad U_T=P\setminus S_T,
\]

and let `R_T` be the roots of the actual forest restricted to `S_T`.
Every child of a vertex in `S_T` is smaller, so this prefix is closed
under taking all children. Define

\[
D_T=\prod_{r\in R_T}r,\quad
H_T=\sum_{p\in S_T}h_p,\quad V_T=\sum_{p\in S_T}t_p,\quad
N_T=\prod_{p\in S_T}M_p=2^{H_T}5^{V_T}.       \tag{3}
\]

Empty products are 1, so these definitions also cover an empty prefix.
The Lean definitions are `prefixRoots`, `prefixRootProduct`, and
`smoothNumerator`. The abundance ratio is
`ratio S = product(p+1) / product(p)` over the rationals.

Sources for the underlying construction are `BalanceCore.lean`,
`ExactBinaryForest.lean`, `ExactFiveForest.lean`, and
`ExactForestCutoff.lean`; the prefix forest itself is from
`SmoothLeafTail.lean`.

## 2. Complete cancellation gives the exact reduced denominator

Multiply (2) over `S_T`. Unique parenthood means that every nonroot
appears once, and only once, in the product of all child sets. Therefore

\[
\prod_{p\in S_T}(p+1)
 =N_T\prod_{q\in S_T\setminus R_T}q.
\]

Multiplying by `D_T` gives the division-free natural-number identity

\[
\boxed{
\left(\prod_{p\in S_T}(p+1)\right)D_T
 =N_T\prod_{p\in S_T}p.
}                                                        \tag{4}
\]

All denominators are positive. Consequently,

\[
\boxed{F(S_T)=\frac{N_T}{D_T}
                  =\frac{2^{H_T}5^{V_T}}{D_T}.}           \tag{5}
\]

Every factor of `D_T` is an ordinary prime. Thus

\[
\gcd(N_T,D_T)=1.                                         \tag{6}
\]

The root product is therefore the actual reduced denominator, not just
one possible presentation of the fraction. Also

\[
D_T\mid\prod_{p\in S_T}p.                                \tag{7}
\]

This cancellation holds for arbitrary branching and all multiplier
patterns. The generic finite-forest identity is
`NatForest.root_product_cancellation`; its actual instantiations and
coprimality proof are in `ExactPrefixRootProduct.lean`.

## 3. Which roots remain: true source roots and boundary roots

Define the boundary set

\[
B_T=\{q\in S_T:\exists p\in P, p>T, q\in C(p)\}.         \tag{8}
\]

A child of a higher vertex cannot have another parent inside the
prefix. Conversely, a prefix root which is not a root of the full
forest has a parent, and that parent must exceed `T`. Hence

\[
R_T=(R_{\rm source}\cap[1,T])\ \dot\cup\ B_T.              \tag{9}
\]

Here the true full-forest roots are exactly

\[
R_{\rm source}
 =\operatorname{OrdFactors}(2^a+1)
       \cup\operatorname{OrdFactors}(5^e+1).               \tag{10}
\]

The two source factor sets are disjoint by unique ordinary supply.
Neither source can supply a prime that is also supplied by a vertex.
Writing

\[
Q_T=\prod_{q\in R_{\rm source},\ q\le T}q,
\qquad W_T=\prod_{q\in B_T}q,
\]

we obtain the exact root-load decomposition

\[
\boxed{D_T=Q_TW_T.}                                      \tag{11}
\]

This tells us what a denominator lower bound is charging: already
visible factors of the two sources and ordinary primes waiting for a
higher parent. It does not replace those quantities by a leaf count.

All statements (8)-(11), including the characterization of the actual
source roots, are formalized in `ExactPrefixCompletion.lean`.

### The exact completion equation retains both full sources

Cancel the complete prefix in (1) using (4). The remaining vertices
must satisfy

\[
\boxed{
(2^a+1)(5^e+1)N_T\prod_{p\in U_T}(p+1)
 =2^{a+1}5^eD_T\prod_{p\in U_T}p.
}                                                        \tag{12}
\]

No ordinary factor is suppressed, and the upper forest need not be a
single chain. `prefix_completion_equation` proves (12) in natural
arithmetic by multiplying by the positive prefix product and cancelling.

For interpretation, when `a>0`, taking 2-adic and 5-adic valuations in
(1) gives the familiar budgets

\[
\sum_{p\in P}h_p=a,\qquad
c+\sum_{p\in P}t_p=e,\quad c=v_5(2^a+1).                 \tag{13}
\]

Indeed the binary source has 2-adic valuation 0, the five-source has
2-adic valuation 1, the five-source is not divisible by 5, and the
ordinary-prime product is divisible by neither 2 nor 5. Thus a prefix
spends exactly `H_T,V_T`, and the remaining budgets are
`a-H_T,e-c-V_T`. The number of remaining vertices is at most `a-H_T`
because each one spends at least one unit of 2-adic valuation.
These valuation interpretations are elementary paper consequences of
(1); the new Lean completion theorem deliberately uses (12), which
does not require subtraction of exponents or the premise `a>0`.
The individual source valuation facts are already in
`ExactBinaryForest.lean` and `ExactFiveForest.lean`.

## 4. The uniform tail now forces root mass, not full-prefix mass

Phase8 proved for every natural `m`, without assumptions on `L,K`,

\[
0\le F(P)-F(S_{2^m})
 \le\varepsilon_m,
\qquad
\varepsilon_m=\frac{4(m+1)^2+8}{2^m}.                      \tag{14}
\]

The two exact normalized source identities are

\[
(1+2^{-a})F(P)=\frac{2\cdot5^e}{5^e+1},\qquad
(1+5^{-e})F(P)=\frac{2\cdot2^a}{2^a+1}.                   \tag{15}
\]

The earlier uniform rational-gap lemma applies to any natural numerator
and positive natural denominator lying strictly below
`2z/(z+1)`. Applying it to **(5)** gives

\[
\frac1{4D_{2^m}^2}\le\varepsilon_m+\frac2{2^a},
\qquad
\frac1{4D_{2^m}^2}\le\varepsilon_m+\frac2{2^e}.           \tag{16}
\]

The second estimate uses `5^e >= 2^e`. The integer numerator and
positive denominator suffice for the gap lemma; (6) additionally shows
that no further cancellation could improve `D_T`.

If either source exponent is at least `m`, then

\[
\boxed{
m\le\max(a,e)\quad\Longrightarrow\quad
2^m\le[16(m+1)^2+40]D_{2^m}^{\,2}.
}                                                        \tag{17}
\]

If both are at least `m`, the gap to the integer 2 is stronger:
since `N_T<2D_T`, the integer `2D_T-N_T` is at least 1. Thus
`1/D_T <= 2-F(S_T)`. On the other hand,

\[
2-F(P)\le\frac2{2^a}+\frac2{2^e}.
\]

Combining this inequality with (14) proves

\[
\boxed{
m\le\min(a,e)\quad\Longrightarrow\quad
2^m\le[4(m+1)^2+12]D_{2^m}.
}                                                        \tag{18}
\]

Equations (16)-(18), including the integer-gap and source-error
arguments, are all formalized in `PrefixRootCertificates.lean`.

By (11), these also quantify a necessary boundary load when the small
source-root product is controlled. For example, the paper consequence
of (18) is

\[
W_{2^m}\ge
\frac{2^m}{[4(m+1)^2+12]Q_{2^m}}.                         \tag{19}
\]

In logarithms this is
`log Q + log W >= m log 2 - log(4(m+1)^2+12)`.
It is a product/size constraint. It is not a lower bound on the number
of roots unless their individual sizes are independently bounded.

## 5. A concrete cutoff: a fixed prefix cannot postpone all new vertices

For a positive root product `D`, define

\[
k(D)=2D^2+16,\qquad U(D)=2^{k(D)}.                        \tag{20}
\]

The constants are intentionally coarse. A completely finite theorem is

\[
\boxed{
S_{U(D_H)}\subseteq S_H
\quad\Longrightarrow\quad
\max(a,e)<k(D_H).
}                                                        \tag{21}
\]

In particular, equality of the two complete prefixes is sufficient.
The stated containment version is stronger and needs no ordering of the
two cutoffs. These are statements about all actual vertices, not merely
leaf counts or selected child products.

To prove (21), set `n=D_H^2+4`. Phase8's finite modulus, together with
the abundance estimate, gives

\[
F(P)-F(S_{2^{2n+8}})\le\frac2{2^n}.                      \tag{22}
\]

If `max(a,e)>=2n+8`, the appropriate one of the two source-error terms
is at most `1/2^n`. Under the containment premise, product monotonicity gives
`F(S_H)>=F(S_U)`, so (16) at the given prefix would imply

\[
\frac1{4D_H^2}\le\frac3{2^n}.
\]

But `12D_H^2<2^{D_H^2+4}`, so the opposite strict inequality holds.
The elementary inequality `r<2^r` suffices to prove this numerical
step. No limiting argument is used.

Consequently, if

\[
\max(a,e)\ge k(D_H),                  \tag{23}
\]

some actual prime lies in `(H,U(D_H)]`. Choose the least actual prime
`p>H`. Every one of its children is smaller than `p`. Minimality
therefore places all of them at or below `H`, while their parent `p`
lies above `H`. Hence

\[
\boxed{
H<p\le U(D_H),\qquad C(p)\subseteq B_H.
}                                                        \tag{24}
\]

This is `forced_boundary_extension` in `PrefixResolution.lean`.
It gives two precise possibilities. If `C(p)` is empty, `p` is a new
actual smooth leaf and `p+1=2^{h_p}5^{t_p}`. If `C(p)` is nonempty,
the new vertex attaches to one or more existing boundary roots.
True source roots cannot be reused. Furthermore (2) immediately gives
the paper consequence `M_p <= p+1 <= U(D_H)+1`. Thus, for a fixed
prefix meeting (23), the first unresolved vertex cannot escape solely
by choosing an arbitrarily large smooth multiplier.

There is no additional premise `H<=U(D_H)`. If no new vertex occurred
in the interval, `S_U` would be contained in `S_H`, even when `H>U`.
That would contradict (21). In particular, the source-exponent premise
itself forces `H<U(D_H)`. The containment strengthening and this removal
of an unnecessary cutoff-ordering assumption were identified in the
independent root review and are included in the final Lean theorem.

## 6. What remains free, and why this does not rule out leaf divergence

These results improve the finite state that must be tracked. They do
not make that state range over a fixed finite set as the prefix grows.
The value `D_H` can increase, so the next admissible cutoff `U(D_H)`
can increase as well. The theorem does not bound the number of times
a new leaf or a new attachment may appear.

The exact one-vertex update makes the issue explicit. This paragraph is
a paper deduction from the proved prefix and boundary identities.
Suppose `p` is the least new vertex, let

\[
Q=\prod_{q\in C(p)}q,\quad
C=\prod_{r\in R_H\setminus C(p)}r,\quad D_H=QC,
\quad p+1=M Q.
\]

Adding `p` replaces its child roots by the new root `p`. Thus

\[
D_{\rm new}=pC=MD_H-C,\qquad N_{\rm new}=MN_H.             \tag{25}
\]

For the integer deficit `G_H=2D_H-N_H`,

\[
G_{\rm new}=MG_H-2C.                                     \tag{26}
\]

Every ordinary prime dividing `C` comes from the old root set, but
the update introduces the new root prime `p`. Therefore the support
of the cofactor `C` is not confined to a single fixed finite prime set
through an arbitrarily long sequence of updates. Treating it as fixed
would repeat exactly the unsupported uniformity step that the S-unit
analysis has to avoid.

A fixed root set, fixed source-root product, or a uniform bound on
`D_H` over all relevant cutoffs would combine with the new certificates
to give further exclusions. No such uniform restriction has been
proved here. Unique ordinary supply, distinct smooth leaves, the
global valuation budgets, and the universal tails remain compatible
with the logical possibility of indefinitely changing finite prefixes.
Nothing in (17), (18), or (24) gives `L` or `K` a uniform upper bound.

## 7. Formal verification and provenance

| New file | Main verified content | Printed axiom reports |
|---|---|---:|
| `ExactPrefixRootProduct.lean` | Generic complete-child cancellation; actual prefix ratio; smooth numerator powers; reduced root denominator | 6 |
| `ExactPrefixCompletion.lean` | Boundary characterization; disjoint root partition; actual source roots; complete two-source completion equation | 6 |
| `PrefixRootCertificates.lean` | Both uniform source gaps; quadratic and linear root-load certificates | 8 |
| `PrefixResolution.lean` | Subset ratio monotonicity; explicit modulus arithmetic; finite prefix-containment bound; least-new-vertex boundary attachment | 9 |

The exact dependency versions are Lean **4.33.1** and mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. The verification record
`prefix_root_verification.json` includes SHA-256 hashes, compiler exit codes,
warning/error counts, and all 29 parsed axiom lists. There are no
new axioms, admitted proofs, or externally supplied root-denominator
or tail assumptions in the actual theorems.

The phase8 tail input is `ActualSmoothTail.lean`, and the explicit
modulus input is `SmoothTailModulus.lean`. The existing rational-gap
lemma is in `UniformAbundanceGap.lean`; its connections to the actual
two sources are in `ExactAbundanceGap.lean` and `ExactProductTail.lean`.
The full-prefix denominator certificate previously appeared in
`UniformTailExclusion.lean`. Replacing that denominator by the proven
reduced root product, supplying the exact source/boundary completion
identity, and proving (21)-(24) are the new contributions here.

## 8. Correction to the phase8 weakened block model

The original phase8 note `UNIFORM_SMOOTH_TAIL.md`, Section 6, includes
the weakened two-component model

\[
A_N=\{3\}\cup\{10\cdot2^i+1:0\le i\le N\},\qquad
B_N=\{8\cdot2^i+1:0\le i\le N\}.
\]

Its statement that there are “exactly two leaves and exactly one
internal multiplier different from 2” must be read and explicitly
labelled as a statement about **displayed block coefficients**:
`L_block=2`, `K_block=1`. It is not a statement about the original
`K(P)`, which is defined from actual prime factorization and the full
ordinary child sets. These block labels are often composite, so the
model is not an `ExactData` forest in the first place.

For example, at `N>=4` the displayed edge `129 -> 65` uses
`129+1=2*65`. Its block coefficient is 2, but the numerical smooth
factor of 130 is 10 because `130=2*5*13`. The factor 5 was hidden
inside the composite block labelled 65. Thus the displayed block
coefficient is not the actual valuation multiplier.

More precisely, if one evaluates the numerical function
`2^{v_2(p+1)}5^{v_5(p+1)}` at the displayed internal labels, the number
with value different from 2 is `1+floor(N/4)`. The first component
contributes its initial coefficient 4. In the second component the
internal index `i>=1` has successor `2(2^{i+2}+1)`, whose 5-adic
valuation is positive exactly when `i` is divisible by 4. This count
is still **not** the original `K(P)` of a valid prime forest.

The finite telescoping identities and limiting product 2 in that
weakened model remain correct. They only show that uniform tails and
the local block hypotheses alone do not imply irrationality or a
uniform positive gap. This terminology correction changes none of
the actual phase8 Lean theorems, none of their hypotheses, and none
of the root-product results above.

The phase9 integrated package preserves the original note as
`PRIOR_PHASE8_UNIFORM_SMOOTH_TAIL.md` and annotates the corrected
`UNIFORM_SMOOTH_TAIL.md`; the frozen phase8 package is left intact.
