# Independent audit of an explicit bounded-complexity exponent bound

Date: 2026-11-30. The fresh shared ledger snapshot
`5fd3f68773ad04f40ed2f524b1a99bd9ba339ff6` was read from
`research_phase6/ledger_start.md`. No definition or original H2
hypothesis is changed. The following is a complete paper derivation
of an explicit version of M09, with its additional structural
hypotheses retained.

## 1. Formula and quantifiers

Let `ExactData a e P` hold, with \(a,e\ge1\). For the complete
ordinary-prime forest on \(P\), let \(L\) be the number of leaves
and \(K\) the number of internal vertices with smooth multiplier
\(M(p)=2^{v_2(p+1)}5^{v_5(p+1)}\ne2\). Fix natural numbers
\(L_0,K_0\), and assume \(L\le L_0\), \(K\le K_0\).

Define, using only natural-number operations,

\[
\begin{aligned}
N&=2L_0+K_0,\\
C(H)&=H2^H,\\
D(x)&=x^x,\\
U(H)&=64(L_0+1)D(C(H))^2,\\
H_0&=2,\qquad H_{i+1}=U(H_i),\\
\boxed{A(L_0,K_0)&=2C(H_N)^2+4.}
\end{aligned}
\]

Then \(a\le A(L_0,K_0)\). Exactly \(N\) recurrence steps suffice
to evaluate the bound; the proof uses the \(N+1\) disjoint intervals
\((H_i,H_{i+1}]\), \(0\le i\le N\). No height bound is an input
to the recurrence. Its size is extremely large, but it is an explicit
finite integer depending only on \(L_0,K_0\).

## 2. The structural count and finite pure segments

Call a vertex critical if it is a leaf, has at least two ordinary
children, or is internal with \(M(p)\ne2\). Every noncritical vertex
has exactly one child \(q\) and satisfies \(p+1=2q\).

A nonempty finite forest has at most \(L-1\) branching vertices,
so the number of critical vertices is at most
\(L+(L-1)+K\le N\). If the forest is empty, its critical count is
zero, also at most \(N\). Choosing the slightly looser \(N\)
avoids any hidden assumption \(L_0>0\).

Starting at an odd prime \(q\), an upward pure segment has

\[
q_j=2^j(q-1)+1.
\]

Its index \(q-1\) would be divisible by \(q\) and strictly larger
than \(q\), by Fermat's theorem. Hence a segment consisting entirely
of primes has length \(m\le q-2\). If \(q\le H\), every endpoint
therefore satisfies

\[
q_m\le2^H(H-1)+1\le H2^H=C(H).
\]

Suppose no critical vertex lies in \((H,U(H)]\). From any vertex
at most \(U(H)\), repeatedly follow its unique child while the
current vertex is noncritical. Strict descent ends at a critical
vertex \(q\). It is at most \(U(H)\), hence at most \(H\) by
the supposition. The reversed path is a finite pure prime segment,
so the starting vertex was at most \(C(H)\). Thus

\[
P\cap(C(H),U(H)]=\varnothing.
\]

This is a finite argument. It neither extracts an infinite ray nor
assumes a bound on exceptional multipliers.

## 3. A rational gap uniform in the five exponent

Write \(F(S)=\prod_{p\in S}(p+1)/p\) and
\(\Theta_e=2\cdot5^e/(5^e+1)\). Exact balance says

\[
(1+2^{-a})F(P)=\Theta_e<2.
\]

For every subset \(S\subseteq P\), therefore
\(F(S)<\Theta_e<2\). Write its unreduced fraction as
\(F(S)=u/d\), with positive integers \(u,d\). The fraction need
not be reduced. Then

\[
\boxed{\Theta_e-F(S)\ge\frac1{4d^2}.}
\]

To prove this, put \(x=5^e\). If \(x+1\ge4d\), the positive
integer \(2d-u\) is at least 1, so

\[
\Theta_e-u/d=2-u/d-2/(x+1)
\ge1/d-1/(2d)=1/(2d)\ge1/(4d^2).
\]

If \(x+1<4d\), the numerator
\(2xd-u(x+1)\) is a positive integer. The same gap is therefore
at least \(1/(d(x+1))>1/(4d^2)\).

This split covers **every** \(e\ge1\) in one estimate. It neither
fixes \(e\) nor assumes a prior upper bound on it.

Take now \(S=P\cap[1,C]\), where \(C=C(H)\). Its denominator
is \(d=\prod_{p\in S}p\). There are at most \(C\) distinct
positive integers in \(S\), each at most \(C\), hence
\(d\le C^C=D(C)\). The gap is at least \(1/(4D(C)^2)\).

## 4. A finite product-tail estimate

The complete forest is covered by the ancestor paths of its at most
\(L_0\) leaves. Along such a path, parent and child satisfy
\(p\ge2q-1\). For integer \(B\ge2\), the first vertex above
\(B\) has \(q_0-1\ge B\), so the path's reciprocal tail is
at most \(\sum_{j\ge0}1/(2^jB)=2/B\). Overlapping paths only
increase this upper bound. Thus

\[
\sum_{p\in P,\ p>B}\frac1p\le\frac{2L_0}{B}.
\]

For \(S=P\cap[1,B]\), the elementary finite product inequality
\(1-\prod(1-x_i)\le\sum x_i\), with \(x_i=1/(p_i+1)\), gives

\[
\begin{aligned}
F(P)-F(S)
&=F(P)\left(1-\prod_{p\in P\setminus S}\frac p{p+1}\right)\\
&\le2\sum_{p\in P\setminus S}\frac1{p+1}
\le2\sum_{p\in P\setminus S}\frac1p
\le\frac{4L_0}{B}.
\end{aligned}
\]

This uses the proved upper bound \(F(P)<2\); it does not bound
the product tail by replacing its factors with an unjustified sum.
No logarithmic limit or compactness theorem is used.

## 5. One interval must contain a new critical vertex

Suppose again that \((H,U(H)]\) contains no critical vertex. By
Section 2, the prefix through \(C=C(H)\) equals the prefix through
\(U=U(H)\). Sections 3 and 4 and exact balance give

\[
\frac1{4D(C)^2}
\le\Theta_e-F(S)
=F(P)-F(S)+2^{-a}F(P)
\le\frac{4L_0}{U}+2^{1-a}.
\]

The first term is strictly less than \(1/(16D(C)^2)\), because
\(U=64(L_0+1)D(C)^2\). For the second, \(C\le2^C\) gives
\(D(C)\le2^{C^2}\). If \(a\ge2C^2+5\), then

\[
2^{1-a}\le\frac1{16\cdot2^{2C^2}}
\le\frac1{16D(C)^2}.
\]

The upper bound for the gap is consequently less than
\(1/(8D(C)^2)\), contradicting its lower bound
\(1/(4D(C)^2)\). Therefore such a large \(a\) forces a critical
vertex in \((H,U(H)]\).

## 6. The finite iteration and audit conclusion

For \(H\ge2\), the functions above are increasing and
\(U(H)>H\). If \(a>A(L_0,K_0)\), then for every \(0\le i\le N\),

\[
a\ge2C(H_N)^2+5\ge2C(H_i)^2+5.
\]

Each of the \(N+1\) disjoint intervals \((H_i,H_{i+1}]\) then
contains a critical vertex. This contradicts the critical count
at most \(N\). The explicit bound follows.

The recurrence and all constants pass independent mathematical audit.
In particular, the rational-gap estimate does not depend on a hidden
bound for \(e\), the iteration count does not depend on the labels of
the critical vertices, and the pure-segment bound is derived from
primality rather than assumed. This is a paper proof of the conditional
bound. It does not establish uniform \(L_0,K_0\) for the original H2,
and it is not presented as a Lean proof of the full global theorem.

## 7. Separately checked finite-segment arithmetic

`FiniteCunninghamSegments.lean` now proves the finite closed form,
the length bound \(m\le q-2\), and the endpoint bound
\(q_m\le H2^H\) when \(q\le H\). Both the primality conditions
and the recurrence are restricted to the finite segment. No hypothetical
infinite prime extension is assumed.

The file compiled with exit status 0 under Lean 4.33.1 and the pinned
Mathlib. Its three principal axiom reports are exactly
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, or
new axiom is present. These checked arithmetic lemmas support Section 2;
the global recurrence argument above is still recorded as a paper proof.

## 8. The same explicit bound controls both exponents

The identical recurrence actually gives

\[
\boxed{\max(a,e)\le A(L_0,K_0).}
\]

For the additional bound on \(e\), set
\(\Theta_a=2\cdot2^a/(2^a+1)\). Exact balance becomes
\((1+5^{-e})F(P)=\Theta_a\), so every finite prefix satisfies
\(F(S)<\Theta_a<2\). The proof in Section 3 uses only that its
parameter \(x\) is a positive integer; substituting \(x=2^a\)
therefore gives the same gap \(\Theta_a-F(S)\ge1/(4d^2)\),
uniformly in \(a\).

If an interval \((H,U(H)]\) contains no critical vertex, the same
prefix and tail estimates now yield

\[
\frac1{4D(C(H))^2}
\le\Theta_a-F(S)
=F(P)-F(S)+5^{-e}F(P)
\le\frac{4L_0}{U(H)}+2^{1-e},
\]

where \(5^{-e}\le2^{-e}\) and \(F(P)<2\) were used. Consequently
\(e\ge2C(H)^2+5\) forces a critical vertex in the interval by exactly
the same constants as before. If \(e>A(L_0,K_0)\), the \(N+1\)
disjoint intervals again require more than \(N\) critical vertices.
Thus \(e\le A(L_0,K_0)\), completing the displayed corollary.

This strengthening retains all structural hypotheses. It does not
assume or infer a uniform bound on \(L\) or \(K\) for H2.

## 9. Independent semantic review of the rational-gap Lean helper

The root-authored `UniformAbundanceGap.lean` was read in full. Its
`uniform_positive_gap` takes natural \(N,D,m\), \(D>0\), and
the exact strict inequality \(N(m+1)<2mD\), then proves over the
rationals

\[
\frac1{4D^2}\le\frac{2m}{m+1}-\frac ND.
\]

The wrapper `uniform_positive_gap_of_div_lt` takes the corresponding
strict inequality between fractions and derives the cross-multiplied
one using positive denominators. The proof's cases \(m+1\le4D\)
and \(m+1>4D\) both have the correct inequality directions. There
is no assumption that the fraction is reduced and no upper bound on
\(m\). The allowed value \(m=0\) is harmless because the strict
inequality then has no natural-number solution. Thus the helper applies
to both \(m=5^e\) and \(m=2^a\) exactly as required above.

No semantic discrepancy or hidden height hypothesis was found. This
review concerns the helper's source and quantifiers; its presence does
not by itself formalize the forest-tail estimates or the global finite
iteration.

