# Friedland H2, first axis four: explicit all-width integer tangent witnesses

**Date:** 2026-12-01 (JST). **Status:** a complete paper-level argument with independently reproducible integer/modular certificates. **Not** an officially checked Lean theorem. The full Friedland conjecture and the remaining `a >= 8` square formats remain unresolved.

## Theorem

For every integer `m >= 3`, set `r=2*m-1`. There exist **explicit** vectors
`x_t in Z^4`, `y_t,z_t in Z^m` for `t=0,...,r-1` such that the tangent map

\[
  \bigoplus_{t<r}(\mathbb Q^4\oplus\mathbb Q^m\oplus\mathbb Q^m)
  \longrightarrow \mathbb Q^4\otimes\mathbb Q^m\otimes\mathbb Q^m,
  \quad (u_t,v_t,w_t)_t \longmapsto
  \sum_t u_t\otimes y_t\otimes z_t+x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t
\]

is surjective. Every integer coordinate belongs to

\[
  \boxed{\{0,1,\dots,\max(4,m-2)\}}.
\]

In particular, all coordinates lie in the formal H2 permitted domain
`Fin (8*m*m+1)`, and `ceil(4*m*m/(4+2*m-2))=2*m-1`.
This proves the **mathematical `a=4` specialization** of the bounded integer witness in upstream [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348). It does **not** prove that entire PR's H2 (other first dimensions remain).

## Literal closed-form factors

Use these five triples on the first three coordinates of the two long modes:

```
X = [(4,1,0,1), (2,4,2,0), (1,3,4,3), (4,0,4,0), (2,1,1,3)]
Y = [(1,2,1), (0,3,2), (3,3,4), (2,1,3), (4,4,4)]
Z = [(3,1,1), (0,0,1), (1,2,2), (3,4,4), (3,4,1)]
```

All these Y and Z rows are padded with zeros to length `m`. For each `l=3,...,m-1`, append **exactly two** points, using standard basis vectors `e_i` of the appropriate axes:

\[
 \begin{aligned}
 P_l&=(e_0^{(4)}+(l-1)e_2^{(4)},\quad e_l^{(m)},\quad e_l^{(m)}),\\
 Q_l&=(e_1^{(4)}+(l-1)e_3^{(4)},\quad e_l^{(m)}+e_0^{(m)},\quad e_l^{(m)}+e_0^{(m)}).
 \end{aligned}
\]

There are `5+2(m-3)=2m-1` points. The largest coordinate is exactly at most `max(4,m-2)`.

## Base `m=3`: check over the integers

For the first five triples, construct the `36 x 50` tangent matrix in lexicographic row order `(i,j,k)` and `t`-block column order `(du_t[0..3],dv_t[0..2],dw_t[0..2])`. Select zero-based columns

```
[0,1,2,3,4,5,7,8,10,11,12,13,14,15,17,18,20,21,22,23,
 24,25,27,28,30,31,34,35,38,40,41,42,43,44,45,47]
```

The determinant is `-25624958282852047257600000`, and its residue modulo 101 is **24**. The standalone script `friedland_a4_explicit_polynomial_certificate.py` reconstructs this entire minor entry-by-entry using the Python standard library and checks its modular determinant. The independent SymPy computation in `friedland_a4_induction_independent.py` reproduces the full integer determinant.

Therefore the base tangent map is surjective over `Q` and `C`.

## A six-by-five projected certificate valid for every integer h >= 2

Let `V=Q^4`. For every integer `h`, introduce the quotient projection

\[
 \pi_h:V\longrightarrow E=\mathbb Q^2,\qquad
 \pi_h(x_0,x_1,x_2,x_3)=(x_2-hx_0,\ x_3-hx_1).
\]

Its kernel `K_h` is spanned by `k_1=e_0^{(4)}+h e_2^{(4)}` and `k_2=e_1^{(4)}+h e_3^{(4)}`.

For `W=Y,Z`, construct the **literal** projected base matrix `C_W(h)` of size `6 x 5`, with rows `(a,j)` for `a=0,1`, `j=0,1,2`, columns the five base points and entry

\[
 C_W(h)_{(a,j),t}=\pi_h(X_t)_a\,W_{t,j}.
\]

Its signed maximal row-deletion cofactors `alpha_W(h)` form a `2 x 3` matrix (the six entries of a left-null vector): `alpha_W(h)_{a,j}=(-1)^{3a+j} det(C_W(h) with row (a,j) deleted)`.

Define

\[
 D(h)=\alpha_Y(h)_{0,0}\alpha_Z(h)_{1,0}
       -\alpha_Y(h)_{1,0}\alpha_Z(h)_{0,0}.
\]

**Exact polynomial identity**, verified without floating-point arithmetic:

\[
\boxed{D(h)=-1536(h-1)^4(3h^2+2h-3)
(7817h^4-70291h^3-13291h^2+14007h-1242).}
\]

For `h>=2`, the first two factors are nonzero. The quartic has coefficients `[4,0,8,6,6]` modulo 13 (from highest power to constant); its values for residues `h=0,...,12` are

```
[6,11,10,4,12,6,2,8,11,3,7,12,12]
```

and **none is zero**. Therefore `D(h) != 0` for every integer `h>=2`.

Consequently, both 6-by-5 projected matrices have rank exactly 5: if one had rank below 5 all its five-by-five cofactors would vanish, contradicting `D != 0`. Each has a one-dimensional left-nullspace. Their (unique up to scalar) annihilators have **linearly independent values at `e_0`** in `E*`, because that 2-by-2 determinant is `D(h)`.

The independent certificate script reconstructs all twelve 5-by-5 **polynomial** cofactors via the Leibniz formula, checks the cofactor-vector kernel identity coefficient by coefficient, reproduces the above factorization, and checks all 13 residue classes. Two additional rank-two minors (whose factorizations are in the script) provide an optional stronger check on the normals; they are not required for the all-width induction.

## Rank property of the projected old points at arbitrary width m

Assume that the explicit factors have been constructed through width `m`, and put `h=m-1`. The five base projected columns lie in `E tensor Q^3` and have rank 5 by the preceding fixed-size certificate.

For every `l` with `3<=l<m`, the two other old projected columns are

\[
 \pi_h(P_l.x)\otimes P_l.W=(l-1-h)u\otimes e_l,
 \qquad
 \pi_h(Q_l.x)\otimes Q_l.W=(l-1-h)v\otimes(e_l+e_0),
\]

where `u,v` is the standard basis of `E`. Because `l-1<h`, these two columns have linearly independent components in the *new* coordinate `e_l`; no other old pair has a component in that coordinate. Consequently **each pair adds precisely two dimensions**, and the projected old-column span has rank

\[
 5+2(m-3)=2m-1 \quad\text{in the }2m\text{-dimensional space }E\otimes\mathbb Q^m.
\]

Let `alpha_W^m` be its unique nonzero annihilating bilinear form. Its restriction to the first three long coordinates must be a nonzero multiple of the base `alpha_W(h)`: if it restricted to zero, annihilation of the two independent `e_l` projections would force the entire form to vanish. (In fact, for a normalization of the base form, one can extend it by `alpha_W^m(u,e_l)=0` and `alpha_W^m(v,e_l)=-alpha_W(h)(v,e_0)`.) Thus the two projected annihilators **still have independent evaluations at `e_0`**, as certified by `D(h) != 0`.

This is the exact property needed for the growth step; one does not need a generic or Zariski-open specialization at any width.

## Width growth: a direct dual-space proof

Extend the old points by zeros to `W'=W⊕Q e` and `Z'=Z⊕Q f`; append

\[
 P_m=(k_1,e,f),\qquad Q_m=(k_2,e+e_0,f+e_0),
\]

where `k_1=e_0^{(4)}+h e_2^{(4)}`, `k_2=e_1^{(4)}+h e_3^{(4)}` and `h=m-1`. These are precisely the two new points given by the closed formula.

To show surjectivity, let `H` be a covector annihilating **all** tangent variations at these old and new points. Decompose `H` into four pieces according to

\[
 V\otimes W'\otimes Z'=
 (V\otimes W\otimes Z)\oplus(V\otimes e\otimes Z)
 \oplus(V\otimes W\otimes f)\oplus(V\otimes e\otimes f).
\]

1. Variations of the old three factors in their old coordinates give the entire old target by induction; thus the `(W,Z)` component of `H` vanishes.
2. Variations of the **first factor** at `P_m=(k_1,e,f)` cover the whole `(e,f)` block; thus the corresponding component of `H` also vanishes.
3. Variations of the **second and third factors** at `P_m` and `Q_m`, restricted to the old `W,Z` directions, show that each of the two cross-block covectors vanishes upon insertion of `k_1` and `k_2` in the first mode. They therefore descend from `V` to `V/K_h=E`.
4. Variations of the old points in the *new* W and Z coordinates force the two cross-block covectors to annihilate the respective projected spans. Since each projected span has codimension one, the cross-block covectors are `c*alpha_Z^m` and `d*alpha_Y^m` for scalars `c,d`.
5. Variations of the **first factor** at `Q_m` now give, for every `v in E`,

   \[c\,\alpha_Z^m(v,e_0)+d\,\alpha_Y^m(v,e_0)=0.\]

   As these two functionals are independent by the projected certificate, `c=d=0`. Hence all components of `H` vanish.

The annihilator of the new tangent space is trivial, so the tangent map is surjective at width `m+1`. The base case and induction prove the theorem **for every integer width `m>=3`**.

This argument is valid over `Q`; no approximate rank calculation, complex genericity assertion, or finite-to-infinite extrapolation is needed. The integer factors themselves are specified explicitly by the formula.

## Limits and independent tests

- Exact 36-by-36 base minor checked modulo 101 and independently over the integers.
- Twelve signed polynomial cofactors checked using a standalone pure Python implementation; a degree-10 polynomial identity and 13 exact modular residues certify every integer growth parameter `h>=2`.
- Direct independent GF(101) tangent/full projected-rank regressions were performed through width 15 (including the next-step construction); these finite regressions are **not** the reason the all-width theorem holds.
- The all-width theorem is **not Lean-kernel accepted**. The next target is to formalize the polynomial identity plus the abstract dual-space induction with the *original* H2 definitions (without weakening the target).
- The source conjecture is known for first dimension <=4; the significance here is the unusually simple **explicit bounded integer** witness for the exact current H2. Formats with first axis >=8 and nonsquare rectangles still need proof, as does the upstream seven-slice family H1.