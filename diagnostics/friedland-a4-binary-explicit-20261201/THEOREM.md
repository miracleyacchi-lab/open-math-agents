# Explicit binary-seeded tangent spanning for all 4×m×m tensors

**Date:** 2026-12-01. **Status:** a mathematical proof with a finite, independently reproducible integer certificate, **not** a Lean-kernel accepted theorem. This concerns only the `a=4` specialization of H2 in [upstream PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348). The full Friedland conjecture remains open.

## Theorem

For every integer `m>=3`, let `r=2m−1`. The following explicitly defined `r` triples `(x_t,y_t,z_t)` of nonnegative integer vectors in `Q^4 × Q^m × Q^m` make the tangent map

\[
\begin{split}
  A_m : \bigoplus_{t=0}^{r-1}(\mathbb Q^4\oplus\mathbb Q^m\oplus\mathbb Q^m)&\to
            \mathbb Q^4\otimes\mathbb Q^m\otimes\mathbb Q^m,\\
 ((u_t,v_t,w_t))_t&\mapsto \sum_t
\bigl(u_t\otimes y_t\otimes z_t+x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t\bigr)
\end{split}
\]

surjective. All the coordinates lie in

\[
 \boxed{\{0,1,\ldots,\max(1,m-3)\}}.
\]

Since `ceil(4m²/(4+2m−2))=2m−1` for all `m>=3`, and `max(1,m−3)<8m²+1`, these witnesses exactly meet the numerical and integrality requirements of the `a=4` clause of H2.

## Explicit points

First take the following **five binary triples**, supported in the first three coordinates of the two long factors:

```
X = [[1,0,0,1],
     [0,1,0,0],
     [1,1,0,0],
     [0,1,1,0],
     [0,1,1,1]]
Y = [[0,1,0],
     [1,1,0],
     [1,1,1],
     [1,1,1],
     [1,0,0]]
Z = [[1,0,1],
     [1,1,1],
     [0,1,0],
     [1,0,0],
     [0,1,1]]
```

For each `ℓ=3,...,m−1`, adjoin exactly two points (standard basis vectors on the corresponding axes are denoted by `e_i`):

\[
\boxed{\begin{aligned}
P_\ell&=(e_0^{(4)}+(\ell-2)e_2^{(4)},\ e_\ell^{(m)},\ e_\ell^{(m)}),\\
Q_\ell&=(e_1^{(4)}+(\ell-2)e_3^{(4)},\ e_0^{(m)}+e_\ell^{(m)},\ e_0^{(m)}+e_\ell^{(m)}).
\end{aligned}}
\]

The original five `Y,Z` rows are padded with zeros. The total is `5+2(m−3)=2m−1` points. The maximum coordinate is `max(1,m−3)`.

## Finite base certificate: GF(2) full tangent rank

At `m=3`, the tangent matrix is `36×50`. Form its rows in lexicographic `(i,j,k)` order and columns in groups indexed by `t`, ordered `(du_0,...,du_3,dv_0,...,dv_2,dw_0,...,dw_2)`.

Exact binary row elimination yields rank `36`. An explicit set of 36 zero-based pivot columns is:

```
[0,1,2,3,4,6,7,8,10,11,12,13,14,16,17,18,20,21,22,23,
 24,25,27,29,30,32,33,34,35,39,40,41,42,43,45,48]
```

Thus the indicated `36×36` minor has determinant `1 mod 2`, and is nonzero over `Q`. This proves tangent surjectivity at width three. The exact audit script `verify_certificate.py` reconstructs the matrix directly from the binary triples, not from precomputed rank results.

## Six-by-five cofactor polynomial: one universal certificate

For any positive rational `h`, define

\[
\pi_h:\mathbb Q^4\to E=\mathbb Q^2,\quad
\pi_h(x_0,x_1,x_2,x_3)=(x_2-hx_0,\ x_3-hx_1).
\]

Its kernel `K_h` has basis

\[
 k_1=e_0^{(4)}+h e_2^{(4)},\qquad k_2=e_1^{(4)}+h e_3^{(4)}.
\]

For `W=Y,Z`, make the **literal** `6×5` polynomial matrix `C_W(h)` with rows `(a,j)`, `a∈{0,1}`, `j∈{0,1,2}`, and columns `t=0,...,4`, entries

\[
(C_W(h))_{(a,j),t}=(\pi_h(X_t))_a\,W_{t,j}.
\]

Define the signed maximal row-deletion cofactors

\[
 \alpha_W(h)_{a,j}=(-1)^{3a+j}\det
 (C_W(h)\text{ with row }(a,j)\text{ deleted}).
\]

The standard cofactor identity gives `alpha_W C_W=0` coefficientwise in `Z[h]`. The **integer polynomial identity** for the two evaluations at `e_0` is:

\[
\boxed{D(h)=\alpha_Y(h)_{0,0}\alpha_Z(h)_{1,0}
              -\alpha_Y(h)_{1,0}\alpha_Z(h)_{0,0}
              =h^5(h+1)^2.}
\]

The Python standard-library script reconstructs all twelve `5×5` cofactor determinants using the Leibniz formula (120 permutations per determinant), verifies the two polynomial kernel identities, and checks the **entire coefficient tuple** of `D`, not just sampled values: in ascending powers of `h` it is `(0,0,0,0,0,1,2,1)`.

Hence `D(h)>0` for every real `h>0`; in particular for all positive integers. This entails:

* each `C_W(h)` has rank exactly 5, because if either rank were smaller, all its 5×5 cofactors would vanish;
* its left kernel is the line spanned by `alpha_W(h)`;
* the two linear functionals `alpha_Y(h)(-,e_0)` and `alpha_Z(h)(-,e_0)` on `E` are independent.

No genericity hypothesis or finite search in `h` is used in this certificate.

## Projected old columns at width m

Fix `m>=3` and let `h=m−2>0`. The projected columns of the **five binary base points** in each of `E⊗Q^m` are supported on the first 3 coordinates, have rank five, and have annihilators `alpha_Y(h),alpha_Z(h)` on those coordinates.

For any old appended index `3<=ℓ<m`, the two projected columns in each long mode `W` are exactly

\[
 (\ell-2-h)u\otimes e_\ell,\qquad
 (\ell-2-h)v\otimes(e_\ell+e_0),
\]

where `u,v` is the standard basis of `E`. Because `ℓ−2<h=m−2`, both coefficients are nonzero. Looking at the fresh coordinate `e_ℓ` shows the two columns are independent modulo all earlier columns and modulo the five base columns. By induction on `ℓ`, the `2m−1` projected columns have rank `5+2(m−3)=2m−1` in the `2m`-dimensional space `E⊗Q^m`.

Let `alpha_W^m` denote its (one-dimensional) annihilator. The restriction of this nonzero functional to `E⊗span(e0,e1,e2)` cannot vanish, since otherwise the independent `e_ℓ` coefficients of the pairs would force it to vanish on **every** coordinate. Therefore the base restriction is a nonzero scalar multiple of `alpha_W(h)`. Consequently the evaluations of `alpha_Y^m,alpha_Z^m` at `e0` remain linearly independent, by `D(h)≠0`.

## Induction: every tangent map is onto

Suppose the displayed construction is full at width `m`, with `m>=3`. Embed the old factor vectors into width `m+1` with zero new coordinate; adjoin the two displayed factors indexed by `ℓ=m`:

\[
 P_m=(k_1,e,f),\quad Q_m=(k_2,e+e_0,f+e_0),
 \quad h=m−2,
\]

where `e,f` are the newly added long-axis basis vectors.

Let `H` be a covector annihilating every tangent direction at all `2m+1` new-width factors. Decompose it into the four blocks of

\[
\mathbb Q^4\otimes(\mathbb Q^m\oplus\mathbb Q e)
                   \otimes(\mathbb Q^m\oplus\mathbb Q f).
\]

**(i) Old-old block:** The old points' variations in their old three coordinates span `Q⁴⊗Q^m⊗Q^m` by the inductive hypothesis. Hence `H` vanishes there.

**(ii) New-new block:** The first-factor variation at `P_m=(k1,e,f)` has arbitrary first-factor vector; hence `H` vanishes on `Q⁴⊗e⊗f`.

**(iii) Two cross blocks:** The second and third factor variations at `P_m` and `Q_m`, after discarding the already-vanishing old-old part, force `H` to vanish whenever its first tensor argument lies in `K_h=span(k1,k2)`. Thus both cross-block covectors factor through `E=Q⁴/K_h`. The old factors' variations into `e` or `f` force the cross covectors to annihilate the corresponding projected old columns. These projected columns have codimension one by the previous section. Therefore the cross covectors are scalar multiples `c·alpha_Z^m` and `d·alpha_Y^m`.

**(iv) The coupling:** The variation in the **first** factor at `Q_m=(k2,e+e0,f+e0)` gives, for every `u∈E`,

\[
 c\,\alpha_Z^m(u,e_0)+d\,\alpha_Y^m(u,e_0)=0.
\]

The two linear functionals on `E` are independent by `D(m−2)≠0`, hence `c=d=0`. Both cross-block covectors vanish. Thus `H=0`, proving the new tangent map surjective.

By induction, the construction is tangent-surjective over `Q` for **every** integer `m>=3`, and hence also over `C`. The formula has `r=2m−1` terms and coordinates in `0..max(1,m−3)`, exactly as claimed.

## Verification classification and limitations

- **Exact arithmetic, independently reproducible:** `36×50` base Jacobian full GF(2) row rank; 12 polynomial 5×5 cofactors, two cofactor kernel identities, exact polynomial factorization `D(h)=h⁵(h+1)²`.
- **Finite regression only:** explicit factors from the displayed formula were separately checked at every width 3 through 18 by exact GF(101) elimination, with rows `4m²` and terms `2m−1`. This is not the reason the all-width conclusion follows; the argument above is.
- **Mathematical infinite result:** the induction proves all widths once the finite identities are certified; it does not require any unproved genericity step.
- **Open formal obligation:** the proof is not yet compiled against the pinned upstream Lean private definitions; no official theorem/PR acceptance or full Friedland solution is claimed.

The formerly published `m−2`-coordinate bound based on five nonbinary base factors is valid but superseded by this smaller binary seed. The seven-slice H1 and other first axes in H2 (notably `a>=8`), as well as strict rectangular formats, remain open in this reduction.