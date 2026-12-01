# Friedland: shifted marked-pencil rectangular family, exact construction

2026-12-02 JST. **Paper-level mathematical proof and exact finite-field regressions. Not Lean kernel accepted. The original conjecture is open.** This is an independently unpacked **corollary of the earlier marked `(k+1)`-points `k`-plane theorem** in `research/friedland-uniform-k-plus-one-marks-20261130/diagnostics/FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md`; it is **not** claimed new relative to the older research or the literature.

## Theorem and exact rank

For all integers `n>=3,t>=1`, put

```
a=n+1, b=n*t+2, h=(n-1)*t+1, c=n*h, r=(n+1)*h.
```

Then the ordered critical conditions `3<=a<=b<=c<=(a-1)(b-1)` hold, and the generic complex tensor rank is exactly

```
grank(a,b,c)=r=ceil(a*b*c/(a+b+c-2)).
```

**Arithmetic proof.** `D=a+b+c-2=n^2*t+2n+1`, `D-r=n+t>0`, `r*D-a*b*c=r` and `0<r<D`; therefore `(r-1)*D<abc<=r*D`. Consequently `r=ceil(abc/D)` exactly. The standard dimension lower bound rules out smaller generic rank. It suffices to construct `r` rank-one triples whose full tangent matrix has row rank `abc` over the complex numbers.

## A local marked-pencil theorem with one extra column

Write `m=n+1` and `b=m+n(t-1)+1`. Work with the tensor space `C^m tensor C^b tensor C^n` and the same number of rank-one factor triples `r=m*h`. Consider:

* **Marked diagonal:** for every `i=0,...,m-1`, let `x_i=e_i`, `y_i=f_i` and `z_i=e_i` for `i<n`, whereas `z_n=sum_{u=0}^{n-1}e_u`. These `m=n+1` third vectors have the property that every `n` form a basis.
* **Inner points:** for `i,j in Z/mZ` with `j` not equal to `i,i+1,i+2`, add one point with third factor zero, first factor `e_i+epsilon e_(j-1)`, second factor `f_j+epsilon f_(i+2)`. There are `m(m-3)` such points.
* **Full arm groups:** for each of `t-1` disjoint groups of `n` new second-mode coordinates, add `m(n-1)` rank-one points with third factor zero. Write `w_i=(1,i+1,0,...,0)` for `i=0,...,m-1`; for `ell=1,...,n-1` let `p_(i,1)=e_1-(i+1)e_0` and `p_(i,ell)=p_(i,1)+e_ell` if `ell>=2`. Use `x=e_i+eta e_(i+ell mod m)`, `y=p_(i,ell)` in that external group, `z=0`.
* **One remaining column:** for the final new second-axis coordinate `L=b-1`, add `n` points `x=e_i+theta e_0`, `y=f_L`, `z=0` for `1<=i<=n`, with `theta !=0`.
* **One dummy point:** `x=y=z=0`, used only to make the total labels divisible by `m` for gluing.

Total terms are exactly

```
m + m(m-3) + (t-1)m(n-1) + n+1
    = m*((n-1)t+1) = r.
```

### Exact dual annihilator calculation

Let `H_(ij)` denote the `C^n`-dual coefficient vector of a tensor covector annihilating all derivatives. Marked `z`-variations force `H_(ii)=0`. Marked first/second variations force `H_(ij)(z_i)=H_(ij)(z_j)=0` for `i !=j`; in each external column `L`, they force `H_(iL)(z_i)=0`. Every nonmarked point has third factor zero, so contributes only a vector equation from its `z`-variation. Because second-mode factor supports of the inner, full-arm, and last-column points are pairwise disjoint, the resulting linear equations split into these three sectors.

1. **Inner sector.** At `epsilon=0`, the `m(m-3)` inner equations eliminate all entries except the gap-1 and gap-2 pairs `(i,i+1),(i,i+2)`. The selected equations are
   `H_(ij)+epsilon(H_(i,i+2)+H_(j-1,j))+epsilon^2 H_(j-1,i+2)=0`.
   The first derivative, projected to marked evaluations at `z_i,z_j`, evaluates the surviving gap-1 and gap-2 entries against `m-3` distinct third vectors outside each pair. Together with their two marked vanishings, there are `m-1=n` independent evaluations, so the whole zero-order kernel is annihilated. The polynomial perturbation lemma (injectivity of the stacked zero-order/first-order map implies a nonzero determinant for some `epsilon`) proves that the inner sector is full rank over characteristic zero.
2. **Full arm group.** For each exterior block, the zero-order equations for `p_(i,ell)` force its row `H_i` to belong to the one-dimensional exterior span of `w_i`, say `H_(i,L)=w_i[L] h_i`, where `h_i(z_i)=0`. The first derivative of the `ell`-th arm equation, evaluated against `z_i`, gives `(j-i)h_j(z_i)=0` for `j=i+ell mod m`. The nonzero scalars `j-i` and the fact that any `n` of the marked `z` vectors form a basis force all `h_j=0`. The same determinant perturbation lemma gives a full-rank specialization of that sector.
3. **Single residual column: an exact elimination, no perturbation lemma needed.** The `n` added point derivatives yield vector equations `H_(iL)+theta H_(0L)=0` for `i=1,...,n`. The marked constraint `H_(iL)(z_i)=0` implies `theta H_(0L)(z_i)=0` for each `1<=i<=n`. The `n` vectors `z_1,...,z_n` are a basis, so for any `theta !=0`, all `H_(0L),...,H_(nL)` vanish exactly.

For each of finitely many inner and external sectors, the above reasoning proves that a determinant minor polynomial is nonzero; their product is a nonzero polynomial over `C`. Choose simultaneous values of the shared factor-coordinate variables at which all minors are nonzero. This proves the local tangent matrix is onto `C^(m*b*n)`. The dummy point does not contribute.

## Gluing local certificates into the full three-axis tensor

Partition the `r=m*h` labels into `h` groups of size `m`, and the `c=n*h` third coordinates into `h` disjoint groups of `n`. In group `g`, take the `m` labels of that group as the marked points, and regard all other labels as nonmarked, including one dummy label. By relabeling, the preceding local theorem gives a nonempty open set of first-/second-mode factors `x,y` for which the tangent matrix restricted to the `g`-th third-axis group is full row rank with exactly these marked labels and third factors in that group; all other third factors are zero on that group.

The finite intersection of those nonempty Zariski-open rank conditions in the common first-/second-factor affine parameter space is nonempty because the coefficient field `C` is infinite and the polynomial ring is an integral domain. Fix common factors in that intersection. For each group, choose independent third-mode coefficients supported **only on that group's third-coordinate sector**, with marked `z_i` values there. Thus each label's third factor is supported in its **own** group and contributes its `x/y` variations to that group alone; its third-factor variation columns are independent for each target third coordinate. Consequently the global original tangent Jacobian, after ordering by third-coordinate groups, is a direct sum of surjective local maps. This gives a full-rank complex tangent matrix of size `abc` rows and exactly `r` rank-one terms.

Using the standard generic-rank tangent criterion plus the matching dimension lower bound proves the displayed generic-rank equality. The original bounded-integral Lean witness follows mathematically by the nonzero-minor polynomial finite-grid lemma, but the exact Lean connection is not yet kernel compiled.

## Exact computational reproduction

* `python3 friedland_marked_rectangular_residue_one.py --max-n 9 --max-t 4`: reconstruct the **actual** local derivative matrices and compute exact GF(101) ranks. **28/28 full**, maximum local 3420x18810 of rank3420.
* `python3 friedland_marked_rectangular_residue_one_global.py --max-n 5 --max-t 2`: use deterministically chosen common `x,y` in the entire tensor, with `h` groups of `m` marked points and third factors in their assigned groups. Exact GF(101) 6/6 whole-tensor ranks full: `(4,5,9):180/180`, `(4,8,15):480/480`, `(5,6,16):480/480`, `(5,10,28):1400/1400`, `(6,7,25):1050/1050`, `(6,12,45):3240/3240`.

The all-parameter conclusion is the paper linear-algebra/gluing proof above, **not** finite extrapolation. No Lean binary or official CI passed in this session. The series is covered by the broader previous `Uniform (k+1)-marked k-plane` paper claim; the new value is a fully worked independent special-case proof and an explicit one-column elimination. Larger residue counts `s>=2` are not treated by this construction; see companion obstruction note.