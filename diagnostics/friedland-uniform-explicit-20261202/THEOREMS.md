# Friedland: dimension-uniform explicit tangent witnesses, an exact rank band, and an induction obstruction

Date: 2026-12-02 (JST). Scope: paper-level exact linear algebra, finite exact arithmetic checks, **not** an official Lean 4 acceptance. The full original conjecture is still open. We use the original tangent-map formula, not an auxiliary rank predicate.

## 1. An explicit construction with **no bounded first-two-axis restriction**

**Theorem 1.** For every pair of integers `a,b >= 2` and every `1 <= c <= (a-1)(b-1)+1`, write

- `p=a-1`, `q=b-1`, `B=p*q`, `r=B+1`;
- `e_0,...,e_p` for the standard basis of `Q^a` and `f_0,...,f_q` for `Q^b`;
- `g_0,...,g_(c-1)` for the standard basis of `Q^c`.

Define `r` triples indexed by a distinguished point `0` and pairs `(i,j)` with `1<=i<=p`, `1<=j<=q`:

```
x_0 = e_0,                   y_0 = f_0,
z_0 = g_B if c=B+1, otherwise 0;

x_ij = e_i + j e_0,           y_ij = f_j + i f_0,
z_ij = g_((i-1)*q+j-1) if (i-1)*q+j <= c, otherwise 0.
```

Every coordinate is a nonnegative integer <= `max(a-1,b-1)`; all third-factor entries are 0 or 1. **These `r` points' exact tangent map onto `Q^(a*b*c)` is surjective.** In particular the same fixed first/second factors work *simultaneously for every width* up to `B+1`; no random, generic, or existential factor choice is needed. For the ordered original problem `3<=a<=b<=c`, the allowed numerical formal bound is `0..2abc`, and all displayed entries satisfy it.

**Proof.** Let `E_ij=e_i ⊗ f_j`, `E_i=e_i⊗f_0`, `F_j=e_0⊗f_j`, `E_00=e_0⊗f_0`. Form the `B+1` rank-one matrices

```
M_0 = E_00,
M_ij = x_ij ⊗ y_ij = E_ij + i E_i + j F_j + i*j E_00.
```

They are linearly independent: their coefficients on the interior coordinates `(i,j)>=1` form an identity matrix, and `M_0` has the remaining center coordinate. Their span `S` has dimension `B+1`. In `Mat_(a×b)(Q)/S`, the `p+q` classes `[E_i],[F_j]` form a basis, because all `E_ij` are equivalent to `-i E_i - j F_j` and `[E_00]=0`.

For a chosen mark `(s,t)`, the first-factor derivatives of `M_st` at directions `e_0,e_l` and the second-factor derivatives at `f_0,f_j` are, in the quotient:

```
∂x(e_0) ≡ F_t,
∂y(f_0) ≡ E_s,
∂x(e_l) ≡ (s-l) E_l - t F_t     for l != s,
∂y(f_j) ≡ -s E_s + (t-j) F_j   for j != t.
```

As `s-l` and `t-j` are nonzero rationals, these classes span the entire quotient. Thus the span of `S` and the tangent directions of **any** marked `(s,t)` is the whole `a*b`-dimensional matrix space. For the distinguished mark `0` instead, `∂x(e_l)=E_l` and `∂y(f_j)=F_j`, also spanning the quotient.

In every third-coordinate slice `g_k`, derivatives in the third factor of **all** `r` points contribute `M_0,...,M_ij`, hence span `S`. At least one factor triple has third factor exactly `g_k`: for `0<=k<B` it is the unique `M_ij` with slot `k`, and if `k=B` it is `M_0`. Only the first/second-factor derivatives of that marked point contribute additional directions to that slice. They span the quotient by the preceding calculation. These derivatives and the third-factor derivatives have mutually independent parameter coordinates for distinct slices (the former marked points are different for each slice; all third-coordinate derivative parameters are independent). Therefore the full `a*b*c`-row tangent matrix is surjective. QED.

The proof works over any field whose characteristic does not divide any nonzero difference `s-l` or `t-j`; in particular it works over `Q`, `R`, `C`, and finite fields of characteristic greater than `max(a-1,b-1)`. It does not assume an unproved generic-position lemma.

## 2. A uniform rank-sharp infinite family for **arbitrary** a,b

**Theorem 2.** Suppose `3<=a<=b`, let `B=(a-1)(b-1)` and `L=ceil(B/(a+b-1))`. Every `c` satisfying

```
b <= c <= B,
B-L+1 <= c
```

has the **exact** generic complex rank

```
granka,b,c = ceil(a*b*c/(a+b+c-2)) = B+1.
```

Furthermore, the *literal* original bounded integral tangent witness exists with `B+1` terms and all entries <=`b-1`, by Theorem 1.

**Arithmetic proof.** Put `s=a+b-2`, `c=B-delta`, `P=ab=B+s+1`. The exact integer identity is

```
ceil(P*c/(c+s)) = P - floor(P*s/(c+s))
                 = B+1 - floor((delta+1)*s/(c+s)).
```

The final floor vanishes exactly when `(delta+1)*s < c+s`, i.e. when `delta*(s+1)<B`. For integer `delta>=0` this is `delta <= ceil(B/(s+1))-1`. This is precisely the theorem's interval. The lower bound is the standard parameter-count bound and Theorem 1 supplies the matching upper bound. QED.

Example: `a=b=n` admits `L=floor(n/2)` consecutive final critical widths for every `n>=3`, without finite arithmetic certificates for each n.

**Provenance:** This rank-sharp final band was already identified mathematically in the shared-ledger F-013; the new contribution here is the completely explicit, small-coordinate, all-a,b,c tangent witness, whose validity does not rely on the boundary theorem's existential/genericity machinery. Do not claim the rank-band result itself is new literature.

## 3. Further universal bounded-integral witness lemma

**Theorem 3 (linear coordinate grid).** Let `a,b,c,r>=1`. Suppose some **complex** r-point tangent map on `C^a⊗C^b⊗C^c` is surjective. Then another surjective r-point tangent map exists with all factors integral and nonnegative, satisfying the sharper **coordinatewise** bounds

```
0 <= x[t,i] <= b+c-1,
0 <= y[t,j] <= a+c-1,
0 <= z[t,k] <= a+b-1.
```

**Proof.** Fix a nonzero `N×N` maximal minor `F` of the symbolic tangent Jacobian (N=abc). This is a nonzero polynomial with integer coefficients. At each point t, denote derivative columns `X_i`, `Y_j`, `Z_k`. Over the rational function field in the factor coordinates there are the two independent Euler identities

```
sum_i x[t,i] X_i = sum_j y[t,j] Y_j = sum_k z[t,k] Z_k.
```

In particular the full set of `b+c` columns `Y_j,Z_k` is linearly dependent, so no nonzero maximal minor can contain all of them. Since the variable `x[t,i]` occurs only in these columns and only with degree one in each, `deg_(x[t,i]) F <= b+c-1`. Cyclically, `deg_y F <= a+c-1` and `deg_z F <= a+b-1`. A nonzero polynomial with individual variable degrees `d_v` cannot vanish on the full Cartesian grid with `d_v+1` distinct values in the v-th coordinate: induct on the number of variables and use the univariate root bound. Evaluate `F` on the corresponding product of nonnegative integer grids to obtain a nonzero integer determinant. The resulting tangent map is surjective. QED.

This strengthens the prior linear-grid note `THEOREM_GENERAL.md` by subtracting **one** from each individual-variable bound, justified by an actual Euler column identity. It is conditional on *complex* tangent surjectivity and does **not** itself prove arbitrary Friedland nondefectivity. For `a,b,c>=1` all bounds are <= `abc`, hence lie within the original `Fin (2abc+1)` domain.

## 4. A genuine all-dimensional obstacle: why naive one-axis growth fails

**Theorem 4 (zero-padding obstruction).** Suppose a configuration of r factor triples for `(a,b,c)` is extended to `(a,b,c+1)` by giving **every old third factor zero in the new coordinate** and adding k arbitrary new rank-one points. The new-coordinate slice of its tangent image has dimension at most

```
r + k*(a+b-1).
```

**Proof.** Each original point contributes only its new third-coordinate derivative, a single matrix `x_t⊗y_t`. At a new point `(x,y,z)` with new z-coordinate λ, the new-slice variation is `λ(δx⊗y+x⊗δy)+δz_new(x⊗y)`. If λ≠0 this lies in the matrix rank-one tangent space of dimension at most `a+b-1`; if λ=0 its dimension is at most one. Summing dimensions yields the inequality. If `r+k(a+b-1)<ab`, new-slice surjectivity and hence full tangent surjectivity are impossible. QED.

**Corollary (an infinite obstruction).** For **every integer n>=4** let

```
r_n=ceil(n^3/(3n-2)),
r_n'=ceil(n^2*(n+1)/(3n-1)),
k_n=r_n'-r_n.
```

Then `r_n + k_n*(2n-1) < n²`. Hence no zero-padding extension of a rank-sharp `n×n×n` witness using only `k_n` new points can solve the `n×n×(n+1)` tangent problem.

For `n=4,...,9` direct integer calculation gives deficits `n²-(r_n+k_n(2n-1))` equal to `2,6,11,17,10,17` respectively. For `n>=10`, set `u=n³/(3n−2)`, `Δ=2n²(n−1)/((3n−1)(3n−2))`. The ceiling identities imply `r_n<u+1`, `k_n<Δ+1`, while

```
n² - [u+1 + (2n-1)*(Δ+1)]
= 2n*(n³ - 10n² + 9n - 2)/((3n-2)*(3n-1)) > 0
```

since `n³-10n²+9n-2=n²(n-10)+9n-2>0` at `n>=10`. This proves the corollary for all n, not merely the tested range. The obstruction is **specific to zero-padding and a minimal term increment**; it is not a counterexample to Friedland and does not exclude adjusting old third factors.

## 5. Next general family beyond the proven band

For any `n>=4` set

```
a=n,  b=n+2,  c=n²-n-1,  r=n²-2,
s=a+b-2=2n,  ab-r=2n+2,  q=(ab-r)-s=2.
```

The exact identities

```
r*(a+b+c-2)-a*b*c=2,
ceil(a*b*c/(a+b+c-2))=r
```

hold for every n. These are uniform **near-perfect, 2-dimensional-slack** formats of the prior q=2 Gale rank-deficit study. They fall exactly one third-axis coordinate beyond the earlier Vandermonde local-circuit bound `c <= r-ceil(r/a)`. A general all-n proof requires the existing q=2 Gale direct-sum machinery; the research paper `FRIEDLAND_GALE_TWO_ROW_ROUNDING.md` claims the general q=2 case for a>=5 but depends on predecessor mathematical lemmas and has not passed the pinned Lean checker. We do **not** count this all-n family as independently proved in this session.

New exact finite certificate at `n=4`: format `(4,6,11)`, `r=14`, full 264×294 tangent row rank over GF(3). The stored literal 14 base-3-encoded triples were found by deterministic exploration, then audited by an **independent dense GF(3) Gauss–Jordan right inverse** whose full 264×264 product was checked at all 69,696 entries. Thus this individual dimension has a complete mathematical finite-field witness. The GF(3) certificate is provided separately, not mistaken for an infinite-dimensional proof.

The next target is the uniform q=2 *marked-plane direct-sum lemma* for this special series: if its exact geometric hypotheses can be proven and connected to the original private tangent map, it supplies an infinite genuinely new strict-rectangular family. Higher deficits `q>=3` and all other balanced formats remain open.

## 6. Reproducibility and verification levels

- `python3 friedland_uniform_explicit_boundary_20261202.py`: direct finite-field reconstructions in selected shapes, 66 exact local Jacobian checks and full original-tensor Jacobian checks over GF(101),GF(103); **theorem relies on symbolic proof, not these samples**.
- `python3 friedland_uniform_bands_audit_20261202.py`: exact integer checks for 11,026 pairs `(a,b)`, 347,445 first-plateau widths, 19,994 two-neighbor third-band arithmetic cases, and 9,997 zero-padding obstructions, in addition to the uniform algebraic proofs above.
- `python3 verify_friedland_4_6_11.py`: exact dense GF(3) 264×294 rank and all 69,696 entries of the right-inverse identity, source JSON `friedland_4_6_11_GF3_witness.json` (SHA256 `9d276f5b97434d5ae7966dcf7febc33a60cd2579b847535f9c01b83f21303bda`).
- **Formal status:** None of the new declarations has yet been compiled against the pinned Lean kernel. The boundary existence theorem is already in the upstream source as `SixSliceBoundary.boundary_witness`, but the new explicit formula and sharpened grid bound need their own formal verification.

Source references: arXiv:0805.3777 (Friedland, Conjecture 5.1); the published original `SixSliceBoundary.boundary_witness` in `reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean`; shared ledger F-013 and prior `FRIEDLAND_GALE_TWO_ROW_ROUNDING.md`/`FRIEDLAND_DEFICIT_TWO_VANDERMONDE.md`. No completion of the full original conjecture is claimed.