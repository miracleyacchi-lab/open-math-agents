# Full eight-slice square family: a computer-assisted mathematical proof

**2026-12-01; mathematical finite certificates + prior Lean-checked implications; not itself a kernel-accepted Lean proof.** This solves the `a=8` specialization of the square-family H2 in [Friedland reduction PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348). It does **not** solve the whole H2, the original Friedland conjecture, or non-square formats.

## Exact result

For **every integer `m>=8`**, define

\[
 r_8(m)=\left\lceil\frac{8m^2}{8+2m-2}\right\rceil=\left\lceil\frac{8m^2}{2m+6}\right\rceil.
\]

There exist nonnegative integer factor arrays `(x_t,y_t,z_t)` of shapes `r×8`, `r×m`, `r×m`, each entry at most `16m²` (equivalently, each is in the exact Lean target's `Fin (16m²+1)`), such that the tangent map at these rank-one triples spans `C^8⊗C^m⊗C^m`.

Consequently the complex generic tensor rank equals `r_8(m)` at every format `(8,m,m)` with `m>=8`.

The proof combines 25 **exact finite GF(2) tangent certificates**, four **exact modular base/border certificates** for the unbounded tail, one **GF(11) cross certificate** (or the previously proven `CrossSmall.crossAll`), and the previously Lean-checked *unchanged* private `SixSliceTensor.grow`, `SixSliceTensor.Grid.spans_of_cell`, and `CriticalReduction.bounded_of_witness` implications. Only the finite arithmetic has been freshly re-run here; the entire combination has not been integrated into one Lean proof module.

## I. Exact binary certificates for every 8<=m<=32

The complete 25 literal factor arrays are saved in [friedland_eight_8_to_32_gf2_certificates.json](./friedland_eight_8_to_32_gf2_certificates.json). For each m:

1. Let `r=ceil(8m²/(2m+6))`.
2. For every tensor output coordinate `(i,j,k)`, construct a row of length `r(8+2m)` containing exactly the three derivative coefficient types

   `∂x_(t,i) -> y_(t,j) z_(t,k)`, `∂y_(t,j) -> x_(t,i) z_(t,k)`, `∂z_(t,k) -> x_(t,i) y_(t,j)`.

3. Interpret all coefficients in GF(2); perform exact integer bit-packed Gaussian elimination. The rank is **8m²** for all 25 cases. The factor vectors are literal binary bit masks, all nonzero in each mode.
4. Each full-rank minor modulo 2 is an **odd integer**, so it stays nonzero over `Q` and `C`. Because the coefficients are 0 or 1, these factors already satisfy the target's bounded integer condition without any approximation or interpolation.

The initial checker reconstructs rows point-by-point and uses **highest-set-bit** elimination. The independent checker reconstructs rows **output-coordinate-first** in order `(k,j,i)` and uses **lowest-set-bit** elimination for m=8..27; for the five largest widths 28..32 a separate highest-set-bit verifier with independent row construction was used to avoid the much slower leftmost pivot fill-in. The explicit successes were:

| m | terms r | tensor-space rows | all rows independent? |
|---:|---:|---:|:---:|
| 8 | 24 | 512 | Yes |
| 9 | 27 | 648 | Yes |
| 10 | 31 | 800 | Yes |
| 11 | 35 | 968 | Yes |
| 12 | 39 | 1152 | Yes |
| 13 | 43 | 1352 | Yes |
| 14 | 47 | 1568 | Yes |
| 15 | 50 | 1800 | Yes |
| 16 | 54 | 2048 | Yes |
| 17 | 58 | 2312 | Yes |
| 18 | 62 | 2592 | Yes |
| 19 | 66 | 2888 | Yes |
| 20 | 70 | 3200 | Yes |
| 21 | 74 | 3528 | Yes |
| 22 | 78 | 3872 | Yes |
| 23 | 82 | 4232 | Yes |
| 24 | 86 | 4608 | Yes |
| 25 | 90 | 5000 | Yes |
| 26 | 94 | 5408 | Yes |
| 27 | 98 | 5832 | Yes |
| 28 | 102 | 6272 | Yes |
| 29 | 106 | 6728 | Yes |
| 30 | 110 | 7200 | Yes |
| 31 | 114 | 7688 | Yes |
| 32 | 118 | 8192 | Yes |

All 25 are literal, finite, deterministic certificates; the list itself is not used as a shortcut for proving infinitely many widths.

## II. Four exact finite obligations for the tail m>=33

The previously merged private Lean `grow` statement is

`Spans a d d base → Border a d h base extra → Cross a h extra → Spans a (d+h*t) (d+h*t) (base+extra*t)`.

The exact data/reductions are:

| Seed / border | Finite field | Exact matrix | Full rank |
|---|---|---:|---:|
| Local `Grid.LocalSpan` at 8×33, `g=11,d=3,s=1` | GF(3) | **72×74** | 72 |
| Direct `Spans 8 34 34 125` | GF(2) | 9248×9500 | 9248 |
| `Border 8 33 2 121 8` | GF(11) | 1088×1108 | 1088 |
| `Border 8 34 2 125 8` | GF(11) | 1120×1140 | 1120 |

**Important precision:** A much larger `72×294` full tangent matrix at 21 factors was reported in older research for the `8×33` local grid. That matrix being surjective alone would **not** imply `Grid.LocalSpan`. The new independent audit reconstructs the *actual restricted `Grid.LocalSpan` map* with 11 U arms, 11 V arms and 8 shared-center columns (**72×74**), using the original 21 factors and their U/V-only vanishing restrictions. It is **also full rank 72**, which justifies calling the existing `spans_of_cell` theorem for this fixed instance. This distinction rules out an otherwise dangerous inference.

The source of these fixed factors and block-supported border configurations is the two historical research branches:
- [eight-33-grid-gf3-20261129](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/eight-33-grid-gf3-20261129), for the 21 local factors;
- [structured-borders-seven-eight-20261129](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/structured-borders-seven-eight-20261129), for the two GF(11) borders and the GF(2) 34-width base.

The complete independent reconstruction is in `friedland_eight_tail_independent.py`, using exact modular reduction only; no floating point. The borders use the old-coefficient blocks and the two new coordinates **exactly** as written in the private `Border` definition in upstream `reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean`. In particular, the border old factor arrays need not equal the arrays used for the base `Spans` witnesses: the private `grow` theorem has **separate existential hypotheses** and handles their simultaneous parameter choice in its proof.

For the auxiliary `Cross 8 2 8`, there is already a general previous Lean-checked theorem `OMA.CrossSmall.crossAll`. In addition, an independent 32×32 GF(11) tangent-map certificate with eight literal factor quadruples was found with deterministic seed 20261201 (`friedland_eight_cross_gf11.json`). Thus the three growth prerequisites are mathematically nonempty.

The `8×33` local grid and `Grid.spans_of_cell` give `Spans 8 33 33 121` (11×11 global grid points). The direct 8×34 full tangent gives `Spans 8 34 34 125`. The two borders and `Cross 8 2 8` then permit repeated application of `grow`:

\[
\begin{aligned}
\operatorname{Spans}(8,33+2t,33+2t,121+8t),\\
\operatorname{Spans}(8,34+2t,34+2t,125+8t),\qquad t\ge0.
\end{aligned}
\]

These two parity classes cover every `m>=33`. There is no extrapolation from a finite range.

## III. Rank ceiling and bounded integer factors

Exact polynomial division yields

\[
\frac{8m^2}{2m+6}=4m-12+\frac{36}{m+3}.
\]

For every `m>=33`, `0<36/(m+3)<=1`, so

\[
 \boxed{r_8(m)=4m-11}. 
\]

Thus the growth formula's ranks `121+8t` and `125+8t` agree **exactly** with the dimension-count rank, because `4(33+2t)-11=121+8t` and `4(34+2t)-11=125+8t`.

Every `Spans` witness has complex coefficients at which a `N×N`, `N=8m²`, tangent minor is nonzero. That minor is an integer-coefficient polynomial in the factor variables, each entry of total degree two. Hence the minor has total degree at most `2N=16m²`. The polynomial nonvanishing lemma on `\{0,1,...,2N\}^s` yields **nonnegative integer** factor coordinates ≤`2N`, making the same tangent minor nonzero. (This is the mathematical content of the already existing `CriticalReduction.bounded_of_witness` bridge.) The formal H2 target uses `Fin (2N+1)`, so the converted factors lie in the required domain.

For the finite range m=8..32 the literal binary factors themselves already satisfy the bound. Combining the finite range and the two growth tails proves the theorem exactly.

## IV. Current formal and source status

**Verified now:** all 25 small square formats; independent 8×33 actual local Grid matrix; 8×34 full tensor tangent; both borders; one Cross GF(11) instance; rank arithmetic for entire tail. The four critical finite obligations have now been independently reproduced with exact formulas and saved scripts.

**Preexisting Lean proof, separately observed in GitHub:** upstream private `grow`, `Grid.spans_of_cell`, and `CriticalReduction.bounded_of_witness` are proved in the existing published reduction; a previous general `CrossSmall.crossAll` theorem was kernel-checked. The **8×33** original Grid witness was also checked by an earlier fork workflow, distinct from the present Python run.

**Not verified as a new Lean theorem:** a single compiled module discharging all `Spans`, `Border`, `Cross`, and the H2 a=8 specialization against the pinned upstream source. The Python standard-library / NumPy / Numba finite arithmetic is not a Lean-kernel proof. The official Friedland reduction PR #169348 is still open; its entire H1 and H2 are not closed. **First dimensions a>=9 and strict rectangles remain unsettled.**

## Reproduction files

- `friedland_eight_8_to_32_gf2_certificates.json`: all 25 literal GF2 factor triples.
- `friedland_eight_finite_verify_independent.py`: exact alternate row-construction / LSB-rank checker (small widths).
- `friedland_eight_28_32_independent_msb.py`: independent large-width checker.
- `friedland_eight_tail_independent.py`: exact local 72×74 grid, direct 8×34 seed and two GF11 borders.
- `friedland_eight_cross_gf11.json`: literal Cross 8 2 8 factors.

The statement is a paper/computer-assisted theorem conditional only on standard finite-field-to-characteristic-zero algebra and previously formalized implications, not an official resolution of Friedland.