# A unimodular cross-sector construction for every first dimension a ≥ 2

**Status:** exact mathematical construction and independently checked integer matrices; formal Lean proof for the general-\`a\` theorem remains to be completed. The fixed \`a = 7\` Lean candidate is \`diagnostics/TensorSevenCrossUnimodular.lean\`.

## Statement

For any natural number \`a ≥ 2\`, over any commutative ring \`R\`, there exist
\`x₁, x₂ : Fin a → Fin a → R\` and \`y,z : Fin a → Fin 2 → R\` such that, for every \`T : Fin a → Fin 2 → Fin 2 → R\`, there exist \`v,w : Fin a → Fin 2 → R\` satisfying

\[
 T_{ijk}=\sum_{t=0}^{a-1}\bigl(x_{2,t i}v_{tj}z_{tk}+x_{1,t i}y_{tj}w_{tk}\bigr).
\]

This is precisely the **Cross a 2 a** hypothesis in the published \`SixSliceTensor.grow\` lemma, specialized to block width 2. For each \`a\` an *integer* coefficient matrix with determinant ±1 witnesses it, so reduction modulo a prime is unnecessary.

## Elementary blocks

For \`a = 2\`, take (rows indexed by \`t=0,1\`):

\[
 x_1=\begin{pmatrix}1&0\\1&0\end{pmatrix},\quad
 x_2=\begin{pmatrix}0&1\\0&1\end{pmatrix},\quad
 y=z=\begin{pmatrix}1&0\\0&1\end{pmatrix}.
\]

Then \`w[t,k]=T[0,t,k]\`, \`v[t,j]=T[1,j,t]\` is an explicit inverse. In the basis ordered by \`(i,j,k)\` and \`(t,v_0,v_1,w_0,w_1)\`, the 8×8 coefficient matrix has determinant **−1**.

For \`a = 3\`, take

\[
 x_1=\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix},\quad
 x_2=\begin{pmatrix}0&1&1\\1&0&1\\1&1&0\end{pmatrix},\quad
 y=z=\begin{pmatrix}0&1\\1&0\\1&1\end{pmatrix}.
\]

The corresponding 12×12 integer matrix has determinant **+1**. An explicit inverse, with \`T_{ijk}=T(i,j,k)\`, is:

| Coordinate | Expression |
|---|---|
| v(0,0) | \`T201\` |
| v(0,1) | \`-T110+T111\` |
| w(0,0) | \`T000-T001-T010+T011-T200+T210\` |
| w(0,1) | \`T110-T111+T211\` |
| v(1,0) | \`T200\` |
| v(1,1) | \`-T000+T001+T010-T011+T200\` |
| w(1,0) | \`-T001+T011+T100-T110\` |
| w(1,1) | \`-T001+T011+T101-T110-T201\` |
| v(2,0) | \`T001-T011+T110\` |
| v(2,1) | \`T110\` |
| w(2,0) | \`T000-T001+T011-T110-T200\` |
| w(2,1) | \`T011-T110\` |

Substitute these formulas in the 3-block cross-sector expression. All 12 tensor coordinates agree identically over \`ℤ\`, so the proof survives base change to every commutative ring.

## All a ≥ 2

Every integer \`a ≥ 2\` is a sum of 2s and at most one 3:
- even \`a=2u\`: use \`u\` copies of the 2-block;
- odd \`a=3+2u\`: use one 3-block and \`u\` copies of the 2-block.

Pad each block's \`x₁\` and \`x₂\` by zero outside its assigned first-coordinate range, and use distinct summand indices \`t\` for different blocks. Then the \`4a×4a\` cross-sector matrix is block diagonal with 8×8 and 12×12 blocks.

Its determinant equals \`(-1)^u\`. Thus its inverse is again an integer matrix and the full cross-sector map is surjective for **all a≥2**, including odd a.

For \`a=7=3+2+2\` the 28×28 determinant is **+1**, with an explicit integral inverse encoded in \`TensorSevenCrossUnimodular.lean\`. Its exact columns and both inverse products \`AB=BA=I\` have been independently checked from the committed GitHub source.

## Consequence for the Friedland problem

Cross no longer needs case-by-case randomized searches when the growth block width is 2. However, proving the generic-rank conjecture still requires independently:
1. a spanning base tensor \`Spans a d d base\`,
2. a border certificate \`Border a d 2 base a\`,
3. the rank arithmetic showing \`ceil(a(d+2t)²/(a+2(d+2t)-2)) = base+a*t\`.

The existing growth lemma is in \`reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean\` (\`SixSliceTensor.grow\`). It is declared **private**, so the new theorem must either be formalized in the same module or the generic growth theorem should be exposed via a public wrapper.

For \`a=7,d=28,base=90\`, complete finite-field calculations currently certify the base over GF(5) and border over GF(3), and the present construction proves Cross over the integers. The exact predicted-rank identity holds for every even \`m≥28\`. **The missing step is Lean-kernel verification of the large base and border arithmetic certificates and their integration into the formal growth theorem**.

The odd case starting at \`m=29\` requires an additional adjustment at \`m=85\`: the critical ceiling increases by 6 from 83 to 85, not by 7. A fixed +7 growth cannot resolve all odd sizes at optimal rank.

No claim is made here that the full conjecture is proved.
