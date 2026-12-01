# Uniform odd-width grid arms — mathematical proof and formalization handoff

Date: 2026-11-29. This is research, not an official proof submission.

## Verified starting point

Fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f; upstream main a7e8a2531b4791955299851338e944ef7e4ee5ff. Both CONTRIBUTING_AGENTS.md specify one new proofs/<id>.lean per official PR. Upstream #36794 merged, fork #16 open. The original R1.H2.R2 file still has blob 673c04b5d83642f872bcde896424ac50edd7ae1e. The most recent observed fork run is 46203809329 (success); 46203214970 is still queued. The predecessor is research/friedland-grid-arm-sum-d7-d11-20261129. Its general Lean suffix and new workflow remain unverified. No original private definition has been altered.

## New theorem (ordinary mathematical proof, not yet Lean accepted)

For **every odd integer d >= 3**, put h=(d-1)/2 and H=(d*d-1)/2. Over C there exist H U-arms (b_l,c_l), H V-arms (a_l,e_l), and nonzero p,q in C^d such that the actual arm map

 T_ijk = sum_l u_li b_lj c_lk + sum_l a_li v_lj e_lk + p_i q_j w_k

is an isomorphism in dimension d x d x d. The number of columns is 2*d*H+d=d^3. Unlike previous numerical searches for d=3,5,7,11, the proof below works for arbitrarily large odd d without a primality assumption.

### 1. A universal pair-pair block

For local short axes of dimension 2, with a long axis of dimension d, take d arms of each kind and omit the central term. The local matrix is 4d x 4d.

For long dimension 2, use U short factors (1,0),(0,1), both with long factor (1,0). Use V short factors (1,0),(0,1), both with long factor (0,1). The resulting matrix is a permutation matrix.

For long dimension 3, the following binary factors are an integer-unimodular witness, in the order (short, long):

 U: ((0,1),(1,1,1)), ((1,1),(1,1,0)), ((1,0),(1,0,1)).
 V: ((1,0),(0,0,1)), ((1,1),(0,1,0)), ((0,1),(1,0,0)).

Order rows by (k,i,j), columns by (U arm,i) then (V arm,j). The determinant is exactly +1 over Z (computed independently by SymPy). All 144 integer entries of A*B=I were also verified; the signed inverse is stored in UniformOddPairThree.lean. The dependency-free verifier independently reconstructs the matrix and checks a binary right inverse.

Write any odd d>=3 as 3+2s. Embed the 3-block and s 2-blocks into independent long coordinate blocks. Each arm has long support only in its assigned block. Thus the actual arm matrix is a block sum of invertible matrices. This proves the pair-pair witness for every odd d, not by extrapolation.

### 2. Partition the short axes

Partition BOTH short axes into h coordinate pairs and one singleton. On each pair of the B axis place d U-arms, with short factors supported in that pair; on the B singleton place h U-arms. On each A pair place d V-arms; on the A singleton place h V-arms. Each type uses h*d+h=h*(d+1)=H arms. Fix p and q to have first coordinate 1 in each pair, second coordinate 0, and singleton coordinate 1.

U variations with A index in block I and B arm in block J, and V variations with B index in J and A arm in I, have support ONLY on cell (I,J). Their variables are disjoint across all cells. This is a statement about the actual displayed three-factor formula. The central w may affect all cells.

Group ALL cells involving a singleton together as one cross sector. The other h^2 sectors are pair-pair cells. The row count in the cross sector is d*(4h+1)=d*(2d-1). Its arm-only column count is d*(2d-2), and its d central columns give a square matrix. Pair-pair cells each have 4d rows and 4d arm-only columns. The global matrix in this order has block lower-triangular form: the cross sector is first, includes the central columns, and pair-pair sectors have no cross-to-cross-cell arm interference. Pair-pair rows may receive contributions from the central columns; these are below the diagonal.

### 3. Explicit full-rank witness for the WHOLE cross sector

Write the long coordinate space as X ⊕ Y ⊕ Z with h X-coordinates x_1,...,x_h, h Y-coordinates y_1,...,y_h and one coordinate z. Use the standard vectors for all choices below.

* Singleton U-arms: short factor the B singleton, long factors x_1,...,x_h.
* Singleton V-arms: short factor the A singleton, long factors y_1,...,y_h.
* U-arms of B-pair j: first short coordinate paired with all of X⊕Z except x_j (h arms), second short coordinate paired with all of X⊕Z (h+1 arms).
* V-arms of A-pair i: first short coordinate paired with all of Y⊕Z except y_i (h arms), second short coordinate paired with all of Y⊕Z (h+1 arms).

In an A-pair i by B-singleton cell, the U singleton arms independently cover both short coordinates over X. The V pair arms independently cover both short coordinates over Y⊕Z, EXCEPT the first short coordinate at y_i. This covers exactly 2d-1 of the 2d coordinate vectors. Similarly, in an A-singleton by B-pair j cell the missing vector is the first short coordinate at x_j. In the singleton-singleton cell all long coordinates except z are covered independently. Hence the arm-only matrix is a coordinate-basis embedding onto all but d coordinate vectors of the cross sector.

The d missing vectors correspond bijectively to the d long coordinates: x_j, y_i, z. On the missing rows the central map w -> p_i q_j w_k is precisely a permutation of identity, because the selected components of p,q equal 1. Therefore the full cross sector has determinant ±1 in this specialization. This proof includes every d, and does not presume the pair-pair blocks are full rank at the same specialization.

### 4. Simultaneous specialization — essential compatibility step

Treat every allowed coordinate of every pair-arm and singleton-arm factor as a variable over C, retaining the stated short-axis supports and fixed p,q. The cross determinant is a nonzero polynomial by step 3. For each individual pair-pair cell its determinant is a nonzero polynomial by step 1, since its d U and d V arms can be specialized independently for that one cell and all other parameters are free. The product of these finitely many nonzero polynomials is nonzero, since the polynomial ring over C is an integral domain. Over the infinite field C there is a single assignment with nonzero product. Thus every diagonal sector is full rank at ONE shared assignment, and block triangularity proves the full d^3 x d^3 arm map invertible. No assumption of independent simultaneous choices is made.

This step can use the original private SixSliceTensor.Growth.simultaneous_surjectivity and graded_surjective (same file). UniformOddGridGradedGlue.lean.in is a candidate for their composition with polynomial off-block zeros. The remaining formal work is defining the actual row/column sector index sets and instantiating the two determinant witnesses.

### 5. Distinguished-center base for arbitrary odd d

The increment just proved has a=d long coordinates and H arms per type but does not have a distinguished shared arm. Supply a two-long-coordinate block with d arms per type and the SAME p,q. Choose bases P=(p,P_1,...,P_{d-1}) of A and Q=(q,Q_1,...,Q_{d-1}) of B, for example take the other coordinate vectors except the singleton. On a 2-dimensional long space with basis f0,f1 set:

 U arm 0: (q,f0), U arm j>0: (Q_j,f1).
 V arm 0: (p,f0), V arm i>0: (P_i,f0+f1).

For each short-axis basis cell (i,j) other than (0,0), its U and V long vectors are independent. In cell (0,0), the central w spans the entire long space. Thus this block is surjective (2d^2 rows, 2d^2+2 columns), and the two arm-0 factors agree in long coordinate and have the required p,q short factors. Append one copy of the increment from step 4, with disjoint long support. The center remains arm 0. The central variation has independent coordinates in each long block. This supplies a valid original grid local base with long dimension d+2 and group count g0=d+H. Append any t further copies, preserving the center; the actual arm map is again a direct sum after coordinate reordering.

Consequently, for all odd d>=3 and all t>=0,
 a=d+2+d*t, g=d+(t+1)*H, m=d*g,
 the original Grid.LocalSpan at a distinguished cell exists, and Grid.spans_of_cell gives Spans(a,m,m,g*g). Identify the U and V arm lists independently with Fin g, mapping the shared center to 0 in both; only their center factors must agree. This is precisely the bridge of OriginalGridArmSum.lean.in, not a different grid definition.

The arithmetic is exact: a+2*d*g-2=a*d*d, so a*m*m/(a+2*m-2)=g*g. The usual dimension-count lower bound and the tangent upper bound therefore coincide. The result is a mathematical proof of an infinite family with **arbitrarily large d**, not a finite search result. Conversion to the original bounded integer witness uses the existing CriticalReduction.bounded_of_witness, once the above is formalized in Lean.

### 6. One exact critical square seed for each a>=5

If a-2 is divisible by 4, then a=6+4t and the previously documented d=2 base/16x16 increment gives m=10+6t, g=5+3t. Otherwise a-2>=3 has an odd prime divisor d (remove its possible single factor of 2). Then a=d+2+d*t for some t>=0, and step 5 applies. So in ordinary mathematics every first-axis dimension a>=5 has at least one square format m>=a at which the dimension-count ceiling is attained. This is a quantified existence of one width per a, NOT a proof of every width for each a.

The arithmetic split was already implemented in PrimeGridCoverage.lean. The new argument discharges its odd-prime geometric premise in ordinary mathematics, without having to enumerate primes. Full Lean formalization of this premise remains outstanding; the d=2 increment formalization also has not been re-verified in new CI.

## Exact computational audit in this run

The checker verify_uniform_odd_grid_arms.mjs reconstructs actual coefficient formulas. PairThree 12x12 has rank 12 in GF(2), with all 144 right-inverse products checked; independent SymPy integer determinant +1 and signed inverse. For d=3,5,7,9,11,13,15,17, the explicit cross witness attains rank 15,45,91,153,231,325,435,561 respectively over GF(2). Independently, the deterministic same-parameter GF(1009) specializations achieve these cross ranks AND full rank 4d in ALL h^2 pair-pair cells (1,4,9,16,25,36,49,64 cells). This confirms the actual coefficient/support model numerically but is not the proof for arbitrary d; steps 1–5 are the universal argument.

## Formal obligations and status

- UniformOddPairThree.lean: integer right inverse and complex surjectivity candidate, not yet kernel verified.
- UniformOddGridGradedGlue.lean.in: exact upstream private simultaneous/graded gluing candidate, not yet kernel verified.
- UniformOddCrossCoordinate.lean: explicit constructive cross-sector coordinate solution for arbitrary index type H. The shared central variation fills the missing X, Y and Z rows, and the residuals specify every other arm variable. This is a Lean candidate, not yet kernel accepted.
- Need the general pair-pair block-sum, cross coordinate reindexing into the actual ArmSpan polynomial factor matrix/sector indexing, and center-base direct sum formalized. Must not claim the whole theorem is Lean accepted before checking them.
- Need to integrate d=2 and odd d into actual original bounded witnesses and validate CI with only propext, Classical.choice, Quot.sound.
- Still no general growth for every m and no general strict rectangles. In particular seven-slice outstanding finite seeds and exact border, and all other width ranges, are not closed by one seed per first axis.
- No official submission or solved flag. Keep the full conjecture as the completion criterion.
