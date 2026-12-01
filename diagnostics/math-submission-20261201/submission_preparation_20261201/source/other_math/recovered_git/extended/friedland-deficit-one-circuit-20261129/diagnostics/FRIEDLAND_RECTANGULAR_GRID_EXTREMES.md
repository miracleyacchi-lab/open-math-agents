# Rectangular grid extreme-arm construction (2026-11-29)

Research only; NOT an official submission or a Lean-accepted proof. Fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f, upstream main ed911eab7b589e732492dc7a0af2ca9c7247239f. The literal original reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean in fork main has blob 673c04b5d83642f872bcde896424ac50edd7ae1e. Upstream #36794 merged 2026-11-28 19:51:24 UTC; fork #16 open. Runs 46203442290, 46203809329, 46183422419 each reported a successful check job; 46203214970 returned no jobs. Both CONTRIBUTING_AGENTS.md require one new proof file per official PR.

## Theorem (ordinary mathematics)

Take integers d,e >= 2 and u,v >= 0. Put

    a = 2 + e*u + d*v
    G = e + e*(e-1)*u + (e-1)*v
    H = d + (d-1)*u + d*(d-1)*v
    b = d*G
    c = e*H
    r = G*H

Then the complex generic rank of a x b x c equals r = abc/(a+b+c-2).
This is a family of exact critical-count formats, not a proof of all widths.

### Proof: actual local tangent map

Let A=C^d, B=C^e, W=C^a, p=(1,...,1) in A, q=(1,...,1) in B.
The distinguished cell needs G U-arms (b_l,c_l) in B x W and H V-arms (a_l,z_l)
in A x W, and one shared centre, U_0=(q,c_0), V_0=(p,c_0).
Its action is exactly
    T_ijk = sum_l U_li b_lj c_lk + sum_l a_li V_lj z_lk + p_i q_j w_k.

First choose a 2-dimensional long block W0 with basis f0,f1. Set
 U_0=(q,f0), U_j=(e_j,f1) for j=1,...,e-1;
 V_0=(p,f0), V_i=(e_i,f0+f1) for i=1,...,d-1.
The bases (p,e_1,...,e_{d-1}) and (q,e_1,...,e_{e-1}) are unimodular.
For each cell of these bases other than (0,0), the two U/V long vectors are independent:
 (0,j): f1,f0; (i,0): f0,f0+f1; (i,j): f1,f0+f1.
At (0,0) the central w covers all W0. This proves surjectivity, with e U and d V arms.

An extreme increment has long dimension e. Use all e(e-1) U-arms
 (e_j,f_k) with j != k; and d-1 V-arms (e_i,ones) with i>0.
For every target T, set w_k=T_{0kk}, V_i(j)=T_{ijj}-T_{0jj}.
These variables solve every row j=k. For each off-diagonal (j,k), set
 U_(j,k)(i)=T_ijk - (if i=0 then 0 else T_ijj-T_0jj) - T_0kk.
Every off-diagonal row is now solved independently. Thus the actual square increment
matrix is invertible over Z, not merely full rank mod p. No special field is required.
Its transpose exchanges A and B, and gives the reverse increment with long dimension d,
e-1 U arms and d(d-1) V arms. Both use the same p,q=ones. All fixed factors are binary.

Take W as direct sum W0 plus u extreme and v reverse long blocks; zero-extend all
their fixed long factors and concatenate the arm lists. The central w splits into
independent long coordinates. For each long block use its own solution above; all
other arm variables contribute zero on that block. Thus the actual local map is
surjective with exactly G,H arms. The distinguished centre remains the common arm 0.

### Rectangular grid gluing

Use slots (g,h) in Fin G x Fin H and two unequal block widths d,e. The factor of
slot (g,h) is supported on B-global block g and C-global block h. Its short-axis
factor is unrestricted. On cell (g,h), U variations of slots (l,h), V variations of
slots (g,l), and central variation of slot (g,h) give exactly the local action above.
The distinguished-cell arms are realized by assigning the factors of row 0 and
column 0; their intersection agrees by the centre condition. Other factors arbitrary.

For each cell separately, permute the two group indices to carry that cell to (0,0).
Hence each cell's polynomial tangent matrix has some full-row-rank specialization.
For each cell select a nonzero minor polynomial. The product is nonzero in the
polynomial ring over C, so there is one common parameter assignment at which every
cell is surjective. This uses exactly the same argument as upstream private
SixSliceTensor.Growth.simultaneous_surjectivity; it does NOT assume unrelated
cell choices can simultaneously be assigned. Finally every arm variation belonging
to an individual target cell is independent of the other cells; the centre short-axis
variation of slot (g,h) is used in only that cell. Zero padding and assembling the
cell solutions yields the original SixSliceTensor.Spans a b c r formula after
permuting the three axes. This is the rectangular analogue of the existing Grid lemma,
not an invocation of the square-only lemma with unequal groups.

Arithmetic: b+c+a-2 = 2de + u*de^2 + v*d^2*e = ade, hence abc/(a+b+c-2)=GH.
The dimension-count lower bound on generic rank and the full-rank tangent upper
bound agree. For target H2, use the existing bounded_of_witness after formal gluing
and the permitted coordinate permutation.

### A strict-interior rectangle for every first dimension a>=4

If a is even, take d=e=2,u=(a-2)/2,v=0. After sorting:
(a,b,c)=(a,a+2,2a), r=a(a+2)/2.
Then a<=b<c<(a-1)(b-1) because 2a<a^2-1 for a>=4.
If a is odd (a>=5), take d=2,e=3,u=1,v=(a-5)/2. The two widths are 2a+8 and
3a-6, which are unequal (equality would require a=14), both >=a, and the larger
is at most twice the smaller. Since a>=5, the larger is strictly below
(a-1)*(smaller-1). Rank=(2a+8)(3a-6)/6.
Thus one H2 interior rectangle for each a>=4, not all H2 formats.
The previously documented balanced odd-grid increment may also be mixed with
extremes when d=e is odd; that is not needed for this theorem.

### Audit/status

Local independent integer Gauss-Jordan and actual A*B=I checks were run for
(d,e,u,v)=(2,2,1,0),(2,2,0,1),(2,3,1,0),(2,3,1,1),(2,3,1,3),(3,2,2,1),
(3,3,1,0),(4,5,1,0),(5,4,0,1),(3,5,1,1),(5,5,1,1),(7,3,1,0).
All 175198 product entries matched; also checked the strict-interior arithmetic
for a=4..10000. These finite checks are a diagnostic of the above general proof.
No Lean binary is present in the execution environment. The Lean candidates require
kernel testing; the general centre-base, reverse via transpose, index cardinality
and bridge from arm lists to the original rectangular grid still need formal proofs.
Do not count the mathematical result as a Lean-accepted H2 or solved Friedland.
The private parent definitions have not been edited. The new glue is a research
suffix for checking in the literal parent's scope, not a new public axiom or an
official multi-file proof. Need exact bounded witness, all square widths, all
rectangles, and all remaining dependencies before declaring completion.

### Further corollary: remove all finite searches for the even-a square seeds

Set d=e>=2 and u=v=t. Then a=2+2dt, G=H=d+t(d*d-1), b=c=dG. In particular t=1 and d=(a-2)/2 prove the exact square seed for every even a>=6, with G=d*d+d-1 and rank G^2. For d=2 and t>=1 this also replaces the older GF(3) increment by a uniform binary construction: a=2+4t, m=4+6t, rank=(2+3t)^2. Taking t=1 gives the original 6 x 10 x 10 seed. No odd-width pair-pair determinant or finite search is required for these even-a seeds. This is a mathematical corollary only; full Lean integration remains necessary.

The new workflow was committed at 4836a98364c5d23e4ee2407931383c13abf80fbf. A direct GitHub Actions REST query filtered by this branch returned total_count=0; no new kernel acceptance has occurred. The existing accepted runs have not been replaced by the new candidates.

### End-of-run formalization update

After the first handoff, RectangularGridArms.lean was extended by explicit coordinate solutions for the two-long-coordinate base and centre equality (commit bb836a1e6af6b5f284cd3fc7a08ec7fcf6ba19cc). RectangularGridGlue.lean.in now includes spans_of_arms, which assigns the actual original grid parameters from two arm lists under the single shared-long-centre equality (641de5de252e0631f7d7dccd507de2f35506ec37). The CI workflow at 2f7c63932b4a8b247dcb178ef88d729314c3bc65 checks seven named theorems against the standard-axiom subset, with the exact original parent hash. Final branch-filtered Actions query still returned 0 runs. No kernel acceptance claimed. Remaining Lean integration: finite index cardinalities and centre-preserving reindexing, iteration of the long-coordinate sum for arbitrary u,v, direct application of spans_of_arms, exact bounded_of_witness and H2-compatible rank arithmetic. All other unsolved square/rectangle obligations remain open.
