# F-037-global — All-support obstruction and exact global width-growth families

2026-12-02 JST. M (mathematical arguments) + C (exact finite witnesses), Lean P, original conjecture O. Independent of F031/F034 local maximum-rank assertions. No claim of literature novelty.

## 1. All-support obstruction to the specified F035 first-order system

For r distinct occupied cells S of a by b, write row and column degrees d_i,e_j. Each missing-cell dual covector H_ij annihilates the occupied third-factor labels incident to its row/col, so has dimension at least max(0,c-d_i-e_j). The specified F035 equations from ordered same-row pairs act on missing covectors in the target column; same-column pairs act on the target row. Restrict H to missing cells in columns J. Residual dimension D_J is at least sum_J[(a-e_j)(c-e_j)-r+sum_(i occupied in j)d_i]. At most P_J=sum_J sum_(i occupied in j)(d_i-1) same-row equations and Q=sum_all_j e_j(e_j-1) same-column equations can act. Subtracting and maximizing over J proves

    dim ker(F035 residual equations) >= max(0,sum_j G(e_j)),
    G(e)=max(0,(a-e)(c-e-1)-(r-a))-e(e-1)
        =max(ac-r-(a+c-2)e,-e(e-1)).

Valid for every support, all perturbation coefficients, even nongeneral third vectors. This is an obstruction to the *specified* first-order sufficient criterion, not to generic rank or all conceivable higher-order deformations.

If 3<=a<=c and c<=r<=2c-a, set F(e)=(a-e)(c-e-1)-(r-a). It decreases on [0,a-1]; F(a-2)=2c-r-a+2>=2, F(a-1)=c-r<=0,F(a)=a-r<=0. Thus G is affine for 0<=e<=a-2, with G(a-1)=-(a-1)(a-2), G(a)=-a(a-1). The penultimate discrete slope is at least the affine slope (G is max of two expressions) and at most the final slope since G(a-2)-2G(a-1)+G(a)=2c-r-a>=0. Therefore G is discretely convex; the sum with fixed sum_j e_j=r is minimized by degrees floor(r/b),ceil(r/b), by the elementary balancing step for any two degrees differing by >=2.

Consequences: (5,15,35;r50) has ten balanced degrees 3 and five degrees 4; G(3)=11,G(4)=-12, so every support in this orientation has kernel >=50. (6,18,49;r75) has fifteen degrees 4, three degrees 5; G(4)=7,G(5)=-20, so every support has kernel >=45. More generally:
* (5,3t,6t+5;r10t), t>=3: bound 4t^2-10t. At c=6t+6,t>=2: 4t^2-6t.
* (6,18+66k,49+150k;r75+275k), k>=0: bound (3+11k)(15+125k). At c=50+150k: (3+11k)(25+125k).
All are intrinsic to F035's equations in the short-two-axis orientation.

Additional flow bound: for each occupied t=(u,v), consider missing edges outside row u and col v; an endpoint is available as an equation vertex precisely if its cross cell with t is occupied. For fixed t, the coefficients are freely specializable independently by setting p_t,q_t=0 and using distinct p_s[l],q_s[j] for each equation. Thus generic rank is the maximum matching of missing edges to available endpoints. The component rank formula is min(E,P), E edges/P available vertices: root a spanning tree at an unavailable vertex if one exists, otherwise use the tree or a spanning unicyclic graph. In the entire residual system, flow from a cell (capacity its residual dimension w_ij) to (cell,t) (capacity 1) to its available equation vertices at t (each capacity 1) to sink bounds rank above by Cauchy-Binet through the scalar evaluation coordinates. This is not an asserted equality/sufficiency theorem. Finite sampled flow bounds for (5,15,35) were 475/545 and 495/545; for (6,18,49), 1026/1071. These agree numerically with old observed ranks. The all-support inequality does not rely on these samples.

## 2. Exact extension theorem

Consider an a*b*n local tangent problem with r points. m marked points have nonzero third vector z_s, first vector x_s, and middle factor y_s=f_s (distinct coordinate vectors, m<=b). All r-m other points have third factor 0 (dummy). For a dual tensor let H_j in (C^a tensor C^n)^* be its middle coordinate. Marked derivatives in the middle factor impose H_j(x_s,z_s)=0 for every j,s. Put U={H:H(x_s,z_s)=0 for all s}, and N_s={H in U:H(x_s,-)=H(-,z_s)=0}. The marked-only annihilator is exactly direct sum N_1,...,N_m,U^(b-m). A dummy (x_l,y_l,0) contributes the vector equation sum_j y_l[j] H_j(x_l,-)=0.

Suppose an actual base (a,b0,n;r0,m) has full tangent with fixed marked pairs, and q dummy products on p new middle coordinates give an injective evaluation map U^p -> (C^n*)^q. Then for EVERY l>=0, (a,b0+p*l,n;r0+q*l,m) has full tangent with those same marked pairs. Pad old middle factors by zeros, add q dummies supported on the new coordinates. Old dual columns vanish by the base witness; new columns belong to U^p and vanish by the increment. Repeat. Same argument works mod a prime, then lift full-rank integer minors to C. This is an exact induction, not finite extrapolation.

Executed over GF(1009), all attempt 1, same marked factors for each base and increment:
(a,n,m,b0,r0;p,q)=(5,6,20,30,40;6,10): reduced 120x120 and 60x60 full, full original base 900x1640 rank900, direct external equations 180x180 rank180.
(5,9,30,36,50;6,10): reduced 180x180 and 90x90 full, full base 1620x2500 rank1620, direct growth 270x270 rank270.
(6,6,25,50,75;6,11): reduced 300x300 and 66x66 full, full base 1800x4650 rank1800, direct growth 216x216 rank216.
All six reduced ranks passed again over GF(1013) with the SAME literal integer coefficients.

## 3. Global conclusions

Partition the ORIGINAL middle axis into widths n_i; assign disjoint marked sets of m_i labels, sum m_i=r. For each block require marked problem (a,c,n_i;r,m_i) above, with common first/long-axis factors, third vectors supported in their own blocks. Every local full-rank minor gives a nonzero polynomial in this common factor parameter space, hence all are simultaneously nonzero over C by their product. The first/long-axis variation of each point lives in only its assigned block; third-direction variations independently address each block. Thus local surjectivity yields the full original tangent, not merely disconnected local certificates.

Family A: grank_C(5,3t,6t+6)=10t for ALL t>=2.
For even t>=4: t/2 blocks of width6, 20 marks each, first base with t-4 increments. For odd t>=5: one width9 block, 30 marks (second base with t-5 increments), and (t-3)/2 width6 blocks, 20 marks each (first base with t-4 increments). Sum widths=3t, sum marks=10t. Entire tensor tangent full. t=2,3 direct original witnesses over GF1009: (5,6,18;r20) 540x580 rank540, (5,9,24;r30) 1080x1140 rank1080; both attempt1. Dimension lower bound exact because denominator=9(t+1), abc=90t(t+1). Ordered critical bound holds for all t>=2.

Family B: grank_C(6,18+66k,50+150k)=75+275k for ALL k>=0.
Use 3+11k width6 blocks, 25 marks each, third base with 25k increments, so the local width is 50+150k, r=75+275k and sum marks exactly r. Denominator=72(1+3k), r=(25/6)b,c=50(1+3k); r*denominator=abc. Ordered critical bound holds.

At any perfect endpoint c0 with r(a+b+c0-2)=ab*c0, let D0=a+b+c0-2, d=ab-r. Project the full tangent to c=c0-delta. The expected rank remains r iff (d+1)delta<D0. Thus all equal-rank plateau widths follow. In A: delta<=floor((9t+8)/(5t+1)); in B: delta<=floor((71+216k)/(34+121k)), with ordered dimensions retained. In particular both former failure examples (5,15,35;r50) and (6,18,49;r75) are mathematically proved by a different construction.

## 4. Actual reproducibility, caveats

Local package FRIEDLAND_F037_GLOBAL_PROOF.zip SHA256 5b1b1840a0a5586a185a6f034456539dd836833cbe612b21f84f9aa4682c58fe (8 files incl. manifest, CRC and all manifest hashes checked). Full original local proof FRIEDLAND_F037_GLOBAL_OBSTRUCTION_AND_GROWTH.md SHA256 61bd7859ff9fd8863d32886f2102646cf477c433e7e24a6689383b1a27ced104. Literal extension certificate JSON SHA256 6c9cf7f074e8c45d0f9c7a253ee6dbd58069eac553772f2b090c928f622943ce; small certificate JSON f3f3d99dfd9f4e4869c051695ce375209c9ce0c7f829fcee083590c17f6f9747. Commands (NumPy+Numba): python friedland_f037_extension.py --full, python friedland_f037_small_and_independent.py. Actual logs f7f367159bff868c19bc56f5357e5f9dc6339f0bee3f7a02908efb31aa233b6a and 50f50c6795b9c8f027a683f83073392a620c0f4effd1d9d044194e208a81f354. All literal base/increment coordinates and logs in package.

No Lean/lake run, no official PR modified. Two full infinite families (and plateau widths) proved, not arbitrary a,b,c. The extension theorem can address other rational ratios if compatible finite seeds are proved; universal seed existence and arbitrary rank rounding are not proved. Do not confuse the all-support F035 obstruction with a counterexample to the conjecture. Reference: Friedland arXiv:0805.3777; original FormalConjectures isGenericRank_of_le_critical.
