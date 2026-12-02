# F-038-global — Euclidean increments and explicit bases for two marked-count bands

2026-12-02 JST. M (paper-level theorem) + C (exact regression checks), Lean P, original conjecture O. No literature-novelty claim. No F031/F034 local-rank assumption.

## Optimal mixed increment

Let A=C^a,Z=C^n, m marked pairs (x_s,z_s), U={H in (A tensor Z)*: H(x_s,z_s)=0 all s}. Put d=an-m>=n, g=gcd(d,n), p=n/g, Q=d/g. On p new middle coordinates the mixed system consists of m scalar equations per coordinate and Q actual dummy evaluations of n components; its matrix is square (mp+nQ=anp).

For d>=n construct a positive integer list W of total d, with entries <=n, and Q indexed subsets of weight n, each item occurring p times. If n|d, use d/n weights n and singleton subsets. Otherwise write d=kn+s, 0<s<n. Recursively pack (n+s,s), complement every subset inside its list (weight n, incidence (n+s)/g-s/g=p), and add k-1 weights n with p singleton subsets each. Counts and total weights agree. This terminates since the second argument decreases. The number F(d,n)=k-1+F(n+s,s)=k+F(n,s) equals the sum of Euclidean algorithm quotients (the first equality is for s>0). Also F(d,n)<=d/g, by induction using k+n/g<=d/g for s>0.

If F(d,n)<=a, pad the list with zeros to a rows. More generally any such valid packing on at most a items suffices. For each row i with weight w_i, let U_i be spanned by w_i covectors (1,lambda,...,lambda^(n-1)), choosing all nodes globally distinct rational integers. Mark x=e_i paired with the coefficient vectors of T^j prod_(lambda in row i)(T-lambda), 0<=j<n-w_i. There are m marked pairs, with U exactly the row-direct-sum of U_i. Dummy l uses x_l=sum_(i in G_l)e_i and y_l=(1,l,...,l^(p-1)). Its vector equation on p unknown columns H_j in U is sum_(i in G_l) sum_j l^j H_j(e_i,-)=0. The group comprises n independent Vandermonde covectors; separate the U_i contributions. Each positive-weight row occurs at p distinct indices l, so interpolation forces all its H_j(e_i,-)=0. Zero-weight rows vanish already. Thus the genuine mixed square matrix is invertible.

If the original marked-base tangent and the mixed increment have witnesses possibly at different marked pairs, multiply a nonzero maximal-minor polynomial of the original base and the nonzero mixed determinant polynomial in their COMMON marked-pair variables and independent dummy variables. The product is nonzero, so choose simultaneous rational parameters. Each repeated increment pads the old middle factors with zeros and reuses Q dummies on p new coordinates; new dual columns lie in U and are killed, old ones vanish by the base. This is an exact induction, not extrapolation.

## Explicit bases for h=0,1

For n>=3,a>=n+1 put m=(a-1)(n-1)+1-h, B0=m+h, R0=m+ha, d=a+n-2+h. The local a*B0*n marked tangent with R0 points (m marked, ha third-factor-zero dummies) is full. The count nR0+m(a+B0-2)=anB0 is exact.

Use grid marked pairs x_ij=e_i+j e_0, z_ij=f_j+i^j f_0 for positive i<a,j<n, with distinct middle coordinate v_ij. The marked-only dual is the direct sum of the marked-column spaces N_s={H in U:H(x_s,-)=H(-,z_s)=0} and U for every extra column. Scalar equations are H_lk+kH_0k+l^k H_l0+k*l^k H00=0. For mark s=(i,j), its two variation conditions give H_i0=-jH00,H_0j=-i^j H00. Substituting row/col conditions yields (k-j)(H_0k+i^k H00)=0 and (l^j-i^j)(H_l0+jH00)=0. Thus N_s is the line of T_s with T_s00=1, T_s(0,k)=-i^k,T_s(l,0)=-j,T_s(l,k)=k*i^k+j*l^k-k*l^k. These formulas satisfy all equations directly.

h=0: add the origin mark (e0,f0) with its own middle coordinate. It forces H00=0, killing all the grid lines; its own marked dual column has first row and column zero and all interior zero by the scalar equations. No extra columns or dummies.

h=1: use grid marks only and extra middle coordinate v_*. Old dual columns equal t_s T_s. Assign mark s=(u,v) to row i(s)=1+((u-1+v) mod (a-1)). Use a dummies with first factors e_l, middle v_*+sum_(s:i(s)=l)v_s, third zero, l=0,...,a-1 (empty sum for l=0). Dummy equations give H_*(e0,-)=0 and H_*(e_i,-)=-sum_(s:i(s)=i)t_s T_s(e_i,-). Since H_* in U, evaluation at mark (i,j), using T_s(x_ij,z_ij)=0, gives sum_(s:i(s)=i)t_s j(i^j-u_s^j)=0 for j=1,...,n-1. Each row receives n-1 marks with distinct source rows u_s different from i, since a-1>=n. Their difference Vandermonde matrix is invertible (adjoin the coefficient at node i to a putative dependence of differences, yielding dependence of n distinct full Vandermonde vectors). Hence t_s=0 and H_*=0.

## Global theorem

For n>=3,a>=n+1,b>=a,n|b,h in {0,1}, let m=(a-1)(n-1)+1-h,d=an-m,r=mb/n. If c=m(a+b-2)/d is an integer, the generic complex rank of (a,b,c) is r.

For these d, F(d,n)<=a: when d=2n-1, h=0,a=n+1 and F=n+1; otherwise d>=2n. For d=kn+s with s>0 use F<=k+n<=a=(k-1)n+s+2-h (k>=2,s>=1,n>=3). If s=0 the quotient k<=a suffices. Also r(a+b+c-2)=abc and d(c-B0)=n(r-R0). Since b>=2n, c-m=m(b-n-h)/d>0 and c>=B0 by integrality. Thus c-B0 is a nonnegative multiple of p and r-R0 is the corresponding multiple of Q. The simultaneous base/increment construction gives local full tangent (a,c,n;r,m). Split original b-axis into b/n blocks of n coordinates, allocate disjoint m marked labels per block, and choose the common first/long-axis factor parameters by intersecting their nonempty maximal-minor polynomial loci. First/long-axis variations are confined to their assigned block, split-axis variations independent in each block. The original full tangent follows at exactly r terms. Dimension count gives equality.

Ordered critical range: m-d=(a-2)(n-2)-2h>=0 so c>=b; d(a-1)-2m=(a-1)(a-n+h)-2+2h>0, so d(a-1)(b-1)-m(a+b-2) positive at b=a and increasing. Example odd n>=3,a=n+1,b=nL,L>=2,h=1: c=(n-1)(n(L+1)-1)/2, r=n(n-1)L. The endpoint projects to any admissible c-delta with (ab-r+1)delta<a+b+c-2.

## Executed verification and scope

Container command python verify_F038.py, NumPy 2.3.5/Numba 0.65.1. 1425 exact packing and 4602 row-budget checks. For five (a,n) choices and h=0,1, both GF1009 and GF1013: 20 original full local base matrices, 20 original mixed square matrices, all full rank. The three F037 increment cases (a,n,m)=(5,6,20),(5,9,30),(6,6,25) passed in both fields, using explicit packings. The last uses W=(3,3,2,1,1,1) and groups (0,1), (i,2,3+j) for i=0,1 and j=0,1,2, then (i,3,4,5) for i=0,0,1,1. The 11 subsets have weight 6 and every item occurs 6 times. This replaces all three earlier searched increments by general symbolic constructions, but does not replace their bases. Full original Jacobians (5,9,18;r27) rank810 and (6,10,28;r40) rank1680, both GF1009 first deterministic random common-factor attempts.

Archive FRIEDLAND_F038_GLOBAL_PROOF.zip SHA256 0626d9250870f6a06c9a219078c2ceb825e28b045c9fcbfe06e2fa8a7f47602d (4 files, manifest + CRC verified). Full theorem SHA256 4b00fd3c007b4ed5289406de7c14a7b14e12127b0c5866dad8ca7c619670853b; code e9829dc5cce588283eccea88061fd6489b4ac255ce5302c871ff32248455f5ac; log 4a7fd08e8e2781c0ed511a5bb9f34a33ef200a0639059aa5c62393f79b39df00.

Limits: the two marked-count bands and integrality conditions do not cover all ratios or arbitrary rank rounding. F(d,n)<=a is a sufficient condition, not a necessary one. For h>=2 the naive deleted-grid base admits invisible missing-cell covectors in the row-coordinate specialization; more general bases or other global mechanisms are required. No Lean/lake execution, no official PR modified. Friedland's conjecture remains unresolved. References: Friedland arXiv:0805.3777; Abo–Ottaviani–Peterson, Induction for secant varieties of Segre varieties, Trans. AMS 361 (2009), 767–792. The proof above is our construction, not a theorem attributed to these papers.
