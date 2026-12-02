# F-036-global — Complement-rectangle perturbation, nonuniform balanced holes

2026-12-02 JST. M (paper-level global theorems), C (exact finite audits), Lean P, original conjecture O. Independent of F031/F034's local lemmas. No literature-novelty claim. The preceding manual F035 global diagonal theorem is extended to dense supports and unequal sizes.

## 1. General disjoint-hole theorem

Let k>=2, A_g,B_g>=2. Partition row labels I_g and column labels J_g, of sizes A_g,B_g. Put a=sum A_g,b=sum B_g, S=complement of union I_g x J_g, r=|S|=ab-sum A_g B_g. Choose distinct integer lambda_t for t in S and z_t=(1,lambda_t,...,lambda_t^(c-1)). For each hole g choose maps F_g from outside rows to Z/A_g, G_g from outside columns to Z/B_g. Write U_g(i)=F_g^-1(i), V_g(j)=G_g^-1(j), d_u/e_v the occupied degrees, m_g(i,j)=|S intersect (U_g(i) x V_g(j))|. Define

    N_g(i,j)=a+b-A_g-B_g
             +sum_(u in U_g(i))(d_u-1)+sum_(v in V_g(j))(e_v-1)
             -m_g(i,j)+m_g(i-1,j-1).

For every 1<=c<=min N_g, the original r-point complex tangent is surjective for some rational factors. Thus grank<=r, and equality if r=ceil(abc/(a+b+c-2)). The count below gives N_g<=r. Cyclic indices are local to each hole.

### Actual tangent and the two parameters

For occupied t=(u,v) choose x_t=e_u+eps p_t(delta), y_t=f_v+eps q_t(delta). Prescribe the component of p_t in I_g as lambda_t e_i with i=F_g(u) when u outside I_g, plus delta U_t^g e_(i+1) if v in J_g; if u in I_g set that component zero. Likewise q_t in J_g is lambda_t f_j with j=G_g(v) when v outside J_g, plus delta V_t^g f_(j+1) if u in I_g; zero if v in J_g. All U,V coefficients are freely chosen rational variables. These are actual common factors, not incompatible independent local assignments.

If the original tangent is nonsurjective over C(eps), take a nonzero polynomial trilinear annihilator, after clearing denominators and removing its common eps power, with leading term H0. Conditions are H(x_t,y_t,-)=H(x_t,-,z_t)=H(-,y_t,z_t)=0. At eps=0 every occupied cell vanishes; each missing covector L_ij annihilates all labels incident to its row or column. For distinct s=(u,v),t=(u,v') in the same row, subtract H(x_s,y_s,z_t)=0 from H(x_t,y_s,z_t)=0, divide by eps and specialize zero:

    sum_l (p_t[l]-p_s[l]) H0(e_l,f_v,z_t)=0.

The transposed column formula uses q_t-q_s. Since each target column/row has missing cells in exactly its own hole, these first-order equations affect only that hole. They are genuine consequences of the full Jacobian.

Now suppose these first-order equations have nonzero kernel over C(delta). Clear denominators, divide out common delta power, obtain nonzero leading array L^0. At delta=0 the coefficient differences isolate one cell. Each L^0_(i,j) annihilates (1) incident labels, count a+b-A_g-B_g; (2) marks in all outside rows mapped to i except the one in column j, count sum(d_u-1); (3) marks in all outside cols mapped to j except the one in row i, count sum(e_v-1). The incident set is disjoint from the other two, whose intersection has m_g(i,j) labels.

For ANY outside-outside occupied t=(u,v), put i=F_g(u),j=G_g(v). The four occupied marks s=(u,j),s'=(u,j+1),w=(i,v),w'=(i+1,v) (physical hole indices) give four first-order equations, all evaluated at z_t:

    L_ij+delta alpha L_(i+1,j)=0
    L_ij+delta beta L_(i,j+1)=0
    L_(i,j+1)+delta alpha' L_(i+1,j+1)=0
    L_(i+1,j)+delta beta' L_(i+1,j+1)=0.

Here alpha=-U_s^g/(lambda_t-lambda_s), alpha'=-U_s'^g/(lambda_t-lambda_s'), beta=-V_w^g/(lambda_t-lambda_w), beta'=-V_w'^g/(lambda_t-lambda_w'). A_g,B_g>=2 ensures the two U and the two V variables are distinct. The polynomial alpha*beta'-beta*alpha' is nonzero (two distinct monomials, after clearing denominators). Its finite product over all g,t is nonzero, so choose ONE common rational coefficient configuration. Elimination gives delta^2(alpha*beta'-beta*alpha') L_(i+1,j+1)(z_t)=0. Hence this new evaluation vanishes identically over C(delta), also at the leading coefficient. Each target cell receives exactly m_g(i-1,j-1) extra labels, distinct from the preceding sets since BOTH mapped indices differ. Thus L^0_ij vanishes on N_g(i,j) distinct labels. At c<=N_g, Vandermonde independence gives L^0=0, contradiction. Nonzero rational delta can be chosen at a maximal minor; then the epsilon-leading-coefficient argument proves original full tangent rank at some nonzero rational eps. No additional points or unproved local existence conditions. QED.

## 2. Uniform complement and perfect formats

When every group has sizes A,B and maps are the local-index identities, m_g=(k-1)(k-2) everywhere. The bound is

    a=kA, b=kB, r=k(k-1)AB, 1<=c<=(k-1)(k(A+B)-2).

At the endpoint r(a+b+c-2)=abc, giving exact generic rank. At delta=0 there are precisely (k-1)(k-2) missing dimensions per hole cell at the endpoint; the second-parameter elimination recovers every one. For A,B>=2 the endpoint is <=r. Unlike F035 diagonal density 1/k, this has density (k-1)/k.

## 3. Nonuniform sizes by balanced shifts

Let each distinct type (A,B) have multiplicity t_(A,B), and assume A_g B_g divides t_h for each pair of distinct types g,h. For a target hole of type (A,B), other copies of its own type map bijectively in both axes. For every different type (U,V), assign its copies in batches of AB to all cyclic shift pairs (alpha,beta) exactly once per batch. Map row i to i+alpha mod A and col j to j+beta mod B. Across the batch, row count per target i, column count per target j, and sum over source copies of the product of their two mapped counts are constant. Indeed the shifts run independently, giving totals t_h U/A, t_h V/B, t_h UV/(AB). Thus all weighted degree sums and m_g(i,j) are constant: m_g counts all mapped outside pairs minus pairs in the same source hole. Algebra yields

    N_g=2+(r-a)/A_g+(r-b)/B_g.

This is an integer by the balanced count. Theorem 1 gives full tangent for c<=min_g N_g. The same hole budget is NECESSARY for the disjoint-hole FIRST-ORDER method: E_g=B_g*[r-A_g(b-B_g)-(a-A_g)]+A_g*[r-B_g(a-A_g)-(b-B_g)] equations against D_g=A_g B_g max(0,c-a-b+A_g+B_g). If c>N_g then E_g<D_g. The weighted identity sum_g A_g B_g N_g=r(a+b-2) shows that at a perfect format every hole's budget must agree. This necessary restriction is not a statement about higher-order terms or generic rank itself.

(a) Any A,B>=2, AB|t, t>=1, take t copies each (A,B),(B,A). Set N=t(A+B), r=N^2-2tAB, c=(t(A+B)^2/(AB)-2)(N-1). Every capacity equals c and dimension count is exact, so grank(N,N,c)=r. The width lies in [N,(N-1)^2]. Nonuniform if A!=B.

(b) For every integer t>=1 take 6t copies (2,3) and 6t+6 copies (3,2). The unsorted first axes are a=30t+18,b=30t+12. r=900t^2+828t+180, two capacities c=750t^2+665t+139 and c+1. At c the dimension-count slack is 36t+36 < a+b+c-2=750t^2+725t+167, so r is the expected ceiling. (a-1)(b-1)-c=150t^2+175t+48>0. After sorting,

    grank(30t+12,30t+18,750t^2+665t+139)=900t^2+828t+180.

gcd(a,b)=6 but ab/(ab-r)>6, so no uniform complement construction on these first two axes can have this r; the diagonal construction there also cannot attain r>ab/2. No assertion that all alternative prior methods fail, or that these families were previously unknown in literature.

## 4. Executed finite audits and limitations

Local archive FRIEDLAND_F036_GLOBAL_AUDIT.zip SHA256 a1da1282985db1d8f8f357e43ae093c226d0266bd9cd0fd079ab434813ab99ab. 10 files including SHA256SUMS, CRC and manifest verification succeeded. Full local proof FRIEDLAND_F036_GLOBAL_THEOREMS.md SHA256 539f6e4b81c2e52102a4b8cf8ed141d09aaa77f98f9a1d808e26e42a85d129d9. Commands (NumPy 2.3.5, Numba 0.65.1):
- python friedland_F036_complement_global.py: 10 residual tests (8 distinct formats, 2 field repeats GF1013), exact label counts, coefficient nonvanishing and ranks; original full Jacobians GF1009 at 4x4x6 rank96, 6x6x20 rank720, 6x9x26 rank1404, 8x8x42 rank2688. Delta=eps=1 in these four. Larger residual-only through 12x12x110. Independent reverse-pivot RREF checked residual size<=300. Some larger cases needed second/third coefficient choice.
- python friedland_F036_nonuniform_holes.py: 12x12x77 r112, two (2,4) and two (4,2) holes with paired cyclic shifts; all four exact 472x472 residual maps full over GF1009, independently verified reverse-order RREF. Not a direct 11088-row full Jacobian check. Explicit maps and integer count/ceiling verified for strict rectangular family t=1,2,3,5,10, NOT huge Jacobians.
- python friedland_F036_failed_support_audit.py: F035 problematic 5x15x35 and 6x18x49 in all three axis orientations, both curve and random third factors with correct initial incident ranks; 3 supports per setting. Best tested original-orientation ranks 495/545 and 1026/1071; all other orientations failed too. One singular initial random z rejected and regenerated. Not a proof of intrinsic failure for every support, not a counterexample to Friedland.

**Remaining:** The result needs disjoint rectangular holes and their capacity conditions; expected rank need not have such a geometry. Example a=5, all hole heights>=2 implies missing area>=2b, so r<=3b; cannot reach r50 at (5,15,35) in this orientation. Need a genuinely general overlapping-hole or other global argument. No new Lean execution or official proof submission; no original conjecture resolution. The earlier local theorem is not needed for this result.
