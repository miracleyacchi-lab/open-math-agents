# F-035 — Global diagonal-block perturbation and exact arbitrary-support budget

2026-12-02 JST. Mathematical proof for an infinite family and a global sufficient criterion; finite exact verification. **Not a complete Friedland proof; no Lean kernel acceptance.** Independent of the unformalized F031/F034 local lemmas. No claim of novelty against prior literature.

## Global theorem

For integers k>=2, A,B>=1, put a=kA, b=kB, r=kAB. For every positive c satisfying c<=A+B+floor((A+B-2)/(k-1)), the genuine r-point tangent map over C is surjective for some factors. Hence generic rank <=r. When k-1 divides A+B-2 and c=(k(A+B)-2)/(k-1), a+b+c-2=kc, so dimension count gives generic rank exactly r.

Proof: use basis vectors e_(g,i), f_(g,j) for g in Z/kZ, i=1..A, j=1..B. Choose r fixed Vandermonde vectors z_(g,i,j) from distinct rational nodes. Set

    x_(g,i,j)(eps)=e_(g,i)+eps sum_(h!=g) P_(g,i,j,h) e_(h,i)
    y_(g,i,j)(eps)=f_(g,j)+eps sum_(h!=g) Q_(g,i,j,h) f_(h,j).

Assume nonsurjectivity over C(eps). Take a nonzero polynomial trilinear annihilator H(eps), clearing denominators and removing its common eps power so H0=H(0) is nonzero. The three genuine annihilator conditions are H(x_t,y_t,-)=0, H(x_t,-,z_t)=0, H(-,y_t,z_t)=0. At eps=0 all diagonal group cells vanish. A cross-cell functional L_(g,h,i,j)=H0(e_(g,i),f_(h,j),-) annihilates the B vectors z_(g,i,j') and the A vectors z_(h,i',j). The labels are disjoint. If c<=A+B, these already force L=0. Otherwise put w=c-A-B>0; L belongs to a w-dimensional annihilator and (k-1)w<=A+B-2.

For t=(h,i,j'), s=(h,i,j), j'!=j, subtract the third-direction condition H(x_s,y_s,z_t)=0 from the second-factor condition H(x_t,y_s,z_t)=0, divide by eps, specialize at zero:

    sum_(g!=h) (P_(h,i,j',g)-P_(h,i,j,g)) L_(g,h,i,j)(z_t)=0.

For t=(g,i',j), s=(g,i,j), i'!=i, subtract H(x_s,y_s,z_t)=0 from H(x_s,y_t,z_t)=0, divide by eps, specialize:

    sum_(h!=g) (Q_(g,i',j,h)-Q_(g,i,j,h)) L_(g,h,i,j)(z_t)=0.

At fixed (i,j), choose integers u_d in [0,w] for d=1..k-1, with U=sum u_d between max(0,(k-1)w-(A-1)) and min(B-1,(k-1)w). The inequality on w gives a nonempty integer interval; distribute U among k-1 capacities w. For each column group h, assign u_d of its B-1 distinct j' labels to row group g=h+d. For each row group g assign w-u_d of its A-1 distinct i' labels to column group h=g-d. Set P_(h,i,j,*) and Q_(g,i,j,*) to zero; for the assigned j',i' set their P,Q vectors to the corresponding target unit vector; unassigned sources are zero. All extra w third-vector labels for each L are distinct and disjoint from its original A+B labels. Consequently every L vanishes at that position by Vandermonde independence.

For each (i,j) this is a specialization of the SAME global variables P,Q. Fix bases of the w-dimensional annihilators. Each position has a nonzero maximal-minor polynomial in these variables. Their product is nonzero; choose common P,Q over Q (an infinite field). All positions then injective. Since H0 would vanish everywhere, contradiction. Thus the original global Jacobian is surjective over C(eps) and at some nonzero rational eps. This proves the theorem without any additional local existence conjecture, any independent choice of incompatible global factors, or any added points. The original bounded-grid conversion can be applied separately; no formal verification performed.

## Escape from F034's disjoint-block criterion

For k=3, A=B=m>=2, equality gives grank_C(3m-1,3m,3m)=3m^2. For odd m>=3 the former F034 split criterion fails on every axis. The perfect count forces equality in every block's mark budget. On axis 3m-1, gcd(3m^2,3m-1)=1 implies each width divisible by 3m-1, hence the sole block would need 3m^2 marks, more than the other axis 3m. On either 3m axis, mark count must equal m times width, and the remaining smaller dimension 3m-1 bounds width by 2. Width>=2 therefore forces only pairs, impossible for odd 3m. This is an escape from our earlier sufficient method, not a novelty claim about mathematical literature.

## Arbitrary support and the exact global budget

Let S be r distinct grid cells (i,j) with degree counts d_i,e_j. At eps=0 use (e_i,f_j,z_t), distinct Vandermonde vectors. With arbitrary perturbations x_t=e_i+eps p_t, y_t=f_j+eps q_t, the residual L_ij on each missing cell vanishes on all incident row/column labels, with dimension max(0,c-d_i-e_j). The total residual dimension is D=sum_missing max(0,c-d_i-e_j). For ordered distinct s=(i,j), t=(i,j') in S, the genuine first-order equation from the same subtraction is

    sum_(l:(l,j) missing) (p_t[l]-p_s[l]) L_(l,j)(z_t)=0.

For ordered distinct s=(i,j),t=(i',j) it is

    sum_(h:(i,h) missing) (q_t[h]-q_s[h]) L_(i,h)(z_t)=0.

These E=sum_i d_i(d_i-1)+sum_j e_j(e_j-1) equations, if injective on the residual D-dimensional space, imply full original tangent rank by the polynomial-leading-coefficient argument. Sufficient, not necessary: higher-order perturbations could succeed despite first-order failure.

An exact identity is E-D=r(a+b+c-2)-abc-sum_missing max(0,d_i+e_j-c), obtained from sum_missing(d_i+e_j)=(a+b)r-sum d_i^2-sum e_j^2. For every ordered 3<=a<=b<=c with c>=10 and expected r=ceil(abc/(a+b+c-2)), there exists a support with no overcoverage. Give each row floor(r/a) or ceil(r/a) cells, using consecutive cyclic columns, continuing the column counter between rows. No duplicates since r<=ab; column counts balanced as well. Put s=a+b+c-2. Then

    d_i+e_j <=ceil(r/a)+ceil(r/b)
              <c(a+b)/s +1/a+1/b+2
              <=c(a+b)/s+8/3<c,

since c(c-2)/s>=c(c-2)/(3c-2)>8/3 for c>=10, equivalently 3c(c-10)+16>0. Hence E-D equals the ordinary nonnegative dimension-count slack. This does NOT prove injectivity because the coefficient differences are coupled across all equations.

## Executed verification

Local archive FRIEDLAND_F035_GLOBAL_PERTURBATION.zip SHA256 d888cc3600f22dc9386cc3967e61701d6271516a2622f94fe54eb3f768372ba1. Six files, ZIP CRC and manifest hash verification completed. Full local proof SHA256 1ec212543da0f5ae77878668baf5abcbc86ec02813301b1706defbd02f580c97.
* friedland_global_diagonal_perturbation.py (SHA256 aa3e43422f474bda22ad64e39052dab50c38b250f60e7ce448b7f6ed9a8dc34d), actual log SHA256 e7d0ede4ce431e3895752c39f93416a0f1b1db753ba34221f56b0b1b09b37f1a. Eight distinct full original Jacobians over GF1009 all full at expected rank, 2 cross-checks over GF1013, seven larger parameter choices of every first-order position. Examples (4,4,6) rank96, (9,9,8) rank648, (8,12,6) rank576, (5,25,7) rank875. The last is an upper-bound/known-rank example outside the ordered critical range, not a newly solved interior problem. Deterministically seeded coefficients are finite checks, not the proof.
* friedland_global_support_probe.py (SHA256 b2d40833d5126bd9e832979e63d772240d34022c81c0554ac8ad85b1a24e2a89), actual log SHA256 0b36b511e4f8995c6ec95b99302a210f8bd7588ec24d089e474db57c304c2006. GF1009 first-order map: 11/15 full. Direct original full Jacobians (6,6,6) r14 rank216, (7,8,9) r23 rank504, (8,9,10) r29 rank720. Tested failures (3,3,3), (3,5,5) (known exceptions), (5,15,35) D545/E570, tested maximum rank495, (6,18,49) D1071/E1104, tested maximum rank1026. The latter two are not proved intrinsic defects of the method, and no counterexample to Friedland is claimed. Exact budget verified in each case. Both scripts run together in one directory with numpy/numba; archive contains logs. No local lean executable. No official PR altered.

## Remaining
The direct proof is an unrestricted-parameter but restricted-format theorem, not the whole conjecture. Need a global rank proof at expected r for arbitrary shapes not satisfying the theorem's divisibility/balance, particularly near-unbalanced examples. An equation count or repeated successes are not sufficient. Need to settle the global coefficient dependencies, or a different full-format mechanism, and formally verify the original theorem. Preserve failed specializations and prioritize global scope rather than another local-seed enumeration.

Reference: Friedland (2012), arXiv:0805.3777, Conjecture 5.1; shared ledger section16 and F034 for the earlier constrained criterion.
