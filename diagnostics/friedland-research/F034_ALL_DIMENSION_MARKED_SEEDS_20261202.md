# F-034 (manual) — All-dimensional C/X marked seeds by integral flow
2026-12-02 JST. Paper-level mathematical proof with 16 literal finite small-case assignment certificates. **Original Friedland conjecture remains open. No Lean kernel acceptance.** Uses the exact F-031 definitions and its paper-level gluing proof. Does not require the prescribed F-033 determinant to be nonzero for all n.

## Perturbation lemma
For V=C^n choose marks so any n distinct labels are independent. C(n,M) has available off-diagonal cells H_ij in ann(z_i,z_j), diagonal zero. X(n,M) has all n*M cells in ann(z_i,w_j) with disjoint row and column labels. Each available cell has dimension n-2. Each selected cell (i,j) has two ports. The vertical port may target missing (l,j), testing at z_i; horizontal may target missing (i,k), testing at w_j (z_j in C). Use each port at most once and assign distinct labels to each missing cell. Set dummy factors x=e_i+eps e_l, y=f_j+eps f_k (omit a perturbation if port unused), third factor zero. The actual equation is H_ij+eps H_lj+eps H_ik+eps^2 H_lk. Evaluating at z_i or w_j kills the constant and the unwanted first-order term; divide each of these rows by eps, yielding polynomial rows. Complete the two marks to a basis, using n-2 ordinary output rows. At eps=0 the ordinary rows determine anchors, and assigned port rows independently test missing cells. Thus saturation of n-2 distinct tests per missing cell gives injection; using every port and at most n-2 tests per missing cell gives independent rows. A maximal minor at eps=0 of this transformed polynomial matrix is nonzero. Some eps!=0 works in the actual dummy map. Applies for any general-position marks.

## X(n,M), n<=M<2n
Use balanced multicycle on n row vertices, edge multiplicities w_i=floor((i+1)M/n)-floor(iM/n). Each edge is a distinct column, omit its two endpoint cells. Other cells are R=M(n-2) anchors. Row degree d_i; required vertical flow to row i is v_i=(n-1)d_i-M, total M(n-2). Each column supplies n-2 vertical units to its endpoints. For S of row vertices, let e(S),c(S) be internal/cut edges with multiplicity. Max-flow criterion v(S)<=(n-2)(e+c) is exactly n e+c<=M|S|. Nonnegative v_i follows by applying criterion to complement of singleton and total demand. Prove for each proper consecutive component of length L: e<=ceil((L-1)M/n), c<=4. Write M=n+j. For j>=3, ML-ne>=M-n+1>=4. j=0 gives deficit n and cut2. j=1 with doubled edge internal gives deficit L>=2, cut2; otherwise deficit n+L>=4. j=2 with zero/one doubled edges internal has deficit n+2L/2L respectively, >=cut. With both internal, balanced positions separated by at least floor(n/2), L>=floor(n/2)+2, deficit 2L-n>=3, cut2. Sum components; empty/full trivial. Integral flow assigns column ports, remaining row demand exactly equals M-d_i horizontal ports. Distinct labels automatically since row/column labels disjoint. Perturbation lemma proves X. For M>=2n partition columns into blocks n..2n-1. n=2 trivial.

## C(n,M), n<=M<2n
M=n: basis marks, (n-1)(n-2) zero-third dummies x_l(i)=l^i,y_l(j)=l^(nj), positive distinct l. Each basis-coordinate polynomial has at most (n-1)(n-2) distinct monomials by marked constraints; generalized Vandermonde independence forces zero. This is exact square residual, so prefix rank follows. n=2 trivial.

M>n: put N=M(M-1), D=(n-2)N. Independently construct R_+=ceil(D/n) injection and R_-=floor(D/n) independent rows. L=N-R=dM+k missing cells, 0<=k<M, d=2 or 3. For M<8 the literal 16 small cases are given below, verified with the standard-library code. For M>=8 use following uniform construction.

### Balanced missing graph
Create a cyclic word H of length 2M with k ones at each parity and prefix discrepancy range <=1 for increments k/M-H_i. If k=0 all zero. Else g=gcd(k,M), p=k/g, ell=M/g. Concatenate 2g blocks h_i=floor(((i+1)p+t)/ell)-floor((ip+t)/ell) for i=0..ell-1, with t=0 if ell odd, alternating 0,1 if ell even. Each block has p ones and end discrepancy0. Odd ell switches parity between blocks. Even ell has p odd; phase1 is cyclic shift of phase0 by odd r with rp=1 mod ell, hence switches parity counts. Total k ones per parity. Discrepancies phase0 in [0,(ell-1)/ell], phase1 in [-1/ell,(ell-2)/ell], union width1. For k<4, M>=8 implies p/ell<=3/8, p+1<ell, so both words begin zero and never have adjacent ones, including across boundaries.

Take 2M-cycle row i, col i, row i+1. Add matching between k high rows and k high cols avoiding cycle edges: k>=4 allowed min degree >=k-2>=k/2 gives Hall; k<4 no high vertices adjacent, arbitrary matching. If d=3 add full perfect matching avoiding previous edges (min degree M-3>=M/2). Now missing degree delta_v=d+H_v; L missing edges. Relabel columns using a full matching in complement (min degree M-4>=M/2) so missing cells all off-diagonal. Min-degree m/2 criterion for balanced bipartite perfect matching follows Hall directly: small left subset has >=m/2 neighbors; larger left subset must intersect neighbors of each right vertex.

### Fractional assignment and integral label capacity
Each vertex has s_v=M-1-delta_v selected anchors supplying ports; s_v>=n-2 (M=n+1 has d=2,k=0; M=n+2 degree<=3; M>=n+3 degree<=4). For R_+ set beta=n-2, mu=(2N-nL)/(2M)>=0 (mu<1/2), t_v=s_v-mu, kappa=n/2. For R_- set beta=2R/L<=n-2, t_v=s_v, kappa=1+beta/2=N/L. Since n>=4 and N even, L<=N/2 in prefix case, kappa>=2, hence beta>=kappa; same inequality for R_+. Both cases sum_v t_v=beta L, 0<=t_v<=s_v and t_v-beta delta_v/2=kappa(k/M-H_v).
Start with beta/2 contribution per edge endpoint. Redistribute on cycle: tail contribution beta/2+x_i, head beta/2-x_i. Need x_i-x_(i-1)=kappa(k/M-H_v). Cumulative sum closes and its range <=kappa<=beta; shift by constant so every x_i lies in [-beta/2,beta/2]. Thus all endpoint contributions b_(v,e)>=0, edge totals beta, vertex totals t_v. Split each contribution uniformly among s_v anchor ports. Port use <=1. A missing-edge/test-label pair has at most two candidate ports, and their total fractional contribution <=beta/min(s_i,s_j)<=1. The exact network source->ports(cap1)->(edge,label)->missing edge(pair cap1)->sink(edge cap n-2) therefore admits fractional flow saturating all missing edges (R_+) or all ports (R_-). Integrality gives literal assignments without duplicate test labels, proving ranks by perturbation lemma.

If R_+!=R_-, take ordered R_+ products. Injection for whole list and independent rows for prefix R_- are nonempty rank-open polynomial conditions in common affine factor space (pad prefix witness); their intersection is nonempty. This gives precisely C(n,M) including F-031 prefix. We do not claim prescribed F-033 factors or eps=1 work.

## Small-case literal certificates
For each (n,M,u), R= floor(((n-2)*M*(M-1)+(n-1 if u else 0))/n), L=M*(M-1)-R, d,k=divmod(L,M). Missing cells are (i,i+j mod M), j=1..d, plus (i,i+d+1 mod M) if floor((i+1)k/M)>floor(ik/M). Selected cells are other off-diagonal cells in lexicographic order. Two chars per selected cell: vertical target row and horizontal target column, '-' means unused.
```
3 4 1 11223300
3 4 0 11223300
3 5 1 2211423-344411
3 5 0 221122344010
4 5 1 11213222334344040010
4 5 0 11213222334344040010
4 6 1 221241323234533454540050151010
4 6 0 221241323234533454540050151010
4 7 1 212241433232536334455464560505661016001120
4 7 0 212241433232536334455464560505661016001120
5 6 1 112131422232435333445404550515001020
5 6 0 112131422232435333445404550515001020
5 7 1 12-13241-232334264-334545606666565061-66602630213240
5 7 0 22324151422222434563554565644405661560001026202030
6 7 1 11213141522232425363334354640444556505156606162600102030
6 7 0 11213141522232425363334354640444556505156606162600102030
```
For upper cases every missing cell gets n-2 distinct tests; lower cases every port used, each missing cell <=n-2 distinct tests. This is finite exact combinatorial evidence, not a sample extrapolation. These 16 are the entire range 3<=n<M<min(2n,8), for both u.

## Consequence
All seed premises of F031_MARKED_SEED_REDUCTION_20261202.md are now proved. Its existing paper gluing gives exact max local tangent rank min(nab,nR+m(a+b-2)) for every n>=2,m>=n,a,b>=m,R>=m with m nonzero marked third factors, other third factors zero. We inspected F031: partition m=Kn+j, use C/X to kill marked core except w=D_C mod n central residue, reduce external arms to coordinate subspaces ann(j reserved marks), then balanced supports and genuine Vandermonde dummy products finish central/arm residue. No remaining finite-seed restriction on n.

Global sufficient condition: let r=ceil(abc/(a+b+c-2)), d=ab-r,s=a+b-2. If c=sum n_i, n_i>=2, m_i=max(n_i,ceil(n_i*d/s))<=a, sum m_i<=r, disjoint marked blocks and common nonempty rank-open intersections give original full tangent span. Applies under permutations. For n>=3, a>=n+1,b>=a,n|(a+b-2), c=(n-1)b-a+2,r=ac/n, use c/n blocks each with a marks. Gives every n, not only n<=10.

**Not full original conjecture:** (7,8,9), r23, split width9 or7 has max block width2 and odd total; split width8 requires four width2 blocks each ceil(80/14)=6 marks, total24>23. This disproves universality of the disjoint-block sufficient criterion, not Friedland. Shared/overlapping marks or another global mechanism needed. All Lean integration and other original reduction leaves outstanding.

## Actual evidence
Local archive FRIEDLAND_F034_PROOF_AUDIT.zip SHA256 8d7eb214f0464da14808f212430808d9f6ad9e6dfe38d81839ca43d02dbadba6: full proof, construct script, actual logs, 16 literal certificate JSON and standalone stdlib verifier. Executed 205 exact flow assignments n3..12, 46 actual dummy evaluation matrices in exact restricted dual basis GF1009 n3..6; all correct (some eps=1 singular, tried other eps). Standard-library literal verifier reported ALL_16_LITERAL_SMALL_CORE_FLOW_CERTIFICATES_VERIFIED. No Lean binary; no official PR modified. F033 exact particular det remains unproved but no longer needed for C(n,n+1) existence.
