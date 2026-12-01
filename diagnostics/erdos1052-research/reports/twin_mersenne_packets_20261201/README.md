# Erdős 1052 — twin Mersenne leaves in pure binary cyclotomic packets
2026-12-01 JST. Research only, original H2 remains unproved. Target unchanged:
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

## 1. Provenance and exact hypotheses

Shared-ledger Contents endpoint returned HTTP 429 at start; its commit endpoint also failed. Last previously retrieved head: `8a3201b9070bbc8e295bf13d97077ed24ef1b1a5`, section 17. During this run the commit endpoint independently retrieved `2e097d213e8b7e4447bcde38f84bdfc2da48dc40` and its message confirms 22 modules, 72 distinct audited declarations, complete source partition, L2>=3, L5>=2, L>=5 and an unresolved compression estimate. The actual source files and raw logs were not freshly retrieved. The previous-chat report on revised R2 `1a2101e6...` states local checker accepted, not official acceptance; publication `078ab5cfc52c38535e9bb9a0a14c1abdbf241382` could not be read this run. Parent PR #42923 retrieval failed, so the previously confirmed merge and definitions are used, not claimed newly checked. Targeted cross-chat retrieval did not locate the twin-leaf result or the squarefree classification below. Current full-ledger novelty remains unconfirmed; do not add any declarations to the checked count. Reuse the single forced leaf lemma in packet_leaf_20261201 and the Graham path bound; no new claim for these reused facts.

Assume a,e positive and P a finite set of distinct ordinary primes (not 2,5) satisfying the exact unitary balance

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p. (E)

Restrict to odd e and a=2s with s odd (the prior odd-e parity lemma). Every ordinary prime is supplied exactly once, by a source or a successor p+1. Every ordinary child is strictly smaller than p, so complete disjoint descendant forests exist. The prime 3 is supplied by 5^e+1; thus all primes in the binary-source forest D2 are >=7 and 1 mod 3. For each d|s put Q_d=Phi_(4d)(2) and let P_d be its ordinary-root descendant forest. Set W_d=v5(Q_d)+sum_(p in P_d)v5(p+1), H_d=sum_(p in P_d)v2(p+1). The total transfer X=sum_d W_d<=e. F(S)=prod_(p in S)(p+1)/p. Each packet has F(P_d)=2^H_d 5^W_d/Q_d and F(P_d)<3/2, since 3 is outside D2 and F(P)<2.

"Pure" means W_d=0, including v5(Q_d), NOT merely zero valuations at internal vertices. Each pure packet has ordinary children with equation p+1=2^h prod(children), h>=1. Since all primes are 1 mod 3, h is odd. Leaves are Mersenne primes 2^h-1 with odd prime h>=3. The packet ordinary primes are never 3 or 5. Distinct packets have disjoint supports.

Put c=d/rad(d), alpha=2c, x=2^alpha=4^c, eps=mu(rad(d)). The cyclotomic identity gives

    R=Q_d/4^phi(d)=prod_(j|rad(d))(1+x^(-j))^mu(rad(d)/j).

The prior envelope, obtained by summing the other odd-index increments (<=1/[x(x^2-1)]), gives 1<R<x/(x-1) if eps=+1, and 1-1/x<R<1 if eps=-1. For a pure positive packet F>=1 forces H_d-2phi(d)>=1, hence F>3/2, impossible. For a pure negative packet, H_d=2phi(d), F=1/R, and

    L(x) = 1+1/x-1/[x^2(x-1)] <= F < x/(x-1). (1)

The lower bound is (1+1/x)(1-1/[x(x^2-1)]). In particular every leaf has h>alpha because F>=1+1/(2^h-1). The known first forced leaf l1=2x-1 follows: if absent, all odd h>=alpha+3; the Graham path product bound below gives F<=1/(1-1/(3x))<L(x). This is the old lemma, not counted as new.

## 2. Paper theorem: two leaves and several forced parents

For every pure negative packet with c>1, the following necessary conditions hold:

* c=2 mod 3, and both l1=2x-1 and l2=8x-1 are prime **leaves**.
* Both p1=4x-3 and p2=16x-3 are prime vertices with the corresponding leaf as their unique child.
* p2 has a unary ordinary parent, and that parent is one of 32x-7 and 128x-25 (prime). Thus p2 is not a source root or a child of a branching vertex.

These are statements about exact packet forests, not about arbitrary Mersenne numbers or the existence of an H2 solution. Proof:

Choose one child at each internal vertex; retain only the edge from this child upward to its parent. Unique supply means each vertex has at most one parent. The retained paths partition all vertices and start at the original leaves, because every internal vertex retains one child. If p is followed by q on a path, q=Mp-1, where M is 2^h times the other children. M>=2. For a branching step M>=14 since every other child is >=7. For a unary step M=2^h with h positive odd. The product of a path starting at p, including p, is <=(p+1)/(p-1) by induction: q>=2p-1 implies (q+1)/(q-1)<=p/(p-1). Consequently path products for a collection of distinct Mersenne leaves 2^h-1 are bounded by prod_h(1-2^(1-h))^-1 <=1/(1-sum_h 2^(1-h)) whenever the sum is <1.

A sharper path-tail bound holds when p=3 mod 5. A unary parent must have h=3 mod 4 (h=1 mod4 would make q divisible by 5, q>5); it remains 3 mod5 and q>=8p-1. A branching step has q>=14p-1. Define A(p)=1+1/[7(p-1)]. The entire tail product strictly above p is <=A(p), by induction on the path. For a unary step use monotonicity of (q+1)A(q)/q and the identity

    A(p) - (8p)/(8p-1)*A(8p-1)
      = 3(9p-2)/[7(p-1)(4p-1)(8p-1)] >0.

For a branching step, use the unrestricted bound from q, <=(q+1)/(q-1)<=14p/(14p-2)<A(p). This does not assume there are no branches above the current vertex.

Since c is odd, x=4 mod5. Thus l1=2 mod5. Its first unary step can only have h=1 mod4 (the other odd class gives q divisible by5). If first step is not M=2 (or absent), either the unary multiplier is >=32 or a branching multiplier >=14. The path from l1 is therefore bounded by B1(x)=7x/(7x-4), using (l1+1)/l1 and the unrestricted tail from q>=14l1-1. If first step is M=2, p1=4x-3=3 mod5, and the sharper bound gives

    U1(x) = 4x/(4x-3) * (1+1/[7(4x-4)]).

For x>=4, U1>=B1 (difference numerator 3x(14x-13)). Thus U1 bounds the path in every case.

If l2 absent then all other leaves have h>=alpha+5, and sum 2^(1-h)<=1/(12x). Hence F<=U1/(1-1/(12x))<L(x) for x>=64 (c>=3). Contradiction. Both l1,l2 must be Mersenne primes, so both exponents 2c+1 and 2c+3 are prime. For c>1, c=1 mod3 would make the first exponent composite, c=0 mod3 the second; thus c=2 mod3, c>=5, x>=1024. Also alpha+5=0 mod3 and >3, so all additional leaves have h>=alpha+7. Their path product is <=1/(1-1/(48x)).

The path from l2 is at most 4x/(4x-1) by the general bound. If p1 absent, the l1 path is bounded by B1, and F<=B1 *4x/(4x-1)/(1-1/(48x))<L(x) for x>=1024. Hence p1 forced.

If first step from l2 is not M=2 (including no step), the first parent if any is >=8l2-1 (unary odd exponent >=3 or branch >=14). Its path product is at most B2(x)=32x/(32x-5). Thus F<=U1*B2/(1-1/(48x))<L(x) for x>=1024, forcing p2. The equations p_i+1=2 l_i show each is unary and its edge is retained in every path partition.

If p2 is a source root, or is child of a branching vertex, choose a path partition in which the path from l2 ends at p2 (at the branching vertex choose another child). Then that path has product 16x/(16x-3); F<=U1*16x/(16x-3)/(1-1/(48x))<L(x) for x>=1024. Contradiction. Thus p2 has a unary ordinary parent with positive odd h. If h>=5 then its parent q>=32p2-1. The path product is bounded by 16x/(16x-3)*32p2/(32p2-2). Multiplying by U1 and the other-leaf cap again gives <L(x) for x>=1024. Hence h=1 or3, and q=32x-7 or128x-25. This proves the theorem.

The six rational inequalities just used have positive denominators on the stated domains. Their numerator polynomials, shifts x=base+y with y>=0, and all strictly positive shifted coefficients are stored in result.json. For example the second-leaf gap after clearing the denominator 7*x^2*(x-1)*(4*x-3)*(12*x-1) is

    44*x^4-315*x^3-56*x^2+259*x-21
    = 44*y^4+10949*y^3+1020808*y^2+42259715*y+655409323, y=x-64.

Thus each inequality is a universal polynomial certificate, not an inference from finite tests. The audit computes the shifts exactly; the independent verifier checks numerator identities after clearing denominators and checks the shifts. The elementary tail identity above follows directly by common-denominator algebra.

## 3. Squarefree packets: d=3 is the only possible pure one

This part combines a uniform proof and a complete, small finite certificate, **with an unbounded-prime tail**. Consider any finite pure forest (all ordinary primes >=7, 1 mod3, with unique complete child supply and W=0). For the actual cutoff prefix S=P_d intersect [1,1000], let r be its root count and F_S its product. In the path partition, at most r old-leaf paths can cross the cutoff: their last vertex in S is a root of S (unique supply). Each crossing tail begins at a prime >=1001, so its whole product <=1002/1000=501/500. All paths starting at new leaves have Mersenne exponents odd >=11. Summing their geometric increments gives sum 2^(1-h)<=1/768. Therefore

    F(P_d)<=F_S*(501/500)^r*(768/767). (2)

No upper bound on prime sizes, number of vertices, or number of leaves is needed. For an exact prefix every p<=1000 has all its children within the cutoff. Enumerate all primes <=1000 with p=1 mod3, 5 not dividing p+1; retain a root p iff its recursively computed child closures are valid and disjoint, and all children occur to multiplicity one. There are exactly 12 eligible roots: 7,13,31,61,103,127,223,433,487,823,853,991. Every possible prefix is a union of pairwise disjoint full root closures. If its full forest ratio is <T, then F_S<T. Enumerate all such root combinations, including empty, under that inequality. Exact results:

    T=5/4: 38 prefixes, maximum RHS (2)=98500608/78905125, roots [823].
    T=16/13: 34 prefixes, maximum RHS (2)=25317121135214592/20661552361328125, roots [127,223,487].

Each maximum is <T*(959/960), independently verified. Thus a pure forest cannot have F in either half-open interval [T*(959/960),T). This is a global interval exclusion; finite enumeration is only of a forced prefix. Independent algorithm scans vertices in increasing order, adds p only if all its children are currently roots, and updates the root set. Both methods give identical maxima and counts.

Now let d>1 be squarefree with mu(d)=-1, d!=3. Pure gives F=1/R with x=4. If 3 not dividing d, put T=5/4. The factor j=1 contributes T. Every remaining j>=5 is odd; their inverse terms are bounded below by 1-4^(-j) and positive terms >=1, so F/T>=1-sum_(odd j>=5)4^(-j)=959/960. Let r be the least prime dividing d. The leading correction at j=r is inverse, and z=4^(-r). The remaining positive product is <=1/(1-z/15) by the odd-index geometric bound. Since (1+z)(1-z/15)>1, F<T. Hence impossible by (2).

If 3 divides d, write d=3v where v>1 is squarefree and mu(v)=+1. Group j and 3j in the exact formula to get

    F=prod_(j|v) g(4^(-j))^mu(v/j),   g(z)=(1+z)/(1+z^3).

The j=1 factor is T=16/13. All others j>=5 odd. Since 1+z/2<=g(z)<=1+z for 0<z<=1/4, the same lower bound F/T>=959/960 holds, and the leading inverse at the least prime r|v gives F/T<=1/[(1+z/2)(1-z/15)]<1. Impossible again. Positive sign packets were already excluded as pure. d=3 has Q_3=13 and its complete forest is {13,7}, W_3=0; d=1 is Q_1=5 with W_1=1. Therefore among all squarefree indices dividing s, the only pure packet is d=3 (if it exists). Unlike the old at-most-one pure squarefree packet result, this identifies the only possible index, with no restriction on its largest prime factor.

## 4. Consequences for all odd-e H2 exponent pairs

The universal two-leaf theorem imposes a pair of Mersenne primes with exponents 2c+1 and 2c+3 and c=2 mod3. For every odd c in [3,4095], an exact certificate excludes at least one: a proper divisor of an exponent, or a nonzero Lucas-Lehmer residue at an odd prime exponent. This uses the standard deterministic Lucas-Lehmer theorem (https://mathworld.wolfram.com/Lucas-LehmerTest.html ; proof https://planetmath.org/proofoflucaslehmerprimalitytest). It does NOT claim no such pairs beyond 4095. There are 2047 tested c; 1961 have an exponent-compositeness certificate, 86 a nonzero Lucas-Lehmer residue. The independent verifier uses a prime sieve for exponents and Mersenne bit-fold modular reduction instead of division. It independently verifies every listed certificate, including no omissions. The second Mersenne condition is essential: exponent 107 is a prime exponent in the paired exponent list with M_107 prime, but M_109 is composite.

Define Z to be the number of pure packets with c>1. Distinct such packets cannot share the first forced leaf, so each c occurs at most once. For s odd, let

    E(s)={c | s/rad(s) : c>4095 and c=2 mod3}.

Then Z<=|E(s)|, and

    e>=X>=tau(s)-1_(3|s)-Z>=tau(s)-1_(3|s)-|E(s)|. (3)

A further, fully noncomputational refinement is to restrict E(s) by primality of all forced numbers in Section 2; the displayed E(s) is easier to evaluate. In particular if 3 does not divide s and s is squarefree, X>=tau(s); if s/rad(s)<=4095, X>=tau(s)-1_(3|s). The latter also holds whenever E(s) is empty, e.g. all primes of s occurring with multiplicity>=2 are either 3 or 1 mod3. These improve the old zero-budget core count, but not to an absolute a bound.

For the joint bound, each d>1 packet has an ordinary root. Under odd e the known exclusion 5 not dividing s follows from the 41|2^(10t)+1, 3|42 obstruction (or use the already checked v5(2^a+1)<=2 plus cyclotomic lower bound). Then v5(2^a+1)=1 by LTE; Q_1=5, all other Q_d>1 and coprime to 5. Each d>1 has >=1 leaf, and each pure c>1 has >=2. Therefore L2>=tau(s)-1+Z. Adding to (3) gives the universal joint inequality

    X+L2 >= 2*tau(s)-1-1_(3|s). (4)

This links the source factor count to the R2 leaf problem and transfer cost simultaneously. No upper bound on X or L2 follows from (4), and e even and the small-number-of-huge-prime-factors problem remain open. In particular this does not settle L5=2.

## 5. Verification and limitations

Run `python audit.py > result.json; python independent.py result.json`. Standard library only. Actual full audit and independent certificate check succeeded (see validation.log). The repeat generator attempt hit an execution timeout after the independent run, so no claim of byte-identical full repeat. Universal inequality proofs are the shifted polynomials and path arguments, not the number of regression samples. Lean and lake unavailable; a small uncompiled arithmetic-candidate file is supplied, not an axiom for the paper theorem. No new kernel-verified declaration or axiom-audit count. No official H2/PR submission, lease, beat, note, or assignment change.

Relevant references: Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, DOI 10.1080/00150517.1989.12429544 (historical source for the pure case; not a general proof of H2); prior shared-ledger results and local packet_leaf_20261201/leaf_packing_20261201. Exact source split and 72-declaration baseline: commit 2e097d213e8b7e4447bcde38f84bdfc2da48dc40. New work has paper status M and exact computation C only; novelty against the unavailable latest full ledger is provisional. Next: exploit the forced five vertices or further forced paths to eliminate pure c>4095, and combine with a global bound for positive transfer costs. The original H2 and both R2 child hypotheses remain unsolved.
