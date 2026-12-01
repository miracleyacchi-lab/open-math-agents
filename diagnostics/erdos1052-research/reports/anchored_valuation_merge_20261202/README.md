# Erdős 1052 — anchored valuation merging and exact terminal inversion (2026-12-02)

Status M paper proof / C executed exact checks / P uncompiled Lean / O original H2 open. Target unchanged. Start index e2eb1fd0977660536859b35816ed6d56addc8e08 and ledger db71640befedbbf84919622bc5cb1e246fe66c18 retrieved. Initially target fetch 429; later exact target and verification from integration 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 retrieved as b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and ee24362a12ed5cbbbe79c43cde056f109b5d0f9b. No fresh official submission or kernel check. Earlier fixed-X and grouped bounds not counted again.

## M: elementary two-anchor valuation lemma

Let b be prime, C>1 coprime to b, and all nonzero signed integers c_i multiples of C. If sum c_i b^l_i=b^E+1 with all exponents nonnegative integers, define u_i=c_i/b^v_b(c_i). Then

    b^E <= prod_i (1+|u_i|).

Proof: regard the equation as a zero sum with distinguished summands -b^E and -1. Normalize terms as b-adic units times powers. A nonempty zero sum has at least two terms of minimum valuation. Merge any such pair at their common exponent, deleting if unit sum zero or normalizing the sum and increasing the exponent by its valuation. Each merge reduces number of terms; current terms represent disjoint clusters of original summands. A cluster containing exactly one distinguished term cannot vanish modulo C: ordinary terms are multiples of C, either distinguished term is a unit modulo C. So the two distinguished clusters eventually meet.

Follow the constant cluster before the first meeting. At each step it attaches a disjoint cluster of ordinary terms with normalized unit v. Old unit u, new unit w, exponent increment k satisfy b^k |w|=|u+v|<=|u|(1+|v|). Multiply over the path: |initial u|=1 and |final w|>=1, hence b^(constant cluster exponent)<=prod(1+|v|). Each |v| is at most the sum of original absolute normalized units in its cluster. By disjointness and 1+sum x_i<=prod(1+x_i), this is bounded by prod_i(1+|u_i|). At meeting, the constant cluster exponent equals the source cluster exponent, which is >=E. C=1 is NOT covered. No assumption that ordinary zero subsums are nondegenerate.

Effective finite superset for E: enumerate pair merges of normalized signed coefficients, recording nonnegative shifts of each distinguished term (both begin at 0). A zero cluster with exactly one anchor is rejected. At first meeting record shift_constant-shift_source if nonnegative. Each branch has finitely many merges; every exact solution gives one branch by minimum-valuation pairing. Recorded differences may be spurious because equality constraints of ordinary exponents are relaxed. For fixed forest coefficients, enumerate all valuation compositions with the recorded source total and check original identity, prime labels and uniqueness. This is an alternative finite algorithm independent of a priori label sizes, not a practical polynomial-time algorithm.

## M: direct two-source consequences

Assume the actual positive exponent balance (E):
(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p, distinct ordinary primes P excluding 2,5.
Use its complete unique-supply disjoint forests D2,D5, h_p=v2(p+1), t_p=v5(p+1), w=v5(2^a+1), X=w+sum_D2 t, Y=sum_D5 h=floor(log2(5^X)); sum_D2 h=a-Y, sum_D5 t=e-X. Roots multiply to (2^a+1)/5^w and (5^e+1)/2. For fixed multipliers k_p, recursion p(z)=k_p z_p prod(child polynomials)-1 expands root product over ancestor-closed subsets S, coefficient ±prod_S k_p and monomial prod_S z_p. Let I be number of subsets, including empty.

Five source, b=5,C=2,k_p=2^h,z_p=5^t: coefficients are ±2^(1+H_S), already 5-units. Thus
    5^e <= prod_S (1+2^(1+H_S)).
For fixed X, h-budget Y fixes finitely many topologies/h-vectors, so finite candidate e sets are effective without scanning e. Not claimed uniformly better than prior reduced-support gap estimates.

Binary source, when w>0, b=2,C=5^w,k_p=5^t,z_p=2^h: coefficients are odd ±5^(w+T_S). Thus
    2^a <= prod_S (1+5^(w+T_S)) <= (1+5^X)^I2,
    a <= I2 log2(1+5^X).
This covers a=2 mod4 and hence odd e by the established theorem. It is conditional on w>0; no bound on X, I2 or leaf count assumed. A path partition by choosing one child per internal vertex yields I2<=prod_j(n_j+1)<=(1+N2/L2)^L2 for a nonempty forest, N2 vertices, L2 leaves, n_j path lengths (sum N2). Therefore
    N2 >= L2[(a/log2(1+5^X))^(1/L2)-1].
For fixed X,L2: a=O((N2+1)^L2), N2=Omega(a^(1/L2)), removing the log(N2+2) loss from the prior forest-expansion gap bound with w>0. For other anchored source quotients C>1 odd and residual five budget W, a<=I log2(1+C*5^W); cannot use C=1.

## M: one/two terminal vertices

Five-prefix C=5^b0+1, b0=1,2,4; R current root product, H remaining dyadic budget, A=5^(X+w0+w_used). For one remaining vertex p=2^H m z-1 with z=5^t, child product m|R and U=R/m, exact equation is D z=C U+1, D=C*2^H*R-A>0. Enumerate z<=(CR+1)/D, uniquely recover U=(Dz-1)/C and m; no child subset enumeration. For even e, all actual roots have h=1. A prime p can be a root only if v2(ord_p(5))=v2(b0)+1, equivalently p-1=2^k*d, k>=v2(b0)+1, d odd and 5^(b0*d)=-1 mod p. Tests are one-sided for admitted composite relaxations.

Two final vertices with fixed child products/multipliers a1,a2, unconsumed root product U, z_i=5^t_i, D=C U a1 a2-A. Siblings: (D z1-C U a2)(D z2-C U a1)=D+C U A, both factors positive by (D z1-C U a2)z2=C U(a1 z1-1)+1>0 and symmetry. Enumerate bounded z1, require divisibility and recover z2. Chain: (D z1-C U a2)z2=C U+1. If 5∤C U a2 and t1>0, t2=v5(CU+1), then t1 unique; t1=0 separate. Order, actual prime, budget and source checks still required. Only one-vertex inversion integrated in search this run.

## C/P/O

Executed and replayed audit_merge.py: 3500 exact synthetic equations, 700 candidate controls, 2000 recursive vs polynomial forest evaluations, four known-source controls outside H2. audit_tail.py: 10000 each one/chain/siblings controls, 3094 planted chain and 2924 planted sibling solutions, 1284 direct multiplicative order checks. Old/new search for X=5..8, b0=1,2,4 agrees on all 12 old rows (448/516 states; 1198/1404 screened labels with different terminal conventions). Larger X=20,b0=1 timeout; capped replay OPEN 20001 states, 100431 labels. X=21,b0=4 old search OPEN 1000001 states. No new X exclusion. RUN.sh -> ALL_ANCHORED_VALUATION_MERGE_CERTIFICATES_REPRODUCED. No Lean/lake, two uncompiled local arithmetic candidates, new K=0, no axiom audit. Original H2/R2 children and absolute a,X,I2,L2 caps open. No official PR/lease/beat/note/assignment mutation.

Full local original directory/ZIP includes full proof, original baseline, all code, JSON, replay and Lean candidates. Local README SHA256 39188eb02ab19cbfb51347ca56f5d55a40f9b294baef3520f37f63e8c00ff0cf (this is a summary). valuation_merge.py c5fb2d2ef8087ae2335deea717f607610197729348ebd8282f73a186ff817161; audit_merge.py 7c0d1a4314b0e9c4d1ba0530948799e6bf5b6fa04679829488aac21a212e9c4d; merge_verification.json 8960a21b9f663e664cfadf4b56751ae55571d123b2c4f40f542469dc4ec4f5a9; tail.py 0df333352f7b12c980ec788aa9f6f511782504dc2cc8d2a2d8615bbc0f2c421a. Publication of this summary is not publication of the complete archive. Next: constrain weighted ideal support via both source balances; do not count finite X sieve extensions as an absolute bound.
