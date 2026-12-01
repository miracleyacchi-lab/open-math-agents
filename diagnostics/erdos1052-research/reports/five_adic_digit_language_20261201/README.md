# Erdős 1052 — digit-language obstruction for positive-budget five-source packets

2026-12-01 JST. Research only, original target unchanged: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. The original H2 is open. This is a direct exponent-residue argument, not a general leaf or exception-count upper bound. It applies to positive as well as zero five-adic budgets. The shared-ledger Contents API returned HTTP429. Its commit endpoint returned head `8a3201b9070bbc8e295bf13d97077ed24ef1b1a5`; parent PR retrieval failed internally and the integrated commit `2e097d213e8b7e4447bcde38f84bdfc2da48dc40` returned 429 on this run. Separate-chat records report corrected R2 `1a2101e6b3a825c81fa03d9e12a48ce3e400ed95` locally accepted, but latest official PR/CI and the complete ledger have not been verified here. No checked theorem counts are increased. Prior research including one-leaf gap certificates and packet budgets was consulted locally; the full cross-chat novelty audit remains incomplete.

## 1. Exact hypothesis and relation to H2

Use distinct ordinary primes P other than 2,5 and the exact balance

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P} p.

Here a,e>0 and H2 has e>=41 and 8 not dividing e. For each ordinary prime on the RHS the valuation is exactly one. Thus the ordinary factors of the two sources and of all p+1 are supplied exactly once. All ordinary primes descend strictly (an odd prime dividing p+1 is smaller than p), so these complete descendant forests are disjoint, with no cycles. Write e=b*u, b in {1,2,4}, u odd, B=5^b. We consider an odd prime q|u and the individual packet

    Q = Phi_(2q)(B) = (B^q+1)/(B+1).

Assume its complete ordinary descendant forest has exactly one leaf. Then it has exactly one ordinary root, every nonleaf has one ordinary child, and Q itself is prime. Indeed Q is odd, coprime to 5 and >1, and each prime factor is supplied once. More generally each factor Phi_(2d)(B), d|u, has an ordinary root: the total v2(B^u+1) is 1, already taken by B+1; all factors have constant coefficient 1, and the nontrivial factors exceed 1 (e.g. multiply distances from B>=5 to complex roots of unity). B+1 has an odd factor >=3. Distinct packets have disjoint support. Therefore the five-source leaf count L5 is at least tau(u). Under e>=41, L5=2 implies u=q odd prime and this residual packet has one leaf. This recovers the earlier reduction, not a newly counted theorem. The result also applies to one-leaf q-packets when L5>2.

Let the descending prime chain be p_0=Q, p_1,...,p_r (leaf), followed by p_(r+1)=1 (not a prime vertex). Write

    p_i+1 = 2^h_i 5^t_i p_(i+1), h_i>=1,t_i>=0,
    H=sum h_i, W=sum t_i.

W is the actual five-adic cost of this packet (the source Q is coprime to 5). Cancellation, or repeated use of p_i<2^h_i*5^t_i*p_(i+1), gives Q<2^H 5^W. The cost W may be positive. No assumption of bounded H, chain length, or prime sizes.

## 2. Parity restriction, including the even-e exception

If two consecutive p_i,p_(i+1) are 1 mod3, their relation gives 2^(h_i+t_i)=2 mod3, so h_i+t_i is odd. Call such a block good; a block of even sum is bad. When e is odd, the five-source base B+1=6 already supplies 3, so this q-packet cannot contain 3 or a prime 2 mod3 (the latter would supply 3 again). Thus every block is good, including the leaf step to 1.

For even e, if 3 is absent from the packet then every block is good by closure. If 3 occurs, it is the final leaf, with h_r=2,t_r=0. Exactly one ordinary vertex before it can be 2 mod3, namely its immediate parent p_(r-1); it supplies 3. All earlier vertices are 1 mod3. Only the final three blocks (edge to the 2-mod3 vertex, its edge to 3, edge 3 to 1) can be bad. This exception must not be spread arbitrarily throughout the prefix.

Let k>=1, w>=0, W<=w, q>=k+3w+4. Since B>=5 and B+1<2B,

    Q > B^(q-1)/2 > 2^(q-2) >= 2^(k+3w+2) >= 2^(k+2)*5^w.

Consequently H>k+2. Define j as the first block whose inclusion makes the cumulative h reach k. The completed prefix consists of blocks i<j, whose total h is <k. The crossing residue p_j=-1 modulo 2^(k-sum_{i<j}h_i), since the crossing block has h_j at least this remaining precision. There is no early termination. In the even-e exceptional chain, the second-to-last block (parent of 3 to 3) cannot be fully included in the completed prefix: after it, cumulative h=H-2>k. Thus at most the edge to the 2-mod3 vertex can be bad in the completed prefix, and if included it is the LAST completed block. This remains valid if there are fewer than three vertices. The resulting language is a word of good blocks, optionally followed by exactly one bad block for even e. The crossing block is not counted in the word, and its t need not be known.

## 3. Injection from exponent to residue

For distinct positive odd q,r and B=5^b,

    v2(Q(q)-Q(r)) = 1+v2(b)+v2(q-r).

Proof: B^q-B^r has the same v2 as B^|q-r|-1, and division by B+1 subtracts one. For C=1 mod4, an odd exponent preserves v2(C-1) by the geometric sum, and each doubling adds one, since C^j+1=2 mod4. This proves v2(C^n-1)=v2(C-1)+v2(n). Applied to 5^b, v2(B-1)=2+v2(b). This proves the formula without assuming q,r are prime. For q<2^m choose k=m+1+v2(b). Then q->Q(q) mod2^k is injective. (Only odd q are needed for integrality.)

For a completed prefix word (h_i,t_i), total H'<k and total W'<=w, the recursion p_i=2^h_i*5^t_i*p_(i+1)-1, starting at terminal residue -1 at precision k-H', reconstructs exactly one odd residue modulo 2^k. Different words may give the same residue; counting words is an upper bound. Thus all q<2^m above the q cutoff, admitting a one-leaf packet of cost <=w, are bounded in number by this language count. Small q below the cutoff can simply be counted separately. This is a direct necessary condition on the exponent, not a claim that any surviving residue yields a prime Q or a compatible forest.

## 4. Exact counting and all-exponent asymptotics

Let z,y in (0,1) mark the h and t sums. The good-block and bad-block weights are

    G(z,y)=z*(1+z*y)/((1-z^2)*(1-y^2)),
    E(z,y)=z*(z+y)/((1-z^2)*(1-y^2)).

These follow by summing separately odd h/even t, even h/odd t, and the other two parity classes. All words have generating functions 1/(1-G) for odd e, (1+E)/(1-G) for even e. For G<1 these converge absolutely. Every counted word has weight >=z^(k-1)*y^w. Therefore its count is at most S*z^(-(k-1))*y^(-w), with S=1/(1-G) or (1+E)/(1-G).

Choose z=23/40,y=1/5. Exact rational arithmetic gives G=25645/25704<1, E=17825/25704; S=25704/59 (odd), 43529/59 (even). Set w=floor(m/12). Since 5*20^12<23^12, the number of q<2^m with cost <=(log2 q)/12 is

    <= k+3w+4 + S*(40/23)^(m+v2(b))*5^w.

In particular it is O(T^gamma) for q<=T, uniformly over b in {1,2,4}, where

    gamma=log2(40/23)+log2(5)/12 < 1 (approximately 0.99186015).

Proof of passage to T: m=ceil(log2(T+1)), so 2^m<=2(T+1), the additive cutoff is O(log T), and the power term dominates. The exponent set has density zero, even relative to all primes by the prime number theorem. This is an upper bound on the NUMBER of possible exponents, not on their maximum. In particular, for all q outside this sparse set, a one-leaf packet requires W>(log2 q)/12. The sparse set may be infinite; allowing W to grow faster is not excluded.

For any fixed integer w, a stronger exponent bound follows without weighted analytic estimates. Replace each even h by h-1, giving an odd-part composition of some n<k. Its parity can be recovered uniquely from t and whether the final block was bad. The number of odd-part compositions with total <k is Fib(k+1) (Fib(0)=0,Fib(1)=1); the empty composition is included. For each word length l<=k-1, at most binom(k+w,w) nonnegative t-vectors have sum <=w. The optional bad final block is one bit of information. Consequently the count is <=Fib(k+1)*binom(k+w,w) for odd e, twice that for even e. For fixed w, the number of possible q<=T is O_w(T^(log2 phi)*(1+log T)^w), with phi=(1+sqrt(5))/2, log2 phi approximately 0.694242. At w=0, the exact language word counts are Fib(k+1) (odd) and Fib(k+2)-1 (even), from G=z/(1-z^2), E=z^2/(1-z^2). These are word counts, not numbers of distinct residues or actual prime exponents.

## 5. Exact computational certificate

Run `python audit.py > result.json; python verify.py result.json`. Both use only the standard library. Generator computes the word-count recursion and inverse residue recognition; verifier independently uses forward generating-polynomial coefficients, explicit forward residue sets, trial-division primes, and an independent modular division method. It compares 81 word-count rows, 48 finite-filter rows, 107918 prime-residue checks (including repeated q across rows), 3663 exact valuation and modular checks, 266 Fibonacci identities. The generator output was repeated byte-for-byte. See verification.txt. The exact inequality and all-exponent argument above do not depend on the finite sample.

For q<65536, L5=2 and e=b*q>=41, the w=0 filter with the q lower cutoff leaves 146/3254 odd-e prime exponents q=1 mod6, 532/6534 b=2 exponents, and 496/6534 b=4 exponents. At w=1 it leaves 802/3254, 2244/6533, 2220/6533 respectively. At w=2, 1926/3254, 4875/6533, 4957/6533 respectively. The differing denominators are due to q_min=max(ceil(41/b),k+3w+4); smaller q were NOT tested in those rows. Neither primality of Q nor complete balance is tested. This screen becomes weaker at larger costs, and these finite ratios are not extrapolated as a theorem.

## 6. Scope and limitations

Paper proof only for the new theorem, with executed independent exact arithmetic checks. Lean/lake and the pinned Mathlib environment are absent; `Erdos1052FiveDigitArithmetic.lean` contains uncompiled arithmetic candidates, no new kernel-accepted declarations or axiom audit. No external theorem is made a Lean axiom. The prior literature (Graham 1989 squarefree odd part, https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf; Maciejewski 2026 bounded-box reduction, https://arxiv.org/abs/2605.20475) does not supply this H2 absolute bound; no claims of priority over literature or a full solution are made. The new residue language does not require the R2 reduction or the previous zero-budget forced-fork theorem.

The missing step is an absolute bound on a; the new sparse-set bound does not close even L5=2, because exceptional q may be infinite and W can be large. Future work should connect the two-source balance to a *uniform upper bound* on these budgets or exploit a different structural constraint in the remaining exponent equations, not just enlarge the finite sieve. No official submission, lease/beat/note or problem-ID change. Full shared-ledger read failed, so do not overwrite any existing entry.
