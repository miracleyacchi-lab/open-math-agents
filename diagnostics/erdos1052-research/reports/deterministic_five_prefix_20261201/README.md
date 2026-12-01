# Erdős 1052 — deterministic five-adic prefix removes the cost assumption
2026-12-01 JST. Paper proof (M) and executed independent exact arithmetic verification (C); no new Lean kernel acceptance. Original target remains `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

## 1. Hypotheses and baseline
Assume positive a,e and the exact unitary-perfect balance with distinct ordinary primes P (all except 2,5):

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P)p.

The ordinary-prime valuation is one on the RHS; hence all ordinary-prime factors of sources and vertex successors have unique supply. Descending edges strictly decrease, so packet forests are disjoint and complete. Assume e>=41 and 8 does not divide e, e=b*u with b in {1,2,4}, u odd, B=5^b, C=B+1. For any odd prime q|u, consider the individual packet Q=(B^q+1)/C. It is odd, coprime to 5 and >1; it divides 5^e+1. If this packet's complete forest has one leaf, Q is prime (unique supply makes Q squarefree, and every root has at least one leaf). Its chain is p_0=Q,p_1,...,p_r, p_(r+1)=1, with p_i+1=2^h_i 5^t_i p_(i+1), h_i>=1,t_i>=0. All p_i are ordinary primes. The final 1 is not a prime vertex. The earlier result L5>=tau(u) follows by disjoint nonempty cyclotomic packets; thus L5=2 implies u=q is an odd prime and its packet has one leaf. No new count for this existing result. Unlike the preceding digit-language theorem, no upper bound is imposed on total five-adic cost W=sum t_i.

## 2. Deterministic prefix lemma (new)
Let H_i,W_i be the sums of h,t strictly before step i. Let M_i=2^H_i 5^W_i and S_i=sum_(j<i) M_j. Then

    M_i p_i = Q+S_i,  0<=S_i<M_i.

The identity follows by multiplying the chain relation by M_i and induction. The inequality follows from S_0=0<M_0=1, S_(i+1)=S_i+M_i<2M_i<=M_(i+1). Put N_i=1+C*S_i. Then

    C*M_i*p_i=B^q+N_i.

Fix K>=1 and define the integer

    D_b(K)=sum_(j=0)^(K-1) floor(log_5(2*C*2^j)).

Assume b(q-1)>=K+D_b(K)+1. In particular bq>D_b(K). For every step with H_i<K, we prove W_i<=sum_(j<i) floor(log_5(2*C*2^H_j)) and the following exact recurrence. Initialize R_0=1. Then

    t_i = v5(R_i+C*2^H_i),
    R_(i+1)=(R_i+C*2^H_i)/5^t_i,
    R_i=N_i/5^W_i.

Proof: at the initial step the assertions are immediate. At an inductive step W_i<=D_b(K)<bq. Since 5 does not divide C*p_i, the affine identity gives v5(B^q+N_i)=W_i; therefore v5(N_i)=W_i and R_i is a positive integer. From S_i<M_i,

    R_i < 1+C*2^H_i, so R_i<=C*2^H_i.

Let t*=v5(R_i+C*2^H_i). Since 0<R_i+C*2^H_i<=2*C*2^H_i, t*<=floor(log_5(2*C*2^H_i)). The H_j before and including this step are distinct integers in [0,K), so W_i+t*<=D_b(K)<bq. In the identity

    C*2^H_i*(p_i+1)=5^(bq-W_i)+R_i+C*2^H_i,

the two summands on the right have unequal five-adic valuations. Hence v5(p_i+1)=t*, since C*2^H_i is coprime to 5. This is t_i even for the terminal step to 1. Updating S_(i+1)=S_i+M_i proves the R recurrence and cost induction. This proves the lemma for all completed steps with H_i<K, not only when the total budget is small.

Moreover total H>=K. Otherwise every step has H_i<K, W<=D_b(K), and Q<2^H 5^W (from Q+S_final=M_final and S_final>0). Thus Q<5^(K+D_b(K)). But Q>B^(q-1)/2>=5^(K+D_b(K)+1)/2>5^(K+D_b(K)), a contradiction. In particular a prefix at dyadic precision k=K-3 cannot terminate early. The t_i in its completed blocks depend only on b and the previous h's, not on q or the rest of the chain. The first crossing block need not have its valuation determined by residue reconstruction; the recurrence still applies when its initial H_i<K.

## 3. Unrestricted-budget exponent sparsity (new)
Fix m>=1, k=m+1+v2(b), K=k+3. Use the preceding cutoff q>=q_min=1+ceil((K+D_b(K)+1)/b). Since floor(log5(2*C*2^j))<=j+4 for all three b, q_min=O(m^2).

At the first crossing of cumulative h to >=k, the earlier completed blocks have H'<k and the residue of the crossing vertex is -1 modulo 2^(k-H'). Given any completed prefix, reconstruction upward from that residue yields one possible Q mod 2^k. In the odd-e case, 3 is already supplied by B+1=6. No prime in the packet is 3 or 2 mod3; otherwise duplicate supply of 3. Every completed block satisfies h+t odd. For even e, if 3 belongs to the chain, it is the leaf; its unique immediate parent is the only possible ordinary vertex 2 mod3. The only potential even h+t blocks are those into that vertex, into 3, and from 3 to 1. The penultimate block ends at cumulative h=H-2>=k+1, so it is not a completed prefix block. Consequently at most one even h+t block occurs in the completed prefix and it must be the last. If 3 is absent every block is good as in the odd case. This uses H>=K and is the same parity argument as the previous theorem, not a new independent result.

Replace each even h in the completed prefix by h-1. This is an injective encoding for odd e, or for even e after adding a flag indicating a bad last block. To invert, process the resulting positive odd parts from the start. R,H determine t by Section 2, hence the required parity of h (opposite to t for a good block, same as t for a bad block). The odd part then determines h uniquely, and the R,H updates continue. The sum of odd parts is <k. The number of ordered compositions into positive odd parts of total <k, including the empty composition, is Fib(k+1), with Fib(0)=0,Fib(1)=1. This follows from the generating function 1/(1-z/(1-z^2)), or from the Fibonacci recurrence. Thus the word count is <=Fib(k+1) for odd e and <=2 Fib(k+1) for even e. It is also a bound on the number of admissible Q residues.

For odd distinct q,r, the elementary LTE identity

    v2(Q(q)-Q(r))=1+v2(b)+v2(q-r)

holds: v2(B^n-1)=2+v2(b)+v2(n) (odd geometric sums and successive doublings, B=1 mod4), and C has v2=1. For 0<q,r<2^m, this makes q->Q(q) mod2^k injective. Hence for each b, counting candidate prime q<2^m with one-leaf packet in ANY solution of the assumed exact balance,

    count <= q_min + c_b Fib(m+2+v2(b)),  c_1=1, c_2=c_4=2.

Choosing m=ceil(log2(T+1)) proves count=O(T^log2(phi)), phi=(1+sqrt(5))/2, **with NO assumption on W**, and uniform constant over b in {1,2,4}. This improves the preceding bound which required W fixed or W<=log2(q)/12. The theorem applies also when L5>2, for individual one-leaf q-packets. For L5=2 it bounds all candidate exponents e=bq. It does not show the exceptional set is finite, and it does not exclude arbitrary multi-leaf packets. No bound on total W or a is inferred from the prefix cost bound.

## 4. Exact implementation and independent verification
`python audit.py > result.json; python verify.py result.json`. The audit enumerates forward prefixes using R-state, and separately recognizes residues by the inverse chain. The verifier instead enumerates normalized odd compositions and optional final bad flag, computes t from the full affine numerator (not R-state recursion), reconstructs residues by reverse multiplication, uses independent trial-division primes and modular division by 2 then C/2, and verifies actual integer chain steps (these test the identity even for composite vertices, not the existence of unitary perfect numbers). 15 rows, 80157 prime exponent checks and 8306 exact chain steps matched. Generator was rerun byte-identically. For q<262144, counting only q above the proven cutoff and satisfying e>=41, odd-e q=1 mod6: b=1 cutoff146, 206/11450 pass; b=2 cutoff90, 689/22976; b=4 cutoff61, 666/22983. This is a residue necessary-condition test, not primality of Q, or existence of complete balance. Below-cutoff q were not tested in these rows. The theorem covers them by the additive q_min count. No finite sieve is used to justify the all-exponent result.

## 5. Sync and scope
At start shared-ledger Contents and commit endpoint both HTTP429. Integrated commit 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 retry 429; parent PR #42923 tool failed internally; direct public raw ledger and LTS page inaccessible. Cross-chat context retrieval and available earlier local README/ledger records consulted. Last previously confirmed ledger head 8a3201b9070bbc8e295bf13d97077ed24ef1b1a5; prior integrated record 22 modules/72 audited declarations and L2>=3,L5>=2,L>=5, no general compression estimate. This run did not retrieve latest raw logs or confirm full cross-chat novelty. Reuses the earlier digit-language parity and LTE facts; only the deterministic prefix and removal of W assumption are claimed here. Lean/lake and pinned Mathlib absent in local runtime, so new arithmetic Lean candidates are uncompiled, no kernel or axiom audit, checked declaration increment zero. Original H2 absolute a bound, general L5=2 exclusion and R2 child hypotheses remain open. Next: use the deterministic state recursion to investigate a uniform contradiction on the exceptional exponent set, or extend to multi-leaf packets without relying on bounded total cost. No official assignment, lease, beat, note, PR or submission change.
