# Exact 2-adic and 5-adic factors of the additive defect of a full-quotient chain

2026-12-01. Auxiliary paper result for the unchanged exact-balance setting. No Lean check is claimed. The additive defect Delta below is distinct from the exceptional-vertex count K and from the representative-multiplier deviation count D in ledger M24; it is not being identified with ledger M26's D*, the minimum number of unary vertices with mixed multipliers or odd exponents outside the allowed representatives. The restored current shared ledger through Section 17 has now been read; M25 and M26 were explicitly compared.

## 1. Scope and definitions

Let b>=1, e>b, with e/b an odd integer. Put

    d = 5^b+1,        Q=(5^e+1)/d.

Assume Q=q_0 is the top prime of an actual unary chain

    q_i+1 = M_i q_(i+1),     M_i=2^u_i 5^v_i,
    u_i>=1, v_i>=0,         0<=i<n,

where every q_i is an odd prime other than 5. There is no assumption that this single chain alone satisfies the full two-source balance. Set

    A_i = prod_(j<i) M_j,    A=A_n=2^U5^T,
    beta = sum_(i=0)^(n-1) A_i,
    Delta=A-beta-1.

For n=0 the empty sum is 0 and A=1. Direct substitution gives

    Q=A q_n-beta,
    Q-1=A(q_n-1)+Delta,
    Delta=sum_(i=0)^(n-1) A_i(M_i-2).          (1)

All terms in the last sum are nonnegative. Since M_i>=2, beta<=A-1, and hence Q>=A(q_n-1)+1>=2A+1. Also Q<5^(e-b), so T<e-b<e.

The main statement concerns T>b. This is an additional condition; it is not automatic in every actual chain.

## 2. The initial pure-2 run

Let t=v_2(e-b). Since e/b is odd, e-b is even and t>=1. The standard elementary 2-adic identity for 5^k-1, with k even, gives

    v_2(Q-1)=v_2(5^(e-b)-1)-v_2(d)=t+1,
    v_5(Q-1)=b.                              (2)

For j<=t, the successive pure-2 candidates are

    q_j=1+(Q-1)/2^j.

For j<t they are 1 modulo 4 and 1 modulo 5, so their exact smooth multiplier, if they remain unary internal vertices, must be 2. If the chain has T>b, it cannot terminate during this initial segment: every multiplier there is 2, so the cumulative 5-exponent would be zero. Thus the first t multipliers are indeed 2. At q_t, the label is 3 modulo 4 and 1 modulo 5. Its next unary multiplier is therefore 2^h with h>=2; it has no factor 5. In particular U>=t+2.

This identifies both the initial run and the first non-2 multiplier. The same first-reset location is already recorded in ledger M07 (with b=2^s and e=bp). The mod-5 transition classification is also present in M24. Neither is claimed anew here; both are included to justify the additional exact defect valuations.

## 3. Exact valuations when T>b

Use Q-1=A(q_n-1)+Delta. Since v_2(A)>=t+2 while v_2(Q-1)=t+1,

    v_2(Delta)=t+1.

Since v_5(A)=T>b while v_5(Q-1)=b,

    v_5(Delta)=b.

The identity beta+1=A-Delta then gives the same two valuations:

    v_2(beta+1)=t+1,       v_5(beta+1)=b.       (3)

In particular

    eta = Delta / (2^(t+1)5^b)

is a positive integer coprime to 10. This positivity follows either from the first non-2 multiplier or from the nonzero valuations above.

The inherited source-intercept identity is also recovered exactly:

    d beta+1 = d A q_n -5^e,
    v_5(d beta+1)=T,

because q_n is not divisible by 5 and T<e. Thus (3) refines a different nearby linear form; it does not replace the exact T-valuation of d beta+1.

## 4. Congruence and quantitative necessary bounds

Dividing d(Q-1)=5^b(5^(e-b)-1) by 5^b in (1) gives

    d*2^(t+1)*eta
      =5^(e-b)-1-d*2^U*5^(T-b)*(q_n-1).

Because T<e,

    d*2^(t+1)*eta = -1 mod 5^(T-b).          (4)

Consequently

    d*2^(t+1)*eta >= 5^(T-b)-1,
    T <= b + log_5(d*2^(t+1)*eta+1).

These are necessary inequalities, not a bound on eta or T independent of the solution.

Let k be the number of M_i different from 2 in this particular chain. By (1), the j-th such term, starting at j=0, has coefficient at least 2^t*4^j and M_i-2>=2. Hence

    Delta/2^(t+1) >= (4^k-1)/3,
    4^k <= 1+3*5^b*eta.                    (5)

In an actual odd-e two-source balance, 3 is supplied by 5^e+1, so every other supported prime is 1 modulo 3. The chain above cannot contain 3: its top Q differs from the separate source root 3, and supply is unique. Thus each unary multiplier satisfies u_i+v_i odd. The smallest multiplier other than 2 is then 8, so (5) improves to

    Delta/2^(t+1) >= 3*(8^k-1)/7,
    8^k <= 1+(7/3)*5^b*eta.                (6)

For the odd-e full quotient under consideration, b=1 when b is restricted to the inherited choices {1,2,4}.

## 5. Exact limitation

Equations (3)–(6) show that when T>b, unbounded exceptional length forces an unbounded part eta coprime to 10, with an exponential lower bound in k. They also force a specific 5-adic congruence on that part. They do not bound eta, do not place its prime factors inside the source support, and do not establish bounded L implies bounded K. The new prime-ray irrationality theorem is the stronger independent progress of this research round.
