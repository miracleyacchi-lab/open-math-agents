# Erdős 1052 H2 — explicit factorial five-exponent bound

**2026-11-29, research-only. Original H2 remains UNSOLVED.** This strengthens draft PR #38, without changing the official theorem. No originality claim is made relative to classical fixed-component finiteness.

## Theorem

Suppose a,e≥1, P is a finite set of distinct odd primes other than 5, and the UNCHANGED unitary-perfect balance holds:

    (2^a+1)(5^e+1) ∏_(p∈P)(p+1) = 2^(a+1)5^e ∏_(p∈P)p.   (E)

Then, for all a,e and arbitrarily large primes:

    e ≤ (a+4)*a!.

This is an upper bound on e IN TERMS OF a, not a uniform bound on a required by H2.

## Step 1: all-prime rational gap

Fix a≥1 and set C=2^(a+1)/(2^a+1), so 1<C<2. For a finite set S of k distinct odd primes define F(S)=∏(1+1/p) and W(S)=Σv₂(p+1).

Define rational η₀=C−1, M_k=ceil(2C/η_(k−1)), and

    η_k=min(η_(k−1)/2, 2^k / ((2^a+1)*M_k^k))   (1≤k≤a).

Claim: If |S|=k≤a and W(S)≤a then |F(S)−C|≥η_k. Proof by induction on k. For k=0, F(∅)=1 and equality holds. For k>0 remove the largest prime p and let T=S without p, d=η_(k−1). By induction F(T)≥C+d or F(T)≤C−d.

If F(T)≥C+d then F(S)>C+d. If F(T)≤C−d and p≥M_k then F(S)≤C−d+C/p≤C−d/2.

If p<M_k, all primes in S are <M_k. Put D=∏p (odd), N=∏(p+1) and W=v₂(N)≤a. The integer

    X=(2^a+1)N−2^(a+1)D

has 2-adic valuation exactly W: its two terms have distinct valuations W and a+1. Thus X≠0, |X|≥2^W≥2^k. Since D≤M_k^k,

    |F(S)−C|=|X|/((2^a+1)D)≥2^k/((2^a+1)M_k^k).

This completes the induction for ALL finite prime sets, without any numerical prime cutoff.

## Step 2: factorial majorant

Put B₀=2 and B_k=kB_(k−1)+a+1+2k. We show η_k≥2^(−B_k). At k=0, η₀=(2^a−1)/(2^a+1)≥1/3>1/4. Inductively, η_(k−1)≤1 and η_(k−1)≥2^(−B_(k−1)) imply

    M_k=ceil(2C/η_(k−1))≤ceil(4/η_(k−1))
       ≤5/η_(k−1)≤5*2^B_(k−1)<2^(B_(k−1)+3).

The second argument defining η_k is >2^(−B_k); the first is ≥2^(−B_(k−1)−1)≥2^(−B_k). Therefore η_k≥2^(−B_k).

Solving B_k exactly yields

    B_k/k! = 2 + (a+1)Σ_(j=1)^k 1/j! + 2Σ_(j=1)^k 1/(j−1)!.

For j≥3, j!≥6*4^(j−3). Hence the full positive series E=Σ_(j=0)^∞1/j! is bounded by

    E≤1+1+1/2+(1/6)/(1−1/4)=49/18<11/4.

Consequently B_a/a! < (a+3)(11/4)−a+1=(7a+37)/4. For a≥5, this is ≤2a+8. For a=1,2,3,4, the exact B_a are 6,21,82,381, below (2a+8)a!=10,24,84,384. Therefore universally,

    η_a≥2^(−B_a)>2^(−(2a+8)a!).

## Step 3: original balance and conclusion

Take v₂ of (E). As 2^a+1 is odd and v₂(5^e+1)=1, W(P)=a and |P|≤a. Normalizing (E):

    C=(1+5^(−e))F(P),    C−F(P)=C/(5^e+1).

Let H=(2a+8)a! (even). The uniform rational gap gives

    5^e+1≤C/η_a<2^(H+1).

Since 5^e>4^e=2^(2e), we have 2e<H+1. Because e is an integer and H is even, e≤H/2=(a+4)a!, as claimed.

## Effective finiteness with k FIXED; still not original H2

The independently justified PR #34 bound is a≤A(k)=5*2^k k! for k=|P|≥1. This note gives e≤E(k)=(A(k)+4)A(k)!. Every ordinary supported prime either divides 2^a+1 or 5^e+1, or is a descending successor (q|p+1 means q<p), so all p∈P are ≤M(k)=max(2^A(k)+1,5^E(k)+1). Thus

    n ≤ 2^A(k) 5^E(k) M(k)^k.

This is an explicit but astronomically large effective bound **conditional on fixing k**, consistent with classical fixed-component finiteness (Subbarao–Warren 1966, Theorem 4). No absolute k bound for all actual H2 candidates has been established.

## Reproducibility

Independent stdlib exact arithmetic: diagnostics/erdos1052_factorial_five_exponent.py checks B_a<(2a+8)a! for 1≤a≤100, compares exact earlier Fraction bounds for 1≤a≤6 and reconstructs the known positive controls 60,87360,146361946186458562560000 via full source/successor closure. This is a finite regression check, not a substitute for the above all-primes induction. No new Lean kernel acceptance and no completed Actions run are claimed.

Sources:
- Official ancestor: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
- Earlier PR #38: https://github.com/miracleyacchi-lab/open-math-agents/pull/38
- Subbarao–Warren Theorem 4: https://doi.org/10.4153/CMB-1966-018-4
- Graham (1989): https://www.fq.math.ca/Scanned/27-4/graham.pdf
