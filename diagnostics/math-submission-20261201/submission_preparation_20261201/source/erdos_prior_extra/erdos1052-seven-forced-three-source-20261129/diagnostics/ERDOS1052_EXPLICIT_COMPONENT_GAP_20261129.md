# Erdős 1052 H2: an explicit dyadic bound conditional on odd-component count

**29 November 2026. Research-only; the original H2 remains OPEN.** This continues the compactness reduction in PR #33. It provides an explicit rational recursion for the abundance gap, not an unconditional bound on the number of odd components.

## Theorem

Let e >= 1 and S be a finite set of k **distinct odd primes**, excluding 5. Define

    H(e,S) = (1+5^(-e)) * product_(p in S) (1+1/p).

Define exact rational constants, for every k >= 1:

    delta_0 = 4/5
    M_k = ceil(4 / delta_(k-1))
    delta_k = min(delta_(k-1)/2, 1/(4 * M_k^(2*k))).

**Uniform explicit gap:** for all e >= 1 and every S of k elements, regardless of how large e and the primes become,

    abs(H(e,S) - 2) >= delta_k > 0.

If the original sole-repeated-five unitary-perfect identity holds,

    (2^a+1)(5^e+1) product_(p in S) (p+1)
      = 2^(a+1) 5^e product_(p in S) p,

then H(e,S) = 2 - 2/(2^a+1), and if |S| <= K, its strict-decreasing gap sequence implies

    2^a + 1 <= 2 / delta_K
    a <= floor(log2(floor(2 / delta_K) - 1)) =: A(K).

The **unproved** issue is the existence of one fixed K bounding |S| for all actual H2 candidates. This theorem does not prove that K exists.

## Proof by induction, including all unbounded exponents

For k=0, H(e,empty)=1+5^(-e) <= 6/5, hence distance from 2 is at least 4/5.

For k>=1 choose the largest prime p in S and let T=S without p and J=H(e,T). By induction, J <= 2-d or J >= 2+d, where d=delta_(k-1).

If J >= 2+d then H=J(1+1/p) >= 2+d. Otherwise J <= 2-d. If p>=M_k, then H=J+J/p <= 2-d+2/M_k <= 2-d/2.

It remains to treat p<M_k. Every prime in S is then <= M_k. Put D=product_(r in S) r <= M_k^k and G=product_(r in S)(r+1)/r.

First, **G cannot equal 2**: otherwise product(r+1)=2*product(r). The largest odd prime p of S divides the RHS but not any factor on the LHS, since r+1<p for every other r in S and p does not divide p+1. Therefore |G-2|>=1/D>=1/M_k^k.

If G>2, then H>G>=2+1/M_k^k.

Suppose G<2. If 5^e>4*M_k^k, then

    H = G+G/5^e
      < (2-1/M_k^k) + 2/(4*M_k^k)
      = 2 - 1/(2*M_k^k).

Finally, if 5^e<=4*M_k^k, the difference H-2 has denominator 5^e*D<=4*M_k^(2*k). Its numerator is a **nonzero integer**. Indeed H=2 would require

    (5^e+1) product(r+1)=2*5^e product(r).

Since k>=1 and all r are odd, the LHS is divisible by 4, while the RHS is 2 modulo 4, impossible. Thus |H-2|>=1/(4*M_k^(2*k)).

All cases give |H-2|>=delta_k. Induction proves the theorem. Because delta_k decreases, the same delta_K controls all |S|<=K. The displayed A(K) follows from the *exact* normalized unitary-perfect identity.

This is a proof for every e and for **unbounded primes**, not a finite residue sieve. It is intentionally conservative. Better constants can be derived for particular K and e>=41.

## Reproducibility and observed exact results

The standard-library-only Python script diagnostics/erdos1052_explicit_component_gap.py verifies the exact recurrence and tests 68,156 rational cases (e=1..11; subsets of at most 4 eligible odd primes <80). No floating-point arithmetic is used for the assertions.

    K=0   delta=4/5                            A=0
    K=1   delta=1/100                          A=7
    K=2   delta=1/102400000000                 A=37
    K=3   delta=1/(4*409600000000^6)          A=234
    K=4                                       A=1886
    K=5                                       A=18879

Those finite checks are regression tests, not the proof of the infinite assertion. No Lean kernel verification for this theorem is asserted. The previously established stronger bound for e>=41, |S|<=6 (a<=8) remains preferable when those extra hypotheses apply.

## Source / status

The official, immutable H2 target is the bounded dyadic exponent under the special repeated-five assumptions, e>=41, 8 not dividing e, and further published congruence conditions. Nothing in this note changes the upstream statement or asserts the original open problem solved.

Official Lean ancestor:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean

Earlier structural reduction: https://github.com/miracleyacchi-lab/open-math-agents/pull/33

Erdős problem: https://www.erdosproblems.com/1052
