# Erdős 1052 H2: exceptional 3-parent in the even-even branch

2026-11-29. **Research-only; original H2 remains OPEN.** This note uses the unchanged exact balance and assumes 3 is supported; the earlier proof that 3 is forced is a separate research prerequisite (not a new Lean-kernel theorem here).

## Theorem: source-parent dichotomy

Let a,e≥2 both be even. Let P be a finite set of distinct odd primes excluding 5, assume 3∈P, and assume the unchanged balance

    (2^a+1)(5^e+1)∏_(p∈P)(p+1)=2^(a+1)5^e∏_(p∈P)p. (E)

Since 3 divides neither source, the right-hand side has exactly one factor 3, so a unique supported b≡2(mod3) has 3|b+1 and v₃(b+1)=1. All members of P except 3,b are 1(mod3).

Set τ=v₅(2^a+1). Each ordinary odd prime divisor of any source appears once, by comparing prime valuations of (E). Factoring the odd number 2^a+1 modulo 3 shows

    -1 ≡ (-1)^(τ+1_{b|2^a+1}) (mod3).

Thus

    b|2^a+1  iff  τ even.                                       (D)

Also b does not divide 5^e+1: its odd part (5^e+1)/2 is 1(mod3), whereas a factor b≡-1(mod3) and all other possible ordinary odd factors being 1(mod3) would make it -1(mod3).

If τ is even, b is a dyadic SOURCE root and has no supported parent. If τ is odd, b divides neither source and has exactly one supported larger parent r such that b|r+1. By LTE,

    τ=0                   if 4|a,
    τ=1+v₅(a/2)          if a≡2(mod4).

Hence a,e both even have three cases:
(1) 4|a ⇒ τ=0 ⇒ b is a dyadic source;
(2) a≡2(mod4) and v₅(a/2) odd ⇒ τ even ⇒ b is a dyadic source;
(3) a≡2(mod4) and v₅(a/2) even ⇒ τ odd ⇒ b has one larger parent.

Known positive control: the fifth unitary-perfect number with (a,e)=(18,4) has τ=1, b=11 and parent r=109, with 109+1=2·5·11.

## Further local restrictions

In the τ odd case the unique parent r of b is 1(mod3). The factor b≡-1(mod3) appears exactly once in r+1; all other odd factors except 5 are 1(mod3). Since r+1≡-1(mod3),

    v₂(r+1)+v₅(r+1) is EVEN.                                (P)

If also r≡1(mod4), v₂(r+1)=1 and v₅(r+1) is odd, hence r≡49(mod60) by CRT. The known parent 109 passes.

In the τ even case b|2^a+1. Multiplicative-order divisibility gives

    2^(v₂(a)+1)|b−1,    v₂(b+1)=1.                            (O)

Because v₃(b+1)=1 and all remaining ordinary factors of b+1 are 1(mod3), reduction of (b+1)/6 mod3 yields

    b≡2(mod9) iff v₅(b+1) odd;
    b≡5(mod9) iff v₅(b+1) even.                             (R)

If 4|a then b≡1(mod8) and b≡2(mod3), so b≡41 or65(mod72). In the 65(mod72) case, v₅(b+1) must be odd and positive. Example: 641≡65(mod72) but 5∤642, so it cannot serve as the unique supported exceptional dyadic root.

## Quantitative consequence for the ORIGINAL H2

The exact unchanged upstream H2 prohibits t=v₂(a) in
{2,3,...,19,21,22,23,25,...,32}. Thus, under H2 and 4|a, t is in

    {20,24} ∪ {33,34,35,...}.

Here τ=0, and b is a dyadic source. By (O) b=1+2^(t+1)u for some positive integer u. As b≡2(mod3):

* If t=20 or 24, 2^(t+1)≡-1(mod3), so u≡2(mod3). The first u=2 gives b=1+2^(t+2), which is divisible by 5 because t+2≡2(mod4). Since b is prime and not 5, u≥5; hence b≥1+5·2^21=10,485,761. Equality is composite because 11 divides 1+5·2^21 (2^21≡2 mod11).
* If t≥33, b≥1+2^(t+1)≥1+2^34>10,485,761.

Therefore every hypothetical H2 candidate with 4|a and 3∈P has

    b > 10,485,761 > 10^7.                                 (H2-B)

This is an unconditional-on-exponent-size NECESSARY restriction under the hypotheses, but **NOT a proof that 4|a is impossible**, nor the required absolute upper bound on a.

In particular every prefix B≤10^7 of a hypothetical 4|a H2 support must treat the small prime 3 as having an EXTERNAL parent; an internally sourced finite forest model is invalid in this branch.

## Reproducibility and honesty

The companion standalone Python standard-library script in diagnostics/erdos1052_even_even_bad_source_audit.py verifies exact dyadic source parities for even 2≤a≤40 by trial division, the genuine fifth UPN control, the original H2 dyadic-index table, CRT and composite-threshold checks, and failure controls a=4 (17+1 divisible9) and a=32 (641→107→3). It runs under Python -I and emits ERDOS1052_EVEN_EVEN_BAD_SOURCE_DICHOTOMY_EXACT_AUDIT_ACCEPTED. Finite checks are not the proof of the universal lemmas; the mathematical argument above supplies that.

No Lean-kernel acceptance of this new lemma, H2 solved-claim, or global dyadic exponent bound is asserted.

Original upstream H2: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean

Prior work: https://github.com/miracleyacchi-lab/open-math-agents/pull/39 and https://github.com/miracleyacchi-lab/open-math-agents/pull/27


## Corrected mod-3 identity (the exact missing sign)

For any positive X not divisible by 3, if every prime factor of X other than 2,5,b is 1(mod3) and b≡2(mod3), then

    X ≡ (-1)^(v₂(X)+v₅(X)+v_b(X))   (mod3).

Thus the formula that omits v_b(X) does **not** apply in the even-even branch when b|X. This is exactly why a proposed parity-orthogonality argument can fail there.

## Corollary: a forced escaping 3-parent in an unbounded dyadic-layer limit

Suppose hypothetical ACTUAL H2 solutions exist with 4|a_j and t_j=v₂(a_j)→∞. Their unique 3-parents b_j necessarily satisfy b_j≥2^(t_j+1)+1→∞ by (O). In any diagonal limit prime support S (as in PR #39), 3 belongs to S but **no fixed supported prime** is a predecessor of 3. Both exponents are even, so neither source term is divisible by 3. Thus the escaped-parent defect in the PR #39 profinite limit relation has the explicit value

    γ(3)=1.

This is a genuine NECESSARY feature of such a hypothetical unbounded sequence, not an exclusion of it. In particular, a proposed finite-prefix proof that incorrectly insists on γ(3)=0 cannot rule out the difficult v₂(a)→∞ branch. A global bound on all realizable escaped-parent configurations or on t itself would still be required to prove H2.

## 2026-11-29 cross-source audit: a proposed shortcut is invalid

The conjectured unconditional rule b|5^e+1 for even e is FALSE. In fact the source/parent dichotomy above proves the **opposite** under the exact balance: b never divides 5^e+1. The missing point is the prime 2: for even e, 5^e+1≡2(mod12) and its odd cofactor (5^e+1)/2≡1(mod3). Exact ordinary prime ownership and uniqueness of b then imply no odd source factor can be 2(mod3). Every odd q|5^e+1 is additionally 1(mod4), hence q≡1(mod12).

More precisely, for each odd source prime q|5^e+1, v₂(q+1)=1, and the only possible exceptional odd factor of q+1 is b. Reducing q+1 modulo3 gives

    b|q+1  iff  v₅(q+1) is odd.

At most one such q exists. When τ=v₅(2^a+1) is even, b is already a dyadic source, so **all** such q have EVEN v₅(q+1). When τ=1, the single possible exceptional q is the 5-side SOURCE parent of b, not b itself; alternatively b may have a larger parent elsewhere in the support. The known fifth unitary-perfect n=2^18·5^4·3·7·11·13·19·37·79·109·157·313 has b=11 parent 109, not a 5-source factor (5^4+1=2·313).

Therefore neither 4|a nor τ=2 is eliminated by a b² source/source collision, and τ=1 is NOT the sole surviving even-even case. The full source-root congruence proof and exact audit are appended to ERDOS1052_H2_FERMAT_ROOT_RIGIDITY_20261129.md in this research branch. Original H2 remains open.
