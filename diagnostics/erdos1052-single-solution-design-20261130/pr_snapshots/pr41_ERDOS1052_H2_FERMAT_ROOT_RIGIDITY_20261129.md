# Erdős 1052 H2 — Fermat-root locking and a uniform 5-adic source bound

Research-only, 2026-11-29. The immutable official H2 asks for a UNIVERSAL upper bound on a=v₂(n), which remains **OPEN**. This is a general, source-structural necessary condition under the ORIGINAL balance; neither the original theorem nor its premises have been changed.

## Balance and unique ordinary prime ownership

For a,e≥1 and P a finite set of pairwise distinct odd primes other than 5, assume

    (2^a+1)(5^e+1) Π_(p∈P)(p+1) = 2^(a+1)5^e Π_(p∈P)p.   (E)

Every prime q other than 2,5 occurs at most once, counting its valuation across both sources and all successors p+1, since the RHS contains q to exponent ≤1. Thus if q divides a source it occurs in P; no two supported primes can be 2(mod3) (each would supply another 3 through p+1).

## Theorem A: for 4|a, the unique 3-parent is LOCKED to a Fermat number

Write a=2^t u, t=v₂(a)≥2 and u odd, F_t=2^(2^t)+1. As u is odd, F_t|2^a+1. For t≥2, F_t is odd, F_t≡2(mod3), F_t≡2(mod5). By ordinary-prime uniqueness, F_t is squarefree and all its prime factors belong to P. Since F_t≡2(mod3), it has an odd number of factors 2(mod3), but no more than one is possible, else their successors both contain 3. Therefore it has EXACTLY ONE such prime b_t. It is the unique supported 3-parent (v₃(b_t+1)=1), and 3∈P automatically; e is even (otherwise 5^e+1 also contains3). In particular **b_t depends only on t**, not on u.

For every prime q|F_t, 2^(2^t)≡−1(modq), hence ord_q(2)=2^(t+1) EXACTLY and q≡1(mod 2^(t+1)). Also gcd(u,F_t)=1: if a prime q divides u and F_t, the odd-power quotient (x^u+1)/(x+1), x=2^(2^t)≡−1(modq), is ≡u≡0(modq), whence q²|2^a+1, contradicting ordinary-prime uniqueness.

Distinct Fermat numbers are pairwise coprime, via Π_(j<t)F_j=F_t−2. Therefore any sequence of genuine 4|a solutions with fixed t has the SAME fixed b_t. If t tends to infinity, b_t≥2^(t+1)+1 tends to infinity. This makes the "escaped predecessor of 3" in draft PR #39 occur precisely in the t→∞ subcase of a 4|a sequence after the usual fixed/diverging t subsequence split, not in the constant-t subcase.

## Theorem B: GLOBAL uniform absolute bound v₅(2^a+1)≤2

This holds for EVERY exact solution (E), for ALL a,e and all prime sizes. If a is odd or 4|a, 5 does not divide 2^a+1, and the 5-adic valuation is 0. Otherwise a=2u with u odd, and classical LTE gives

    τ=v₅(2^a+1)=1+v₅(u).

Suppose τ≥3. Then 25|u, so a=50v with v odd. Thus 2^50+1 divides 2^a+1. Two DISTINCT primes 41 and 101 divide 2^50+1 (check 2^50≡−1 modulo 41 and 101). Both primes are 2(mod3), both belong to P, and each successor (41+1=42 and 101+1=102) has a factor 3. That would put 3² on the LHS of (E), but the RHS contains 3 at most once. Contradiction.

    v₅(2^a+1) ≤ 2    for every actual balanced solution.     (V)

Thus every H2 candidate with e≥41 has the full all-parity budget

    Σ_(p∈P)v₅(p+1) = e−v₅(2^a+1) ≥ e−2 ≥ 39.

The budget is a SUM OF VALUATIONS, not a lower bound of 39 different primes. Formula (V) by itself does not bound a.

## Theorem C: a≡2(mod4) classification, H2 consequences

Write a=2u with u odd. Theorem B forces v₅(u)∈{0,1}.

- If v₅(u)=0 then τ=1. Under even e and 3∈P, the unique 2(mod3) prime b is not a source of 2^a+1: that odd source is 2(mod3) and already has a single factor5≡2(mod3). It cannot divide 5^e+1 either (the odd part of that source is 1(mod3)). Hence b has exactly one supported larger predecessor.
- If v₅(u)=1 then a=10v, v odd and 5∤v. Since 2^10+1=5²·41 divides 2^a+1, 41∈P and is the unique 2(mod3) prime, and its successor 42 supplies 3 and 7. The exponent e must be even. Squarefree ordinary source ownership also forces 41∤v. Under original H2, 8∤e; if e≡2(mod4), 13 divides 5^e+1 and 13→7 duplicates 41→7. Therefore the only allowed H2 e-class here is

      e≡4(mod8), τ=2, b=41.

If e is odd, 3 is sourced from 5^e+1 and cannot also come from 41+1, so τ=2 is impossible, consistent with the previously accepted odd-e τ=1 lemma.

For the 4|a Fermat-root case, H2 even e splits as e≡2(mod4) or e≡4(mod8). In the first class, 13 is sourced and 7 has parent13, so gcd(b_t+1,7·13)=1. In the second class, 313→157→79 is forced, so gcd(b_t+1,313·157·79)=1. These are necessary constraints on the one Fermat factor b_t, for arbitrarily large t.

## Reproducible independent arithmetic and limitations

The companion self-contained Python standard-library program verifies exact factor products and primality by trial division for F_2...F_6; confirms all factors have exact order 2^(t+1), and the unique bad-mod-3 factor; checks modular source lifting and two 3-supplying source primes (41 and 101) from 2^50+1. Their first few collisions are controls, not a claim that checking finitely many t solves anything.

The universal theorems above rest on (E), ordinary-prime uniqueness, elementary odd-power divisibility and LTE. No Lean-kernel validation or successful Actions run is asserted. No original solved claim; future work must exclude ALL unbounded t (or obtain a uniform a bound even with fixed t), respecting full source exhaustion and the 2/5-adic budgets.

Official pinned H2 source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean
Previous independent research: https://github.com/miracleyacchi-lab/open-math-agents/pull/40
Open problem: https://www.erdosproblems.com/1052


## Audited correction: even e does NOT force b into the five-source (2026-11-29)

A proposed shortcut asserted that 5^e+1≡2(mod3) for even e forces the exceptional odd prime b≡2(mod3) to divide 5^e+1, hence b² divides the product of the two source factors when b|2^a+1. **That inference is false**: 2 itself is congruent to 2(mod3).

For every even e≥2, the exact arithmetic is

    5^e+1 ≡ 2 (mod12),   v₂(5^e+1)=1,
    R_e=(5^e+1)/2 is odd and R_e≡1(mod3).

For instance 5²+1=2·13 and 5⁴+1=2·313, where both odd primes are 1(mod3). A genuine positive control is the fifth unitary-perfect number with a=18,e=4: b=11 is supplied by 109+1=2·5·11, while 11 divides NEITHER source.

**Correct theorem for EVERY even-e exact balance:** all odd primes q dividing 5^e+1 satisfy

    q≡1(mod12).                                              (F1)

Proof: ordinary odd source valuations are each exactly one; any such source q belongs to P. An odd prime q|5^e+1 satisfies q≡1(mod4), since (5^(e/2))²≡−1(modq) gives an element of order four. The product R_e≡1(mod3) has an EVEN number of odd prime factors ≡2(mod3), counted with multiplicity. Exact ordinary-prime uniqueness allows at most ONE such factor globally among P. It follows that R_e has NONE, so every q≡1(mod3) too, proving q≡1(mod12).

Therefore the unique bad-mod-three supported prime b in the even-even case NEVER divides 5^e+1. In particular there is **no proposed b² cross-source contradiction**, no proof eliminating 4|a, and the τ∈{0,1,2} classification above remains necessary.

### Stronger 5-source-to-successor parity criterion

Let Q_e denote the odd prime divisors of 5^e+1. For every q∈Q_e, equation (F1) gives v₂(q+1)=1 and 3∤q+1. All odd prime successors of q other than the optional exceptional b are 1(mod3); b, if present, is 2(mod3), and can appear at most once. Reducing q+1≡2(mod3) gives

    1+v₅(q+1)+1_(b|q+1) ≡ 1 (mod2).

Consequently the EXACT equivalence (if a,e are both even) is

    b | (q+1)  ⇔  v₅(q+1) is ODD.                             (F2)

This means that b can occur as a SUCCESSOR of a 5-source prime q, but cannot be a direct 5-source prime. Moreover at most one q∈Q_e may have odd v₅(q+1). If τ=v₅(2^a+1) is even, b is a dyadic source with no predecessor, so

    τ∈{0,2}  ⇒  v₅(q+1) is EVEN for ALL q∈Q_e.                 (F3)

If τ=1, b is not a source, and at most one source root q can have odd v₅(q+1); when one exists it is the UNIQUE predecessor of b. There need not be such a 5-source predecessor: b may be parented by a dyadic-root descendant.

In the odd-a/even-e case 3 is already present in 2^a+1 and NO supported b≡2(mod3) is permitted. Therefore the same all-source even-valuation condition (F3) holds for EVERY q∈Q_e.

For all cases, the full sources must also satisfy gcd(2^a+1,5^e+1)=1 under exact ordinary-prime ownership. In the 4|a case, this implies gcd(F_t,5^e+1)=1, but does NOT force b to appear in both sources.

The accompanying exact arithmetic audit includes even e=2,4,6,8,10,12,14, a known genuine even-even positive control, and a prime source q=45289|5^34+1 with v₅(q+1)=1 and successor 647≡2(mod3). This last e=34 example is NOT a genuine H2 solution; it only illustrates that the odd-5-valuation/source-parent criterion is nonvacuous.

**Status:** (F1)–(F3) are mathematical consequences of the unchanged identity and are not a proof of the original H2, any global a-bound, or a Lean-accepted theorem. Never use the false assertion b|5^e+1 in a formalization.


### Application to the actual odd-a/even-e branch and an exact forbidden family

If a is odd and e even, then 3 divides the dyadic source 2^a+1 and occurs once, so NO prime p∈P can be 2(mod3). By (F2), every odd q|5^e+1 has even v₅(q+1). This is a genuinely global all-e necessary condition, not a prime scan.

As an independently checked consequence, let e=74s with s positive odd. The prime 9769 divides 5^74+1 because 5^74≡−1(mod9769). Odd-power divisibility forces 9769|5^e+1. The following four primes are checked by complete trial division:

    9769+1 = 2·5·977,
     977+1 = 2·3·163,
     163+1 = 4·41,
      41+1 = 2·3·7.

Source/successor closure forces 9769,977,163,41 all into P. Both 977 and 41 are 2(mod3), and both successor factors are divisible by 3, contradicting that the RHS of (E) has at most one factor 3. Therefore **e≠74s for every positive odd s**, with NO assumption on a parity. The seed e=74 passes the original H2's displayed e-only arithmetic filters; this is a genuine further source-closure obstruction, not a proof of the full H2.

This particular excluded exponent family is auxiliary. It does NOT replace the missing argument for a global upper bound on a. The key reusable theorem is (F1)–(F3), which applies to every even e and all source primes.
