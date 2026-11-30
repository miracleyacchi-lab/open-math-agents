# Complete binary sources with at most two leaves

2026-11-30. Continuation of the single-solution H2 attack.

## Result and scope

There is a uniform structural theorem, stronger than a finite search:

> **Two-leaf source theorem.** Let a≥1. Completely expand every ordinary
> prime factor of 2^a+1 by replacing p with the prime factors of p+1,
> stopping at 2 and 5. Suppose no ordinary prime is visited twice, including
> multiplicity within a source or successor. If the resulting forest has
> at most two leaves, then
> 
> \[
> \boxed{a\in\{1,2,6,10\}.}
> \]

All four values really have such a complete binary forest. No five source,
bound on e, or stopping-budget inequality is assumed in this theorem.

Consequently, every exact solution E(a,e,P) with e≥2 and 8∤e has **at least
three binary leaves**. In particular the original H2 has L₂≥3.

The proof uses a genuinely uniform local branch obstruction: a complete
Aurifeuillean half that is a single prime cannot support an unbranched
successor component once its parameter is large. All four parameter residue
classes are covered by identities and short forced chains. This is not a
list of isolated excluded exponents.

This does **not** establish an absolute bound on a for arbitrary leaf count,
nor the proposed quarter-power compression. The theorem is a complete
classification of the next finite structural class after PR44's one-leaf
result. The proofs below are mathematical; the accompanying Python checks
verify exact identities and finite controls, not the universal theorem by
enumeration. Separate Lean work on local arithmetic kernels is being done
by the parent team.

## 1. Definitions and elementary forest facts

An ordinary prime means a prime other than 2 and 5. In the complete closure
of a positive integer, every ordinary prime occurrence p generates the
ordinary prime occurrences in p+1. The process terminates because every
ordinary child is strictly smaller than p.

Assume ordinary visit multiplicities are all ≤1. Then the closure is a
forest, with roots the ordinary source factors and edges p→q for q∣p+1.
Write L for the number of leaves and r for the number of roots. Then

\[
r\le L,\qquad
L-r=\sum_{p:\,d(p)\ge2}(d(p)-1).
\]

In particular, if L=r, every component is a chain: at each vertex the
ordinary part of p+1 is either 1 or a single prime. A composite ordinary
part forces a branch or repeated ordinary supply.

The following existing source boundary bound is useful supplementary
information, but is **not a dependency of the classification below**:

\[
c=v_5(2^a+1)\le2. \tag{1}
\]

For completeness: c≥3 forces a to be an odd multiple of 50 (by LTE, or
the order of 2 modulo125). Hence 2^50+1∣2^a+1. Both41 and101 divide2^50+1,
but41+1 and101+1 each supply3, contradicting unique ordinary supply.
This is the existing PR41 argument, and works for the binary source alone.

## 2. Odd binary exponents

> **Lemma.** If a is odd and a>1, a collision-free complete binary source
> has at least three leaves.

Proof. The source contains3. It occurs exactly once and its component is
the leaf {3}. If L≤2, at most one further ordinary source root q is allowed.
Also5∤2^a+1. There must be a further root unless a=1. Consequently

\[
2^a+1=3q,
\]

where q is a prime distinct from3. No ordinary vertex other than3 may be
2mod3: its successor would supply3 again. Thus q≡1mod3, and every ordinary
child of q also is1mod3.

But, for odd a≥3,

\[
q+1=(2^a+4)/3,
\qquad v_2(q+1)=2,
\qquad5\nmid q+1.
\]

The last assertion follows from2^a≡2 or3mod5. The factorization of q+1
therefore has the form4 times a product of primes all1mod3. It is1mod3.
This contradicts q+1≡2mod3. □

This argument also excludes a=3 immediately by the repeated source factor3.

## 3. Binary exponents divisible by four

> **Lemma.** If4∣a and a>0, a collision-free complete binary source has at
> least three leaves.

Proof. Here c=0. Every root g satisfies g≡1mod8. Indeed, if
a=2^t s with t≥2 and s odd, ord_g(2) divides2a but not a, so its2-adic
valuation is t+1≥3. The order divides g−1.

Suppose L≤2.

If there is one root, it is g=2^a+1. Its successor is

\[
g+1=2(2^{a-1}+1).
\]

Its complete descendant forest is exactly the ordinary closure of the
odd-exponent source2^{a−1}+1. It has the same leaves as the original
component, so Section2 gives a contradiction.

If there are two roots, both components are chains. Their product
2^a+1 is2mod3, and neither is3. Therefore one root g is2mod3. Its successor
contains3; since the component is unary and g≡1mod8, it must have

\[
g+1=2\cdot5^t\cdot3.
\]

But6·5^t−1≡5mod8 for every t, contradicting g≡1mod8. □

## 4. Aurifeuillean split when a=2s, s odd

Write s=2m+1 and x=2^m. The exact coprime factorization is

\[
2^{2s}+1=A_-(s)A_+(s),
\qquad
A_\pm(s)=2x^2\pm2x+1. \tag{2}
\]

Their gcd is1: a common odd divisor divides their difference4x, a power
of2. Exactly one half contains5. The half not containing5 is selected by

| m mod4 | x mod5 | Half not divisible by5 |
|---|---|---|
|0|1|A₋|
|1|2|A₊|
|2|4|A₊|
|3|3|A₋|

Both halves have an ordinary root by a direct estimate, without the
supplementary bound(1). LTE gives

\[
c=v_5(2^{2s}+1)=1+v_5(s),\qquad
5^c\le5s=5(2m+1)<A_-(s)\le A_+(s)\quad(m\ge3). \tag{2a}
\]

For the strict inequality, the base m=3 is35<113. If
\(B_m=2^{2m+1}-2^{m+1}+1\), then
\(B_{m+1}-2B_m=2^{2m+2}-1>0\), whereas
\(5(2m+3)\le2\cdot5(2m+1)\) for m≥1. Induction proves(2a).
Since each half is odd and larger than the entire available power of5,
neither half can consist only of stopping primes.

If L≤2, there are exactly two roots, one per
half, and both complete components are chains. In particular, the half
not containing5 is itself a prime g.

It remains to show that this prime cannot have a unary complete component.
The next four cases cover every m≥3.

## 5. Uniform branch obstruction for the uncharged Aurifeuillean half

### 5.1 Plus half, m≡2mod4

Here m is even. Put y=2^{m/2}, so x=y². Then

\[
g+1=2(x^2+x+1)
=2(y^2+y+1)(y^2-y+1). \tag{3}
\]

Both parenthesized factors are odd integers greater than1 and neither is
divisible by5. Thus the ordinary part is composite. The root cannot have
a collision-free unary component.

### 5.2 Minus half, m≡3mod4

Here m is odd and m≥3. Then

\[
g+1=2(x^2-x+1).
\]

The parenthesized factor is odd, greater than3, divisible by3 because
x≡−1mod3, and not divisible by5 (x≡3mod5). Again the ordinary part is
composite, so a unary collision-free component is impossible.

### 5.3 Plus half, m≡1mod4, m≥5

Set Z=x²+x. Here x≡0mod32, x≡2mod5, x≡−1mod3. If the complete component
were unary, it would force the following candidate vertices in order:

\[
g=2Z+1,\quad
q=Z+1,\quad
r=(Z+2)/2,\quad
u=(Z+4)/20,\quad
v=(Z+24)/40. \tag{4}
\]

These are the **actual** ordinary parts of successive successors, since

\[
g+1=2q,\quad q+1=2r,\quad r+1=10u,\quad u+1=2v. \tag{5}
\]

There is no hidden2 or5 in the displayed ordinary parts. To see this,
x=2+5z gives Z≡6mod25. Hence Z+4≡10mod25 and Z+24≡5mod25, so their
5-adic valuations are exactly1. The2-adic valuations of Z+2,Z+4,Z+24 are
exactly1,2,3 because32∣x.

But3∣v and v>3. Also v is odd and5∤v. Thus v is composite, contrary to
the assumed unary collision-free component. A branch or repeated ordinary
supply occurs within these four actual successor transitions.

An equivalent polynomial certificate has no valuation notation. Since
m=4k+1,k≥1, one has x≡32mod480:16^(k−1)≡1mod15, so
2·16^k−32=32(16^(k−1)−1) is divisible by480.
Write x=480z+32 with z≥0. Then

\[
\begin{aligned}
q&=230400z^2+31200z+1057,\\
r&=115200z^2+15600z+529,\\
u&=11520z^2+1560z+53,\\
v&=5760z^2+780z+27=3(1920z^2+260z+9).
\end{aligned}
\]

All four are odd and coprime to5, all successor identities hold, and the
last one is a proper multiple of3. This is a uniform polynomial family,
not a finite search over m.

### 5.4 Minus half, m≡0mod4

Here m≥4 and x≡1mod5. The first ordinary child would be

\[
q_0=x^2-x+1.
\]

For0≤j≤m−1 define

\[
q_j=\frac{x^2-x}{2^j}+1.
\]

For j≤m−2, q_j+1=2q_{j+1}, with q_{j+1} odd and q_j≡1mod5. Thus no5
charge or large2 charge can interrupt this forced unary path. At its end,
q_{m−1}=2^{m+1}−1 is a pure binary leaf.

If5∣m, set y=2^{m/5}. The first child is already composite:

\[
q_0=y^{10}-y^5+1
=(y^2-y+1)(y^8+y^7-y^5-y^4-y^3+y+1). \tag{6}
\]

Both factors exceed1 for y≥2.

If5∤m, the following complete table finds an actual forced q_j divisible
by11. It uses the period10 of powers of2mod11.

| m mod10 | x mod11 | x(x−1) mod11 | j with11∣q_j |
|---|---|---|---|
|2|4|1|5|
|4|5|9|1|
|6|9|6|4|
|8|3|6|4|

For multiples of4 in each row, j≤m−1. Moreover
q_j≥q_{m−1}=2^{m+1}−1>11, so q_j is composite.
Therefore the component cannot remain a unary prime path. This proof
uses at most the six candidates q₀,…,q₅, in addition to g; it does not
assume a budget bound or an abundance estimate F<2.

### Consequence

Every possible uncharged prime half for s≥7 forces a branch or repeated
ordinary supply. Under collision-free closure, its component has at least
two leaves. The other complete half has a distinct ordinary root and at
least one distinct leaf. Source uniqueness prevents sharing these leaves.
Thus the full binary source has at least three leaves.

This is a concrete instance of the requested no-reuse mechanism: the
branch is inside an actual source component, and the partner's leaf
cannot be counted again in it.

## 6. Completing the source classification

Sections2–3 exclude odd a>1 and4∣a when L≤2. Sections4–5 exclude
a=2s with odd s≥7. The remaining positive exponents are1,2,6,10, whose
complete binary closures are

| a | Source | Complete ordinary forest | Leaves |
|---|---|---|---|
|1|3|{3}|{3}|
|2|5|empty|empty|
|6|5·13|13→7|{7}|
|10|25·41|41→3,7|{3,7}|

This proves the two-leaf source theorem, in both directions.

## 7. Consequence for one actual H2 solution

Retain the original exact balance and its complete source partition.
The source exponent a=1 is impossible because its binary closure already
uses v₂(3+1)=2>a.

For a=2 or6, the exchange variables satisfy X=1,Y=2. For a=10,
D₂={41,3,7}, H=6,T=0,c=2, so X=2,Y=4.

Now use only e≥2 and8∤e, both weaker than the original H2 conditions.

- If e is odd,3 is a five-source root. For a=10 this duplicates the3
  supplied by41+1. For a=2,6 its cost2 exhausts all of Y, so D₅={3},
  forcing5^e+1=6 and e=1, a contradiction.
- If e≡2mod4,13→7 lies in the five-source closure and costs1+3=4
  binary units. This exceeds Y=2 at a=2,6. At a=10,7 is already supplied
  in D₂, another collision.
- If e≡4mod8,313→157→79 lies in the five-source closure, with binary
  cost1+1+4=6. This exceeds every remaining Y≤4.

The three cases exhaust8∤e. Hence every original H2 solution satisfies

\[
\boxed{L_2\ge3.}
\]

This is a uniform finite-structure exclusion, not an absolute upper bound
on a. For L₂≥3, a source half may have several roots, or its forced
branch may consume one already available leaf. Iterating the local
obstruction without controlling those new branches would still reuse
the same resource. That is the unresolved general compression problem.

## 8. Verification and provenance

`source_arithmetic_check.py` checks all small modular tables, polynomial
identities, the forced paths, the four exact small source closures, and
the known complete source controls through a=120. It also checks examples
where a half is composite, to keep the atomic-half hypothesis explicit.

The complete proof above is independent of any unproved prime-distribution
statement. In particular, it does not assume that all cyclotomic factors
are prime, that partial roots exhaust a source, or that a residual
integer's factors belong to P.

Prior sources:

- [PR41](https://github.com/miracleyacchi-lab/open-math-agents/pull/41): the
  supplementary c≤2 result. The classification instead uses the direct LTE
  inequality(2a), suggested during the independent audit of this turn.
- [PR43](https://github.com/miracleyacchi-lab/open-math-agents/pull/43): complete
  source exchange variables X,Y and forced five-source components.
- [PR44](https://github.com/miracleyacchi-lab/open-math-agents/pull/44): earlier
  one-leaf classification, which this two-leaf theorem extends.
- [PR48](https://github.com/miracleyacchi-lab/open-math-agents/pull/48), Section11:
  pure Φ₆ source analysis using11 and a cyclotomic factorization. Section5.4
  specializes that idea to a forced unary component, removes its F<2
  premise, and gives the short top-down residue table.
- The plus-chain polynomial obstruction was found by the parent agent
  during this continuation. The source classification and all-case
  assembly were developed in collaboration in this turn.

No literature-wide priority or full Lean acceptance of this graph theorem
is claimed here.
