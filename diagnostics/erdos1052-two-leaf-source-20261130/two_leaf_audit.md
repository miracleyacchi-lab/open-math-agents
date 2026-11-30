# Independent audit of the complete binary-source two-leaf classification

2026-11-30. This is an audit of a structural theorem, **not** an absolute bound for arbitrary leaf count and not the original H2 proof.

## Verdict

The proposed statement is correct under its exact assumptions:

> Let a≥1. Start from **all** ordinary prime factors of 2^a+1, stop at2 and5, and fully expand every ordinary prime p using all ordinary factors of p+1. Suppose every ordinary prime occurrence is unique throughout the source and expansion. If this complete forest has at most two leaves, then
> \[
> \boxed{a\in\{1,2,6,10\}.}
> \]

No bound on e, no abundance inequality F<2, and no H₂≤a assumption is needed for this source-only theorem. The two-source ExactBalance supplies these source assumptions when the theorem is applied to H2.

There is a useful strengthening of the internal step: for every m≥2, the 5-free Aurifeuillean factor of 2^(4m+2)+1 requires at least two leaves, or gives an ordinary-prime collision. When that factor itself is prime, one of the first six ordinary factor stages is forced nonprime. This is an actual bounded-depth branching/collision mechanism for this complete packet, not a postulated compression estimate.

## 1. A simplification eliminating the need for the earlier c≤2 exclusion

For a=4m+2, write n=2m+1, and c=v₅(2^a+1)=v₅(4^n+1). LTE gives

\[
c=1+v_5(n),\qquad 5^c\le5n=5(2m+1).
\]

Define

\[
A_\pm(m)=2^{2m+1}\pm2^{m+1}+1.
\]

They are coprime odd integers and their product is 2^(4m+2)+1. Exactly one is divisible by5. For every m≥3,

\[
A_-(m)>5(2m+1),\qquad A_+(m)>A_-(m).
\]

The base is A₋(3)=113>35. With x=2^m,

\[
A_-(m+1)=4A_-(m)+4x-3>4A_-(m),
\]

which proves the linear lower bound by induction.

Therefore both halves have an ordinary prime divisor for m≥3, even without using c≤2 or the 41,101 collision. This avoids introducing an unnecessary finite exclusion into the structural theorem. At m=2, A₋=25=5(2m+1), exactly the exceptional a=10 case.

## 2. Odd a

The source contains3 and has no factor5. Unique supply means3 occurs once as a source and never again. Every other vertex is therefore1 mod3: a vertex2 mod3 would supply3 again.

At most two leaves implies at most two source roots. If3 is the only root, 2^a+1=3 and a=1. Otherwise

\[
2^a+1=3q
\]

with q prime. For odd a>1, hence a≥3,

\[
q+1=(2^a+4)/3=4(2^{a-2}+1)/3.
\]

Thus v₂(q+1)=2 and v₅(q+1)=0. Since q≡1 mod3, q+1≡2 mod3. But its ordinary children all must be1 mod3, and its stopping part4 is1 mod3. This is a contradiction.

In fact this proves the stronger statement that a collision-free complete source with odd a>1 must have **at least three source roots**, not merely three leaves.

## 3. The case 4∣a

There is no factor5 in the source. Every source root g is1 mod8: ord_g(2) has 2-adic valuation v₂(a)+1≥3, so8∣g−1.

If there is a single source root, then g=2^a+1, and g+1=2(2^(a−1)+1). Its entire child forest is the complete ordinary forest of the odd-exponent source2^(a−1)+1. It has the same leaf count and no ordinary collisions. The odd case would force a−1=1, impossible when4∣a.

If there are two roots, each of their components has exactly one leaf and hence no branching. Because their product2^a+1 is2 mod3, at least one root g is2 mod3. Its only ordinary child must be3. Since v₂(g+1)=1,

\[
g+1=6\cdot5^t.
\]

The right-hand side is6 mod8 for every t, whereas g≡1 mod8 makes the left-hand side2 mod8. Contradiction.

Equivalently, any source root that is2 mod3 in this branch already forces a fork or a collision at its first ordinary factor stage.

## 4. The case a=4m+2, m≥3

Section1 shows that both coprime halves A₊,A₋ have ordinary roots. If the whole forest has at most two leaves, each half has exactly one ordinary root and that root has a unary component. The half not divisible by5 is therefore itself an ordinary prime g.

Put x=2^m. The exact formulas are

\[
A_+=2x^2+2x+1,\quad A_-=2x^2-2x+1,
\]

\[
A_++1=2\Phi_3(x),\qquad A_-+1=2\Phi_6(x).
\]

The 5-free half is A₊ for m≡1,2 mod4, and A₋ for m≡0,3 mod4.

### m≡2 mod4

Here g=A₊ and m is even. With y=2^(m/2),

\[
\Phi_3(2^m)=y^4+y^2+1
=(y^2+y+1)(y^2-y+1).
\]

Both factors exceed1 and are coprime. Their product is odd and prime to5. It cannot be the single ordinary child of g.

**Audit correction:** the shortcut “7 divides Φ₃(2^m) for all m≡2 mod4” is false, for example m=6. The exact polynomial factorization above is the valid argument.

### m≡3 mod4

Here g=A₋, and x≡−1 mod3, so Φ₆(x) is a multiple of3 larger than3. It is odd and prime to5. If it is not squarefree, source closure already fails; if squarefree, it has at least two distinct ordinary factors. Either case excludes a unary component.

### m≡1 mod4, m≥5

Here g=A₊ and x=480z+32 for some z≥0. The exact polynomial chain in `FourStepFork.lean` gives

\[
p_0=g,\quad p_0+1=2p_1,\quad p_1+1=2p_2,
\quad p_2+1=10p_3,\quad p_3+1=2p_4.
\]

All four p₁,...,p₄ are odd and prime to5, and

\[
p_4=3(1920z^2+260z+9)>3.
\]

If an earlier pᵢ is composite, the complete ordinary factorization already forks or collides. Otherwise each earlier pᵢ must be the unique child, and p₄ gives the fork/collision. No possible stopping factor2 or5 is hidden in pᵢ.

### m≡0 mod4, m≥4

Here g=A₋. Set

\[
q_j=(x^2-x)/2^j+1.
\]

Then g+1=2q₀, and q_j+1=2q_(j+1) whenever the next term is used. For j<m every q_j is odd, and every q_j is1 mod5 because x≡1 mod5. Thus these are exact ordinary factors; a composite one forces branching or a collision.

If5∣m, write y=2^(m/5). Then

\[
q_0=\Phi_6(y^5)=\Phi_6(y)\Phi_{30}(y)
\]

is composite. Explicitly the quotient is y⁸+y⁷−y⁵−y⁴−y³+y+1; multiplication verifies the divisibility. The divisor y²−y+1 is at least3 and strictly smaller than y¹⁰−y⁵+1 for y≥2, so the quotient is also greater than1.

Otherwise m mod10 lies in2,4,6,8, and the exact residue table is

| m mod10 | x²−x mod11 | j with 11∣q_j |
|---:|---:|---:|
|2|1|5|
|4|9|1|
|6|6|4|
|8|6|4|

This uses ord₁₁(2)=10. Under the additional m≡0 mod4, the smallest possible m in these four rows is respectively12,4,16,8. Thus j<m in every row. Moreover

\[
q_j\ge2^{m+1}-1\ge31>11,
\]

so the factor11 is proper.

The largest required index is j=5. Hence, when g is prime, branching or collision occurs among the first six ordinary factor stages, at a branching vertex no more than five edges below g. It cannot remain a unary component.

All four residue classes contradict the one-leaf requirement for the 5-free half.

## 5. Small exponents and exact classification

The remaining positive exponents are a=1,2,6,10. Their complete source forests are

| a | v₅(source) | ordinary vertices | leaves | H=Σv₂(p+1) | T=Σv₅(p+1) |
|---:|---:|---|---|---:|---:|
|1|0|{3}|{3}|2|0|
|2|1|∅|∅|0|0|
|6|1|{13,7}|{7}|4|0|
|10|2|{41,3,7}|{3,7}|6|0|

All are collision-free as binary sources. This proves the source-only classification, including the necessity and actual realization of all four exceptions.

## 6. Applying it to the literal full H2 hypotheses

For an exact balance, a=H+Y, where Y is the five-source total binary budget.

- a=1 is impossible because H=2>a.
- a=2 or6 gives Y=2. If e is odd, the five source contains3 and uses all Y=2 already; thus its entire ordinary forest is{3}, so5^e+1=6 and e=1. If e≡2 mod4, the source contains13→7, costing4 units. If e≡4 mod8, it contains313→157→79, costing6 units. The literal H2 excludes8∣e, so these cases cover all e and contradict e≥41 or Y=2.
- a=10 gives Y=4. Odd e causes3 to occur in both source forests. For e≡2 mod4, the five-source chain13→7 repeats the binary vertex7. For e≡4 mod8, the forced chain313→157→79 costs6>Y. Again8∣e is excluded by H2.

Therefore every actual solution of the original H2 hypotheses must have

\[
\boxed{L(D_2)\ge3.}
\]

This is a genuinely uniform structural exclusion of all at-most-two-leaf configurations, independent of a,e values. It is **not** an absolute upper bound on a: arbitrarily many leaves remain possible, and the previously proposed quarter-power compression is not proved by this theorem.

## 7. Controls and scope

`two_leaf_audit.py` checks the polynomial identities, all residue-table cases through m=1000, the precise stopping valuations in the four-step case, and the actual source closures through a=120 using the previously certified closure routine. The four at-most-two-leaf source controls are exactly1,2,6,10; the surviving complete sources18,22 have three leaves.

Finite controls are not substituted for the proof over all m. The proof above uses the exhaustive four-way residue split plus the explicit factorization and fixed-period residue witnesses.

This audit found no remaining mathematical gap in the source-only classification or its stated H2 corollary. Full Lean integration of the forest theorem is a separate task; `FourStepFork.lean` currently checks an arithmetic sublemma, not the entire classification.


## 8. Why the new bounded-depth fork does not yet iterate

The arithmetic obstruction is slightly stronger than a bounded edge depth. When the5-free half is prime and its ordinary factors remain unary up to the first forced fork, the total processed charge h+2t is at most6:

- m≡2 or3 mod4: the first ordinary cofactor is already composite; the root's stopping charge is1.
- m≡1 mod4: the four exact stopping multipliers are2,2,10,2, whose total charge is1+1+3+1=6.
- m≡0 mod4: the required multipliers are all2; the longest witness q₅ uses six such steps, from the source root through q₄.

If the5-free half is composite, its distinct source prime factors already give at least two leaves without a prime-chain prefix. Thus this packet has an actual uniform small-charge fork mechanism.

However, the children after the fork are not known to be complete sources of the original form. For example, m=5 gives the actual full binary-source component

\[
2113+1=2\cdot7\cdot151,\quad151+1=8\cdot19,\quad19+1=4\cdot5.
\]

The child151 is neither a complete binary source2^b+1 nor an Aurifeuillean half A₊(k) or A₋(k) at a power-of-two parameter. The prefix theorem cannot simply be restarted at151.

The polynomial factorization in the even-positive case makes the same issue explicit. With y=2^k, the actual factors Φ₃(y),Φ₆(y) are present. The relation

\[
(y+1)\Phi_6(y)=y^3+1
\]

does **not** make y+1 an additional actual source obligation. Adding it and applying a complete-source theorem at exponent3k would recreate the missing-cofactor error. The analogous issue occurs with (y−1)Φ₃(y)=y³−1.

Consequently this theorem alone gives no general a≤C L^κ, in particular none with κ<3/2. It gives one forced fork in a specific complete packet, not one forced fork in every bounded-charge block of the forest. The remaining work is an inheritance theorem that retains the exact complementary factors after branching and controls their reuse, or a different quantitative estimate on the entire descendants. Assuming that every child inherits the same full-source form would be false in the a=22 control above.
