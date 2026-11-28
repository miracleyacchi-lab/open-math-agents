# Universal eventual rank increment for critical square tensor formats

**Exact arithmetic theorem (not the generic-rank conjecture).**

For integers \`a≥3\` and \`m≥a\`, write \`s=a−2\`, \`D=2m+s\`, \`N=a m²\`, and let \`R(a,m)=⌈N/D⌉\`.

If

\[
2m+(a-2)>a(a-2)^2,
\]

then

\[
\boxed{
R(a,m)=\left\lfloor\frac{a(2m-a+2)}4\right\rfloor+1
}
\qquad\text{and}\qquad
\boxed{R(a,m+2)=R(a,m)+a.}
\]

This holds for **all fixed first dimensions a≥3** once m is past an explicit threshold; no finite-field or tensor-rank assumption enters this arithmetic statement.

## Elementary proof

Set \`A=a(2m−s)\` and write \`A=4p+r\` with \`p=⌊A/4⌋\` and \`0≤r≤3\`. Direct polynomial multiplication gives

\[
4N=D A+a s^2=D(4p+r)+a s^2.
\]

Since \`s≥1\` and \`D>0\`,

\[
4(N-pD)=rD+as^2>0.
\]

Also, because \`4-r≥1\` and the assumed threshold gives \`D>as²\`,

\[
4((p+1)D-N)=(4-r)D-as^2>0.
\]

Thus \`pD<N<(p+1)D\`, implying \`R(a,m)=p+1\`.

Replacing \`m\` by \`m+2\` increases \`A\` by \`4a\`, so its quotient \`p=⌊A/4⌋\` increases by exactly \`a\`; the threshold remains true. Hence \`R(a,m+2)=R(a,m)+a\`. QED.

The formula was checked by independent exact integer arithmetic for 29,232 parameter pairs with \`3≤a≤59\` (bounded by a sample range \`m<3000\`), including direct tests of the +a increment. The proof above is general and does not depend on these tests.

## Relevance

The merged \`SixSliceTensor.grow\` argument constructs \`a×(d+2t)×(d+2t)\` spanning witnesses with \`base+a*t\` points, given \`Spans a d d base\`, \`Border a d 2 base a\`, and \`Cross a 2 a\`.

- The **Cross** condition has a uniform unimodular 2/3-block mathematical construction for all \`a≥2\`; see \`CrossAllDimensions_ProofNote.md\`.
- The **rank arithmetic** is now completely understood beyond the explicit threshold above.
- Remaining hard obligations: the **base** and **border** witnesses for general \`a\`, and certified Lean integration.
- Rectangular formats \`a×b×c\` with \`b<c\` are separate and still unresolved in this approach.

## Sharper facts for a=7

The universal bound gives \`m≥86\`. The exact even/odd formulas improve it:

\[
R(7,2k)=7k-8\quad(k≥14),
\]

\[
R(7,2k+1)=
\begin{cases}
7k-4,&14≤k≤41,\\
7k-5,&k≥42.
\end{cases}
\]

Hence the even family grows optimally from \`m=28\`. For odd m the 29-seed +7 construction is optimal only through \`m=83\` and overshoots by one at \`m=85\`.

At the exceptional 83→85 step, attempting to add **only six points** through the same width-2 Cross scheme is dimensionally impossible: the cross target has \`7·2·2=28\` independent coordinates, but six points offer only \`6·(2+2)=24\` variation columns. Thus an alternative construction or a new base is required, not merely adjusting the existing seven-point induction.

This arithmetic/growth result does **not** establish the full Friedland conjecture.


## Exact stabilization criterion (sharper than the universal sufficient bound)

Continue with \`s=a−2\`, \`D=2m+s\`, \`N=a m²\`. Divide

\[
a(2m-s)=4p+r,\qquad 0\le r<4.
\]

The identity \`4N=D(4p+r)+as²\` gives \`N>pD\` for every \`a≥3\`. Therefore the exact necessary-and-sufficient condition for \`R(a,m)=p+1\` is

\[
\boxed{as^2 \le (4-r)(2m+s)}.
\]

Since \`r=a(2m-s)\bmod4\` is unchanged by \`m\mapsto m+2\`, once this inequality becomes true it remains true forever for the same parity. Thus the **first admissible m of each parity** satisfying this inequality is the exact onset of the stable +a step pattern.

Moreover:

- if \`a\` is even, then \`r=0\` for **both** parities; the condition is \`2m+s≥as²/4\`;
- if \`a\` is odd and \`m\` even, then \`r=1\`; the condition is \`2m+s≥as²/3\`;
- if \`a\` and \`m\` are both odd, then \`r=3\`; the condition is \`2m+s≥as²\`.

This explains the asymmetry between the even and odd base dimensions for odd \`a\`.

| First dimension a | First even m with stable increment | First odd m with stable increment |
|---:|---:|---:|
| 3 | 4 | 3 |
| 4 | 4 | 5 |
| 5 | 6 | 21 |
| 6 | 10 | 11 |
| 7 | **28** | **85** |
| 8 | 34 | 33 |
| 9 | 70 | 217 |
| 10 | 76 | 77 |
| 11 | 144 | 441 |

In particular, \`a=7,m=28\` is not just a convenient even seed: it is **the exact beginning** of the stable even parity tail. The odd parity tail begins at \`m=85\`, not \`m=29\`. This criterion was checked symbolically and with exact integer arithmetic for \`3≤a≤20\` and 100 further same-parity increments.

The 6×10/11 seeds already used by the project's existing six-slice growth proof also coincide with these exact parity thresholds.
