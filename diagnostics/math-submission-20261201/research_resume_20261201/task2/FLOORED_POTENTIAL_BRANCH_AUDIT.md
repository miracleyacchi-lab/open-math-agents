# Independent audit of the floor condition for all branches

2026-12-01. The root agent proposed imposing theta(q)>=1/(q+1) on an exact
rational unary-path potential, to transfer it safely to arbitrary branching
vertices. The elementary branch implication is correct with the full domain
conditions below.

## Statement

Let C be a finite set of at least two integers q>=2. Suppose

\[
\frac1{q+1}\le\theta(q)\le1\quad(q\in C),\qquad
0\le\theta(p)\le1,\qquad M\ge2,
\quad p+1=M\prod_{q\in C}q.
\]

Then, strictly,

\[
M\left(\prod_Cq-\prod_C(q-\theta(q))\right)>2
\ge1+\theta(p),
\]

and therefore

\[
M\prod_C(q-\theta(q))<p-\theta(p).
\]

Thus the corresponding all-child potential factor is strictly below one.
Neither smoothness of M nor distinctness or primality of the labels is needed
for this isolated inequality. Those conditions remain part of the actual
forest application.

## Proof

For two selected children x,y>=2, increasing theta can only increase the
product difference, because all factors q-theta(q) are positive. At the two
minimum allowed theta values put

\[
D=xy-\left(x-\frac1{x+1}\right)
       \left(y-\frac1{y+1}\right).
\]

Exact multiplication gives

\[
(x+1)(y+1)(D-1)
=x^2+y^2-xy-2=(x-y)^2+xy-2>0.
\]

Hence D>1. For the remaining children write Q' for their label product and
H' for their shifted-label product. Their factors satisfy q-theta(q)>0 and
q-theta(q)<=q, so 0<H'<=Q' and Q'>=1. If Q and H denote the two-child
products, then

\[
QQ'-HH'=(Q-H)Q'+H(Q'-H')\ge Q-H>1.
\]

The empty remaining product is 1, so this also covers exactly two children.
Multiplying by M>=2 gives the claimed strict inequality.

## Integration condition: unary Bellman inequalities must still hold

This proof addresses branches only. The final potential must also satisfy

\[
\theta(q)\ge\frac{1+\theta(p)}M
\]

at every possible unary edge p=Mq-1. It is not safe in general to compute a
potential first and then independently replace every value by
`max(theta(q),1/(q+1))`: raising a parent value can invalidate a previously
verified child inequality. The safe finite recursion processes parents in
decreasing label order, fixes each parent's value including its floor, and
then computes the child bound from those final parent values. Alternatively,
an exact certificate can verify every final unary inequality afterwards.

If all final values are <=1, the unary inequalities hold, and the graph has
ordinary child closure and supply uniqueness, exact cancellation transfers
the new potential to the complete forest. This audit does not certify a
particular numerical dynamic-programming output or an infinite tail estimate;
those are separate checks owned by the root agent.

No Lean kernel execution was performed for this new lemma.

## Quantitative loss for any specified child of a branch

Under the same conditions, choose any q in C and any other child r. Write
`Q=product_C c` and `eta=M*product_C(c-theta(c))/(M*Q-1-theta(p))`.
The denominator is positive. Since M>=2, theta(p)<=1, and Q>=qr,

\[
\eta\le
\left(1-\frac{\theta(q)}q\right)
\frac{1-1/[r(r+1)]}{1-1/(qr)}.                    \tag{1}
\]

Indeed, divide numerator and denominator by MQ, bound the denominator below
by `1-1/Q >= 1-1/(qr)`, use the floor at r, and drop the other factors, all
of which lie in (0,1]. Put R for the fraction in (1). Exact cancellation gives

\[
R-1=\frac{r+1-q}{(r+1)(qr-1)}.
\]

If r+1<=q this is nonpositive. Otherwise the following completed-square
identity gives a uniform bound, stronger than the originally proposed
`1/(q-1)^2`:

\[
\begin{aligned}
 &(r+1)(qr-1)-(2q-1)^2(r+1-q)\\
 &\qquad=q(r+2-2q)^2+(q-2)(r+1)\ge0.
\end{aligned}
\]

Consequently, for every specified child q of a branch,

\[
\boxed{\quad
\eta\le\left(1-\frac{\theta(q)}q\right)
             \left(1+\frac1{(2q-1)^2}\right).
\quad}                                             \tag{2}
\]

The right side is strictly below one even at the minimum allowed value
theta(q)=1/(q+1). More explicitly,

\[
1-\eta\ge
\frac{(3q-2)(q-1)}{q(q+1)(2q-1)^2}>0,
\]

and, for q>=3,

\[
1-\eta\ge\frac1{2q(q+1)}.
\]

The latter follows after cross multiplication from
`2q^2-6q+3>=0` for q>=3. For a root the exact factor is
`1-theta(q)/q`, so the weaker branch bound (2) also bounds its correction.
Thus, if U is a proved global leaf cap, F is bounded below by f, and

\[
U\left(1-\frac{\theta(q)}q\right)
 \left(1+\frac1{(2q-1)^2}\right)<f,
\]

a supported q must have a unary parent. This is a condition on actual source
mass and the actual proved potential; it does not assert that distinct q
alone force a divergent sum of penalties.

As a finite arithmetic check, `floor_branch_charge_check.py` verifies the
displayed polynomial identity and rational comparisons on 21,904 pairs.
The identity and positivity proof above, not the sampled check, establish
the universally quantified theorem. The same script can read the root's
saved exact potential certificate and report strictly justified unary-parent
requirements without modifying that certificate.
