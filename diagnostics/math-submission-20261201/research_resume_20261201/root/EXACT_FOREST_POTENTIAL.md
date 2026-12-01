# Exact rational potential for all odd-e forests

2026-12-01 (JST). Paper proof with a reproducible finite rational certificate.
This is a necessary-condition theorem, not a proof of the original H2.
All counts use the actual ordinary-prime forest. No Lean check is claimed.

## 1. Setting and the final numerical statement

Assume positive integers a,e, with e odd, and the exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.
\]

P is a finite set of distinct primes other than 2 and 5. Each ordinary
prime has exactly one supplier, either a source or a supported parent.
Write \(p+1=M_p\prod_{q\in C(p)}q\), with \(M_p=2^{u_p}5^{v_p}\).
As proved in task1/MOD15_PATH_POTENTIAL.md, 3 is an isolated source leaf,
every other supported prime is 1 modulo 3, and \(u_p+v_p\) is odd for p≠3.

The program exact_forest_potential.py, at H=100000, proves

\[
 F(P)\le U,\qquad
 U=
 \frac{814869086525107462245664340460274393430431443747304335964122608828416000000000000000000000000000000000000}
 {406617590612971526545966450834323703987903429687727750339449164870336140114106362270406771113376682786563}
 <\frac{401}{200}.
\]

For orientation, \(U=2.0040182848378529688363363552694\ldots\).
All comparisons use the displayed rational number, not this decimal.

If in addition a≥14 and e≥41, the seven numbers

\[
7,19,31,79,127,199,499
\]

are mandatory **leaves**, in addition to the isolated leaf 3.
The following edges are mandatory and unary (parent points to child):

\[
103\to13\to7,\qquad 73\to37\to19,\qquad61\to31,
\qquad313\to157\to79,\qquad397\to199.
\]

The parent of 61 must be unary and is restricted, by this certificate alone,
to \(487,1951,3049\), with multipliers 8,32,50 respectively.
These three possibilities are necessary alternatives, not existence claims.
Earlier research has stronger conditional exclusions and already forces
many of these small vertices; they are not claimed as newly discovered.
The contribution here is an independently proved all-branch potential and
an exact no-cutoff certificate.

The analytic argument in task2/THETA_BRANCH_FORCING.md proves a≥14 already
for every odd e≥3. Thus the a≥14 hypothesis is automatic in the original
odd-e H2 range. It is not an assumption that the full original H2 has odd e:
its even-e family is not treated by this numerical potential.

## 2. A potential that permits a smooth unary recursion

For the four nonzero residues modulo 5 define

\[
T(1)=1,\quad T(2)=4/7,\quad T(3)=1/7,\quad T(4)=11/14.
\]

The exact four-state inequality from task1 is

\[
(1+T(p\bmod5))/m\le T(q\bmod5)
\]

whenever q,p≥7 are 1 modulo 3, neither is divisible by 5,
\(p=mq-1\), and m is an even integer. In particular it holds at every
smooth unary edge.

We construct a rational function θ on ordinary primes ≥7 congruent to
1 modulo 3, with the following two properties:

\[
\frac1{q+1}\le\theta(q)\le T(q\bmod5)\le1,               \tag{1}
\]
\[
1+\theta(p)\le M\theta(q)
\quad\text{for every eligible unary }p=Mq-1.           \tag{2}
\]

For q>H put θ(q)=T(q mod5). For q≤H process the primes in decreasing order.
Set θ(q) to the maximum of its floor \(1/(q+1)\) and all eligible values
\((1+\theta(p))/M\) for smooth \(M=2^u5^v\), u≥1, v≥0, u+v odd,
\(M\le2(H+1)\). A putative parent p≤H is included exactly when it is prime;
a parent p>H is allowed without a primality assumption, using T(p mod5).
Discard p divisible by 5, since actual such parents are impossible.

This is a finite descending recursion: every parent is larger than q.
It is crucial that the floor is included before the child is processed.
Raising all potentials after the recursion need not preserve (2).

All omitted multipliers satisfy

\[
(1+\theta(p))/M\le2/M<1/(H+1)\le1/(q+1).
\]

Thus their constraints hold automatically. The four-state inequality and
the downward recursion prove θ≤T. At q>H the floor also holds because
q≥7 and T≥1/7.

The independent constraint pass in the program does not trust the maximizing
choice recorded by the generator. It checks every retained eligible M for
each final θ(q), together with (1), (2), and the high-multiplier cutoff.
At H=100000 it checks 4,784 rational potentials and 159,189 transitions,
using 36 smooth multiplier values.

## 3. The floor controls every branch

Put h(q)=q−θ(q), and for an internal vertex p set

\[
\eta_p=\frac{M_p\prod_{q\in C(p)}h(q)}{h(p)}.
\]

For a unary vertex, (2) says precisely \(\eta_p\le1\).
For at least two children, the floor in (1) proves \(\eta_p<1\),
without treating a branching effective multiplier as smooth.

For two children x,y≥2, direct multiplication gives

\[
(x+1)(y+1)
\left[xy-\left(x-\frac1{x+1}\right)
           \left(y-\frac1{y+1}\right)-1\right]
=(x-y)^2+xy-2>0.
\]

Increasing either potential only increases the product difference.
Adding further children does not decrease it, since every h(q) is positive
and at most q. Hence, with \(Q=\prod C(p)\),

\[
Q-\prod h(q)>1,\qquad
M_p\left(Q-\prod h(q)\right)>2\ge1+\theta(p).
\]

As p=M_p Q−1, this is the claimed strict branch inequality.
The full independent algebra audit is in
task2/FLOORED_POTENTIAL_BRANCH_AUDIT.md.

Supply uniqueness now gives the exact finite cancellation

\[
F(P)=\frac43
\prod_{\ell\ne3\ {\rm leaf}}\frac{\ell+1}{h(\ell)}
\prod_{r\ne3\ {\rm root}}\frac{h(r)}r
\prod_{p\ {\rm internal}}\eta_p.                      \tag{3}
\]

Each root and internal factor is at most 1. Thus it suffices to bound the
product over distinct smooth-minus-one leaves. Neither the number of leaves,
the number of exceptional internal vertices, nor the branch degrees have
been bounded in advance.

## 4. The unbounded leaf tail is covered analytically

For any actual leaf ℓ>H, put \(t=\ell+1=2^u5^v\). Then u+v is odd and

\[
\frac{\ell+1}{\ell-\theta(\ell)}-1
\le\frac2{t-2}\le\frac{2(H+2)}{H}\frac1t.              \tag{4}
\]

The last inequality uses t≥H+2. Define the complete smooth-grid tail

\[
S_H=\sum_{\substack{u\ge1,\ v\ge0,\ u+v\ {\rm odd}\\
                  2^u5^v>H+1}}2^{-u}5^{-v}.
\]

This is not a prime enumeration. Its exact value is a finite sum of
geometric tails. For a fixed v, choose the smallest u≥1 of the required
parity with \(2^u5^v>H+1\); its u-tail is \(4/(3\cdot2^u5^v)\).
When \(5^v>H+1\), the minimum u is 1 for even v and 2 for odd v.
The remaining two v-parity tails have ratio 1/25 and therefore close
exactly.

At H=100000 the certificate obtains

\[
S_H=\frac{271369}{4608000000},\qquad
\epsilon_H=\frac{2(H+2)}H S_H
=\frac{4522907123}{38400000000000}<1.
\]

For any finite set of nonnegative x_i with sum at most ε<1,

\[
\prod_i(1+x_i)\le\frac1{1-\epsilon}.
\]

Thus all actual leaves beyond the cutoff, regardless of how large or how
numerous, contribute at most

\[
\frac{38400000000000}{38395477092877}.
\]

There are exactly 20 candidate prime leaves at or below H, found by the
complete smooth-pair enumeration and an elementary sieve. The exact product
of their final potential factors, including 4/3, is

\[
\frac{63661647384774020487942526598458936986752456542758151247197078814720000000000000000000000000}
{31770741352897984181959590595400344062263180988541066708081757701942314983064872410078514157}.
\]

Multiplying these two rational bounds gives U in Section 1.
The finite certificate lists each of the 20 leaves and each rational θ.

## 5. Mandatory leaves and individual branch charges

For a≥14,e≥41, the source identity gives

\[
F(P)\ge R_0=
\frac{149011611938476562500000000000000}
{74510353442747145891189575196951}.
\]

If a candidate leaf ℓ is absent as a leaf, its factor
\(g_\ell=(\ell+1)/h(\ell)>1\) is absent from (3). Therefore
\(F(P)\le U/g_\ell\). Exact comparisons \(U/g_\ell<R_0\) give exactly the
seven listed mandatory leaves by this individual test.

A useful charge for a specified child q of any branch is

\[
\boxed{\quad
\eta_p\le
\left(1-\frac{\theta(q)}q\right)
\left(1+\frac1{(2q-1)^2}\right).
\quad}                                               \tag{5}
\]

To prove it, choose another child r. Using its floor, θ(p)≤1,
M_p≥2, and replacing any remaining h-factors by their larger labels, gives

\[
\eta_p\le
\left(1-\frac{\theta(q)}q\right)
\frac{1-1/(r(r+1))}{1-1/(qr)}.
\]

The fraction is at most 1 if r+1≤q. Otherwise its excess over 1 is
\((r+1-q)/[(r+1)(qr-1)]\), and

\[
(r+1)(qr-1)-(2q-1)^2(r+1-q)
=q(r+2-2q)^2+(q-2)(r+1)\ge0.
\]

This proves (5). The charge is independent of the size of the branch parent
and of its other children.

Let \(\tau=R_0/U\). Every retained single local factor in (3) must be at
least τ. A supported q cannot be a root if h(q)/q<τ; it cannot have a
branching parent if the bound (5) is below τ. If both cases are excluded,
its parent is unary. Writing p=Mq−1, θ(p)≤1 yields

\[
\eta_p\le\frac{M(q-\theta(q))}{Mq-2}.
\]

Consequently every possible unary multiplier satisfies

\[
M\le
\frac{2\tau}{\theta(q)-(1-\tau)q},                     \tag{6}
\]

where the denominator is positive because h(q)/q<τ.
This is a finite multiplier enumeration. Parents at or below H are
primality-checked; larger putative parents remain a safe relaxation.
Applying (5) and (6) successively gives exactly the edges and alternatives
in Section 1. For q=61, in particular,

\[
\theta(61)=61/448,\quad
\eta_{\rm branch}\le3272487/3279584,
\]

and U times that charge is below R_0, so 61 also has a unary parent.

Each charge is applied individually. Charges for different children of the
same branching parent must not be multiplied as if they were independent
factors. The program makes no such multiplication.

The sixteen mandatory vertices including 3 have total v2(p+1) equal to 38.
The required parent of 61 is distinct from them and contributes at least 1.
Together with a≡2 mod4 this gives a≥42 in the odd-e H2 range. This is only
a lower bound; older more specific branches can have stronger lower bounds.

## 6. Remaining gap and reproducibility

U is still larger than 2. This cannot contradict source targets tending to 2.
No general bound on L or K has been derived, and no finite list of all H2
supports is claimed.

Run the Python script from this directory with --output to generate the
JSON certificate. It uses standard-library integers and Fraction objects
for every decision; Decimal strings are display only. The proof above,
especially (1)-(4), is what extends the finite computation to arbitrary
large primes and arbitrarily branching actual forests. The certificate
does not depend on the old conditional 68-prime set or on the old 69 branches.

The restored shared ledger through Section 17 was checked. Existing forced
small vertices, the exponent lower bound a≥14, smooth-leaf tails, and
Graham cancellation are inherited mechanisms, not new novelty claims.
The new prime-ray theorem is a separate result in task3 and is not needed
for this finite certificate. No Lean declaration count is increased.
