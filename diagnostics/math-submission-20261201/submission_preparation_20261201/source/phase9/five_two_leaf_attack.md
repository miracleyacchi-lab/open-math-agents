# The two-leaf five-source case: a uniform pure-chain exclusion

2026-11-30. Phase 4. All statements concern a single complete source.

## 1. Result and exact remaining scope

Write

\[
e=bp,\qquad b\in\{1,2,4\},\qquad B=5^b,
\qquad Q=\frac{B^p+1}{B+1},
\tag{1}
\]

where \(p\) is an odd prime. The Phase 3 complete-source classification
shows that a collision-free five-source closure with \(8\nmid e\),
\(e\notin\{1,2,4\}\), and exactly two leaves has this form: \(Q\) is
prime, the base component is one of the three fixed components below,
and the complete component rooted at \(Q\) is a unary chain disjoint
from that base component.

| \(b\) | Base component | Its leaf |
|---:|---|---:|
| 1 | \(3\) | 3 |
| 2 | \(13\to7\) | 7 |
| 4 | \(313\to157\to79\) | 79 |

The new all-exponent conclusion proved here is:

> **Pure-chain exclusion.** The entire residual \(Q\)-component cannot
> consist of steps \(q_i+1=2q_{i+1}\), followed by a terminal Mersenne
> leaf. This holds simultaneously for all three values of \(b\), with
> no upper bound on \(p\), the length, or the leaf exponent.

More precisely, the forced initial segment of any surviving unary
component has length

\[
m=\log_2 b+v_2(p-1),\qquad
q_j=1+\frac{Q-1}{2^j}\quad(0\le j\le m).
\tag{2}
\]

Every step before \(q_m\) is a pure step with multiplier 2. At \(q_m\)
there must be an **internal pure reset**

\[
q_m+1=2^h q_{m+1},\qquad h\ge2,
\tag{3}
\]

where the next vertex is an ordinary prime. In particular, a positive
five-adic step cannot be the first deviation from the multiplier-2
segment. The theorem rules out the possibility that \(q_m\) is already
terminal.

This does **not** prove \(L_5\ge3\). Unary components containing resets,
including ones which later acquire positive five-adic cost, remain.
The original H2 restrictions, including \(e\ge41\), are retained when
these conclusions are applied to H2. The arithmetic exclusion itself
holds under weaker hypotheses, as stated below.

## 2. Audit of the proposed order and size arguments

### 2.1 The exact order of the complete prime quotient

If \(Q\) in (1) is prime, then

\[
\boxed{\operatorname{ord}_Q(5)=2bp.}\tag{4}
\]

Indeed \(5^{bp}\equiv-1\pmod Q\), so the order divides \(2bp\) but
does not divide \(bp\). Since \(b\) is a power of two and \(p\) is
prime, the only possibilities are \(2b\) and \(2bp\). The first would
give \(Q\mid(B-1)(B+1)\), hence \(Q\mid B-1\) or \(Q\mid B+1\).
But \(p\ge3\) gives

\[
Q\ge B^2-B+1>B+1,
\]

so neither is possible. Fermat's theorem now gives
\(2bp\mid Q-1\), in particular \(p\mid Q-1\).

### 2.2 What transports to a Mersenne leaf

For a pure multiplier-2 segment ending at \(2^r-1\),

\[
Q-1=2^{m+1}(2^{r-1}-1).
\tag{5}
\]

Thus the consequence of \(p\mid Q-1\) is

\[
\boxed{\operatorname{ord}_p(2)\mid r-1,}
\tag{6}
\]

not the asserted implication \(p\mid r-1\). If 2 is a primitive root
modulo \(p\), the strengthened consequence is \(p-1\mid r-1\).
PR45, Section 8, equations (29)--(30), already gives exactly (6).
Its common-factor product estimate in Section 9 is compatible with this
correction; it does not supply the missing divisibility by \(p\).

A concrete prime-chain control is \(61\to31\): both vertices are prime,
\(61+1=2\cdot31\), and \(31+1=2^5\). Moreover
\(\operatorname{ord}_{61}(5)=30\). Taking \(p=3\) gives
\(p\mid\operatorname{ord}_{61}(5)\) and \(p\mid60\), whereas
\(p\nmid5-1\). This root actually divides \(5^{15}+1\).

The scope of that control matters: 61 is **not** the entire quotient
\((5^{15}+1)/6\), and

\[
5^{15}+1=2\cdot3^2\cdot7\cdot61\cdot521\cdot7621
\]

has a source collision. It refutes the isolated order-transport
inference, not the fully constrained residual problem. Indeed the
pure case of that full problem is excluded by the stronger theorem
proved below, rather than by repairing the proposed inference.

### 2.3 The size inequality points the other way

The exact quotient satisfies

\[
\boxed{\frac{B^p}{B+1}<Q<B^{p-1}.}\tag{7}
\]

The upper inequality follows from
\(B^p+1<B^p+B^{p-1}\). An actual prime quotient is
\(b=2,p=3,Q=601<625=25^2\). Therefore a proposed lower bound
\(Q>5^{b(p-1)}\) cannot be used.

## 3. An arithmetic equation stronger than the prime-chain problem

Suppose the component had the pure form (5), and put

\[
R=r-1>0,\qquad N=b(p-1)>0,\qquad h=m+1.
\]

Subtracting 1 from the exact quotient gives

\[
Q-1=\frac{5^b(5^N-1)}{5^b+1}.
\]

Combining this with (5) yields

\[
\boxed{
2^h(5^b+1)(2^R-1)=5^b(5^N-1).
}\tag{E_b}
\]

We prove that \((E_b)\) has no solution with
\(b\in\{1,2,4\}\), \(R,N>0\), \(N\) even, and \(h\ge0\).
After this equation is obtained, the proof no longer needs primality
of \(Q\), \(p\), or the Mersenne leaf. It is an integer obstruction,
not a prime-search result.

Because \(5\nmid2^h(5^b+1)\) and \(5\nmid5^N-1\), the equation
forces

\[
v_5(2^R-1)=b.
\tag{8}
\]

The fixed exact orders

\[
\operatorname{ord}_{5^j}(2)=4\cdot5^{j-1}
\qquad(1\le j\le5)
\tag{9}
\]

therefore give the two conditions

\[
4\cdot5^{b-1}\mid R,
\qquad 4\cdot5^b\nmid R.
\tag{10}
\]

Only the listed five orders are needed. They are checked exactly by
modular powers; no unproved general primitive-root assertion is used.

## 4. The two valid order-transfer rules

Let \(\ell\ne2,5\) be a prime. Under \((E_b)\):

1. If \(\operatorname{ord}_{\ell}(2)\mid R\), then
   \(\ell\mid2^R-1\), hence \(\ell\mid5^N-1\), and consequently
   \(\operatorname{ord}_{\ell}(5)\mid N\).
2. If \(\operatorname{ord}_{\ell}(5)\mid N\) and
   \(\ell\nmid5^b+1\), then \(\ell\mid5^N-1\) forces
   \(\ell\mid2^R-1\), and consequently
   \(\operatorname{ord}_{\ell}(2)\mid R\).

These implications compare the two sides of one equation. They do not
compare two solutions. They also retain the full denominator
\(5^b+1\); the exclusion of denominator primes in the second rule is
essential.

The exact order table is:

| \(\ell\) | \(\operatorname{ord}_{\ell}(2)\) | \(\operatorname{ord}_{\ell}(5)\) |
|---:|---:|---:|
| 7 | 3 | 6 |
| 31 | 5 | 3 |
| 151 | 15 | 75 |
| 101 | 100 | 25 |
| 331 | 30 | 165 |
| 23 | 11 | 22 |
| 13751 | 1375 | 6875 |
| 1801 | 25 | 900 |
| 22501 | 22500 | 5625 |

Also \(\operatorname{ord}_9(5)=6\). Every number in the first column
is prime, as verified by trial division. Every order \(d\) is certified
by checking \(a^d=1\) modulo the modulus and
\(a^{d/q}\ne1\) for **every** prime \(q\mid d\). Merely checking the
full power would not establish exact order.

## 5. The three all-exponent contradictions

### 5.1 The case \(b=1\)

Condition (10) gives \(4\mid R\), hence \(3\mid2^R-1\).
The factor \(5^b+1=6\) supplies one additional factor of 3 on the
left of \((E_1)\), so \(9\mid5^N-1\). Since
\(\operatorname{ord}_9(5)=6\), we have \(3\mid N\).

Now \(\operatorname{ord}_{31}(5)=3\) gives
\(31\mid5^N-1\). As \(31\nmid6\), the second transfer rule yields
\(\operatorname{ord}_{31}(2)=5\mid R\). Together with \(4\mid R\),
this gives \(20\mid R\), contradicting (10).

The prime 3 here is deliberately used with its denominator valuation;
it is not incorrectly canceled from 6.

### 5.2 The case \(b=2\)

Condition (10) gives \(20\mid R\). The following steps are forced:

\[
\begin{aligned}
5\mid R
&\xRightarrow{\ell=31}3\mid N,\\
2\mid N, 3\mid N
&\Longrightarrow6\mid N
 \xRightarrow{\ell=7}3\mid R,\\
5\mid R, 3\mid R
&\Longrightarrow15\mid R
 \xRightarrow{\ell=151}75\mid N,\\
25\mid N
&\xRightarrow{\ell=101}100\mid R.
\end{aligned}
\]

Both primes used from \(N\) back to \(R\), namely 7 and 101, avoid
\(5^2+1=26\). The conclusion \(100\mid R\) contradicts (10).

### 5.3 The case \(b=4\)

Condition (10) gives \(500\mid R\). First:

\[
\begin{aligned}
5\mid R
&\xRightarrow{31}3\mid N,\\
2\mid N, 3\mid N
&\Longrightarrow6\mid N\xRightarrow{7}3\mid R,\\
10\mid R, 3\mid R
&\Longrightarrow30\mid R\xRightarrow{331}165\mid N,\\
2\mid N, 11\mid N
&\Longrightarrow22\mid N\xRightarrow{23}11\mid R,\\
125\mid R, 11\mid R
&\Longrightarrow1375\mid R\xRightarrow{13751}6875\mid N.
\end{aligned}
\]

The last conclusion gives \(625\mid N\). Independently, the initial
\(25\mid R\) and the prime 1801 give \(900\mid N\), hence
\(9\mid N\). Combining the coprime divisors 9 and 625 yields
\(5625\mid N\). The prime 22501 now gives

\[
22500\mid R,
\qquad\text{hence}\qquad2500\mid R,
\]

contradicting (10). The primes used from \(N\) to \(R\) are
7, 23, and 22501, none of which divides \(5^4+1=626\).

These are finite certificates for implications valid at **every**
exponent. They are not a finite search through possible values of \(p\).

## 6. The exact location and type of the first compulsory reset

From the quotient formula,

\[
v_5(Q-1)=b,
\qquad
v_2(Q-1)=1+\log_2 b+v_2(p-1)=m+1.
\tag{11}
\]

For completeness, the second identity needs only
\(v_2(5^N-1)=2+v_2(N)\) for even \(N\). To see this, write
\(N=2^t u\) with \(u\) odd and \(t\ge1\), and factor
\(5^N-1\) into \(5^u-1\), \(5^u+1\), and
\(5^{2^j u}+1\) for \(1\le j<t\). Their two-adic valuations are
2, 1, and 1 respectively. The denominator \(5^b+1\) has valuation 1.

For \(0\le j<m\), formula (2) then gives

\[
q_j\equiv1\pmod4,\qquad q_j\equiv1\pmod5,\qquad
q_j+1=2q_{j+1}.
\]

Thus there is neither a higher power of 2 nor a factor of 5 at these
steps. Under the unary-closure hypothesis the displayed next integer
has to be a prime; a composite odd part is a branch or a collision,
not a license to choose one factor.

At \(j=m\), we have \(q_m\equiv3\pmod4\) and
\(q_m\equiv1\pmod5\). Thus its successor multiplier has
\(h\ge2\) and five-adic cost zero. If its ordinary part were 1,
\(q_m\) would be a Mersenne leaf and all previous steps would be pure
multiplier-2 steps, contrary to Sections 3--5. Therefore the ordinary
part exceeds 1, and the unary hypothesis forces the internal reset (3).

This also proves an integer statement before imposing primality:
the first \(q_m+1\) in this exact quotient walk is never a power of 2.

## 7. Additional restrictions on pure residual components

If a complete ordinary component omits 3, all its vertices are
\(1\pmod3\). A vertex \(2\pmod3\) would have 3 in its successor,
contrary to completeness and omission of 3. Consequently, for every
unary internal step

\[
q+1=2^h5^t z,
\]

and for every terminal step \(q+1=2^h5^t\), one has
\(h+t\) odd. In particular, a pure component has all \(h\) odd.

Suppose such a pure component starts at \(Q\equiv1\pmod5\).
At a vertex \(q\equiv1\pmod5\), an odd \(h\equiv3\pmod4\)
would give its child

\[
z\equiv2^{1-h}\equiv-1\pmod5,
\]

forcing a positive five-adic cost at that next vertex. Hence purity
forces \(h\equiv1\pmod4\) and \(z\equiv1\pmod5\). Induction gives

\[
\boxed{3\notin C_Q,\quad T_Q=0
\quad\Longrightarrow\quad
\text{every multiplier exponent }h\equiv1\pmod4.}
\tag{12}
\]

The terminal exponent has the same congruence because its leaf is
\(1\pmod5\). Thus the first compulsory reset in an entirely pure,
3-free component has \(h\ge5\), or multiplier at least 32. Its
terminal Mersenne exponent is also at least 5, so in this additional
case \(H_Q\ge m+10\). For \(b=1\),
the omission of 3 is automatic: 3 already belongs to the disjoint base
component. For \(b=2,4\), omission of 3 is an additional condition and
must not be silently assumed.

These constraints still permit a unary reset. They are not an extra
leaf count.

## 8. Why the reset does not yet force a uniform loss

For a general unary step \(q+1=M z\), where \(M=2^h5^t\),

\[
q-1=M(z-1)+(M-2).
\tag{13}
\]

For an odd divisor \(d\mid q-1\), a pure reset gives
\(z\equiv2^{1-h}\pmod d\). The invariant
\(d\mid z-1\) is preserved only when
\(\operatorname{ord}_d(2)\mid h-1\). The zero additive term at
\(M=2\) was exactly what allowed the complete source equation to
become the Mersenne equation \((E_b)\). Resets remove that reduction.
Mixed steps likewise have a nonzero additive term.

The genuine prime-chain control from PR45 is

\[
7933+1=2\cdot3967,\qquad3967+1=2^7\cdot31,\qquad31+1=2^5.
\]

Here \(661\mid7933-1\) and \(661\mid3967-1\), whereas
\(661\nmid31-1\). This is a complete prime chain, but it is not
asserted to be the complete five source or an ExactBalance solution.
Its role is to exhibit the precise failure of unrestricted divisor
transport through a real prime reset.

The exact loss factor at a unary reset is

\[
\rho=\frac{M(z-1)}{q-1}
=1-\frac{M-2}{q-1},\qquad
\delta=1-\rho=\frac{M-2}{q-1}.
\tag{14}
\]

At the compulsory first reset, \(2^m=b\,2^{v_2(p-1)}\le b(p-1)\).
Therefore

\[
q_m-1=\frac{B(B^{p-1}-1)}{(B+1)2^m}
\ge\frac{B(B^{p-1}-1)}{b(B+1)(p-1)}.
\tag{15}
\]

If a reset multiplier were bounded by a fixed \(M_0\), its loss would
satisfy

\[
\delta\le
\frac{(M_0-2)b(B+1)(p-1)}{B(B^{p-1}-1)}
\longrightarrow0\qquad(p\longrightarrow\infty).
\tag{16}
\]

This statement does not assert the existence of infinitely many prime
unary closures with bounded multipliers. It identifies what the
compulsory-reset theorem alone can establish: the reset occurs at an
exponentially large vertex, so a fixed minimum multiplier does not give
a fixed positive loss. The exact value

\[
h=v_2\!\left(2+\frac{Q-1}{2^m}\right)
\]

depends on \(p\); no argument here proves that all its possible values
cause a collision or force a sufficiently large \(M/q_m\).

The remaining obligation is therefore concrete: exclude, or
quantitatively penalize, the complete unary prime chain **after** the
forced reset (3), retaining its complete source, the separate base
component, and both exponent budgets. Dropping that suffix or treating
the reset as a new freely selected root would change the problem.

## 9. Relation to the exact balance and budgets

For a complete unary \(Q\)-component, let
\(H_Q=\sum h_i\) and \(T_Q=\sum t_i\), including the terminal step.
Cancellation along the actual chain gives

\[
F(C_Q)=\prod_{q\in C_Q}\frac{q+1}{q}
=\frac{2^{H_Q}5^{T_Q}}{Q}.
\tag{17}
\]

Its first \(m\) internal steps cost \(m\) in the binary budget and
zero in the five budget. The compulsory reset costs at least two more
binary units; its nonempty suffix costs further units. Hence
\(H_Q\ge m+4\), since a terminal ordinary prime has binary cost at
least 1 and, if that terminal cost is 1, it has positive five cost.
The conservative bound \(H_Q\ge m+3\) follows without examining that
last refinement and is sufficient for the present conclusions.

For clarity, the claimed strengthened \(m+4\) bound uses the actual
two-step suffix: if the reset exponent is 2 and the immediate child
were a terminal prime of binary cost 1, that child would be
\(2\cdot5^t-1\equiv-1\pmod5\), whereas (3) and
\(q_m\equiv1\pmod5\) require the child \(\equiv3\pmod5\).
Thus this case is impossible. If there are at least two suffix vertices,
their binary costs already add to at least 2. If the reset exponent is
at least 3, one suffix vertex suffices for the bound. This verifies
\(H_Q\ge m+4\) in every case.

The quantity \(m=\log_2 b+v_2(p-1)\) grows at most logarithmically
with \(p\); the resulting bounds do not compare \(H_Q\) to a fixed positive fraction
of \(a\). The unchanged exact balance also has

\[
e=v_5(2^a+1)+T_2+T_{\mathrm{base}}+T_Q,\qquad
a=H_2+H_{\mathrm{base}}+H_Q.
\tag{18}
\]

No existing bound in this note forces either reset loss or five-adic
cost to exceed those budgets for all large \(a\). In particular the
new theorem is not an absolute bound for \(a\).

## 10. Reproduction and sources

Run `python research_phase4/five_two_leaf_check.py`. The checker uses only the
Python standard library and writes `five_two_leaf_check.json`.
It independently verifies primality of the fixed certificate primes,
every exact multiplicative order, all three symbolic divisibility
cycles, the two scoped counterexample controls, and finite controls
for the exact prefix identities. The finite prefix controls are not
used to prove the all-exponent theorem.

Local references:

- `research_phase3/five_source.md`, Sections 1--4: the complete-source
  classification and the exact two-leaf reduction.
- `research_single_solution/pr_snapshots/pr45_ERDOS1052_PURE_DYADIC_ROOTS_AND_CUNNINGHAM_OBSTRUCTIONS_20261129.md`,
  Sections 8--9: valid odd-order transport, reset examples, and the
  common-factor product estimate.
- `research_phase3/global_graham.md`: exact product factors and the
  distinction between compulsory branching/reset and a uniform loss.

Independent audit of the arithmetic cycles: the phase-4 internal-defect
agent checked all three propagation arguments and completed their
conditional arithmetic cores in `PureFiveChainObstruction.lean`. The
checked declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. The complete-source-to-equation derivation in Section 3
remains a paper proof; this note does not claim that every graph-to-equation
interface has already been formalized in Lean.
