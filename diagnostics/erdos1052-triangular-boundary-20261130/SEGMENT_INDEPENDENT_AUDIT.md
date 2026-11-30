# Independent mathematical audit of the unary-segment report

2026-11-30. Reviewer: literature_global_review, independent of the
segment report's author.

**Verdict: accepted within its stated paper-proof scope.** I found no
mathematical error in SEGMENT_AUDIT.md or its exact finite checker.
The frozen report, checker, and stored JSON were left unchanged.
The audit does not promote the unresolved bounded-leaf implication to
a theorem.

## 1. Forest and segment conventions

Removing all branching vertices leaves disjoint nonempty paths.
Their tops are precisely nonbranching original roots and nonbranching
children of branching parents. Therefore

\[
S=(R-R_B)+\sum_{\rm branch}d_p-E_{BB}
 =L+B-R_B-E_{BB}.
\]

Together with \(\sum_{\rm branch}(d_p-1)=L-R\), this proves
\(S\le2L-R\le2L-1\) for a nonempty forest. The empty forest is
correctly handled separately.

A retained unary vertex whose child is a removed branch still has its
outgoing edge assigned to its retained segment; the branch is used as
that segment's lower endpoint. This convention counts each unary
parent step exactly once while leaving branching parent steps outside.
A singleton leaf is a zero-step segment. References to an “empty
segment” in the affine formulas mean this zero-step case, not an
empty connected component.

At most B exceptional internal vertices are branches, so at least
\((K-B)_+\) exceptional unary steps are distributed among S segments.
The displayed concentration bound follows, including its comparison
with \((K-L+R)_+/(2L-R)\). Its denominators are positive in every
actual solution considered.

## 2. Affine defect and normalized unary loss

For \(q_i+1=M_iq_{i+1}\), prefix products \(A_i\), and
\(\beta=\sum_{i<n}A_i\), repeated substitution gives

\[
x=Az-\beta,\quad
\Delta=A-\beta-1=\sum_{i<n}A_i(M_i-2),\quad
x-1=A(z-1)+\Delta.
\]

All multipliers are at least two, and any exceptional multiplier is
at least four. Hence \(0\le\Delta<A\) and
\(3\Delta\ge2(4^k-1)\), with the exception count k excluding the
terminal smooth relation.

The Graham product really telescopes:

\[
\prod_{i<n}\rho_i=\frac{A(z-1)}{x-1}>
\frac{z-1}{z}.
\]

The rational one-step slack is exactly

\[
\frac1{z-1}-\frac1{q-1}-\frac{M-2}{q-1}
=\frac{z+M-3}{(z-1)(q-1)}>0.
\]

Consequently all claimed segment and whole-forest sums follow with
the stated strict/non-strict conventions, including the zero-step
case. The exponential lower bound on the unnormalized defect does
not provide an increasing lower bound on normalized loss, because
the denominator grows with A. The report does not make that invalid
inference.

## 3. Both complete sources and both valuation budgets

For \(a,e\ge1\),
\(v_2(2^a+1)=0\), \(v_2(5^e+1)=1\), and
\(v_5(5^e+1)=0\). Applying valuations to ExactBalance therefore gives

\[
\sum_{p\in P}h_p=a,\qquad
\sum_{p\in P}t_p=e-c,\qquad c=v_5(2^a+1).
\]

The source decompositions are exactly

\[
2^a+1=5^c\prod_{G_2}g,\qquad
5^e+1=2\prod_{G_5}g.
\]

They rely on the established squarefree ordinary supply and actual
source partition, rather than an independently chosen root set.

The bounds \(K+L\le|P|\le a\), the split \(K=K_2+K_5\), and
\(2K\le a+e-c-L\) are all valid. They do not bound K in terms of L
alone.

For completeness, cancellation within each source component gives

\[
F(D_2)=\frac{2^{H_2}5^{T_2+c}}{2^a+1},
\qquad
F(D_5)=\frac{2^{H_5+1}5^{T_5}}{5^e+1}.
\]

Using \(a=H_2+H_5\) and \(e=c+T_2+T_5\) proves exactly the variable
ratio equations (17) in the report. No fixed exponent or fixed
algebraic coefficient has been silently inserted.

## 4. Complete-quotient integer relaxation

For fixed \(b\in\{1,2,4\}\) and odd prime p, the full quotient
\((5^{bp}+1)/(5^b+1)\) is an integer greater than one, odd, and
coprime to five. Removing the maximal two- and five-powers from q+1
maps an odd integer q>1 to an odd positive integer coprime to five
and strictly less than q. It thus terminates at one. Its last vertex
is at least three and has a smooth successor at least four, exactly
as required by the previously audited integer-chain theorem M08.

For every fixed bound K_0, M08 permits only finitely many exponents
among these chains with K<=K_0. Therefore their K values tend to
infinity as p tends to infinity. The conclusion is stronger than
mere unboundedness and follows by excluding each fixed K_0 in turn.
This use of M08 remains a paper-level S-unit-theorem dependency.

The relaxation omits primality of intermediate vertices, the true
prime-factor forest, and the binary source/full balance. Its explicit
521-to-261 step visibly violates primality. It is consequently not
a counterexample to the actual bounded-leaf implication. The report
preserves that distinction.

The periodic-ray obstruction also checks: a repeated full multiplier
block gives an affine permutation modulo the starting ordinary prime.
Its orbit returns to zero within the finite residue field, producing
a strictly larger divisible vertex. Periodicity of residues or a
bounded number of possible states alone is correctly not substituted
for periodicity of the full multiplier word.

## 5. What remains unproved

The following implication is still unproved for the actual class:

\[
\forall L_0\ \exists K_0\
\forall a,e,P,\quad
\operatorname{ExactData}(a,e,P),\ a,e\ge1,\ L\le L_0
\Longrightarrow K\le K_0.
\]

The same warning applies if the class is restricted by the original
H2 hypotheses.

For fixed L_0, the claimed equivalence between a uniform K bound and
a uniform a bound is correct: one direction uses the separately
audited conditional theorem with both L and K bounded; the other
uses \(K\le a\). The phase6 finite theorem also bounds e under both
structural bounds. None of these implications establishes either
structural bound from H2. A uniform leaf bound across all H2 solutions
would remain another necessary task.

## 6. Reproduction and evidence

I copied segment_check.py to a temporary directory and ran it there,
so the author's stored output was not overwritten. It exited zero;
its generated JSON matched the frozen segment_check.json exactly.
Before/after SHA-256 values confirm all three frozen files were
unchanged.

The replay covers 5,914 forests, 5,317 exceptional subsets, and
37,324 integer segments from 9,331 multiplier words. Those are exact
finite controls supporting the universally derived paper formulas,
not a finite enumeration proof of the unresolved statement.

Evidence: segment_independent_check.log and
segment_independent_verification.json. The source/valuation definitions
were checked against research_phase3/BalanceCore.lean; the integer
quotient application was checked against
research_phase5/bounded_exception_chains.md and
research_phase5/BOUNDED_EXCEPTION_AUDIT.md. The conditional exponent
bound was checked against EXPLICIT_FINITE_BOUND.md and its independent
audit. No new axiom, Lean proof of bounded-L-implies-bounded-K, external
write, or official submission is claimed.
