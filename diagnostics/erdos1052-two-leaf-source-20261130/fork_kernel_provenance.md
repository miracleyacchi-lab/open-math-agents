# Provenance and exact scope of the fork arithmetic kernels

Date: 2026-11-30.

## Earlier result in PR #48

[PR #48](https://github.com/miracleyacchi-lab/open-math-agents/pull/48),
head `4b8e0e9dedb6dad4d2d727b2a277b60ce9645a8b`, section 11 of
`ERDOS1052_LOCAL_DICHOTOMY_AND_CYCLOTOMIC_BUDGET_20261129.md`,
already treats the negative trinomial
\[
A(M)=2^{2M}-2^M+1.
\]
Its proof uses the order of 2 modulo 11 and the exact factorization
\[
y^{10}-y^5+1=(y^2-y+1)(y^8+y^7-y^5-y^4-y^3+y+1).
\]
These ingredients are therefore reused research, not discoveries of this turn.

That section identifies a forced chain indexed upward from the terminal leaf:
\[
z_i=2^{i+1}(2^M-1)+1.
\]
The current `MinusFork.lean` uses downward indices from the root:
\[
q_j=2^{M-j}(2^M-1)+1.
\]
Thus \(q_j=z_{M-j-1}\). The older statement finds a multiple of 11 among ten
small indices i (or uses the factorization). The current specialized theorem
for M divisible by 4 places a nonprime at a uniformly shallow root index
j<=5: residues 4,8,12,16 modulo 20 use j=1,4,5,4, respectively; multiples
of 5 use j=0.

The present contribution is an explicit root-side residue cover and its
complete Lean arithmetic proof, together with natural-number factor bounds,
parity, nondivisibility by 5, and the exact successor recurrence. It should not
be described as an original discovery of the cyclotomic factorization or the
modulo-11 obstruction.

## Positive kernel

`FourStepFork.lean` formalizes the polynomial family supplied in the current
analysis: x=480z+32, p0=2x^2+2x+1, followed by factors with multipliers
2,2,10,2 and a composite fourth factor divisible by 3. The arithmetic kernel
is uniform for all m>=5 with m=1 modulo 4.

A targeted search of the saved PR #40–#49 notes and scripts did not locate this
specific four-step polynomial certificate. This limited observation does not
establish worldwide novelty, and no such claim is made.

## What was actually checked

Both source files were independently compiled in this task using Lean 4.33.1
(commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and mathlib
0df444a360eaa60ab8c11dca51a86af692955474. Each prints 17 theorem axiom lists.
All belong to the allowed set propext, Classical.choice, Quot.sound; neither
has sorryAx. Exact commands, source digests, output logs and scope are in
their adjacent verification JSON files.

The Lean files prove arithmetic obstructions, not the prime-forest
interpretation, a full leaf-count classification, an absolute bound on a,
or Erdős 1052. Their intended application requires the complete-successor
and ordinary-squarefreeness hypotheses to turn a composite factor prime to
10 into a fork or a collision.

