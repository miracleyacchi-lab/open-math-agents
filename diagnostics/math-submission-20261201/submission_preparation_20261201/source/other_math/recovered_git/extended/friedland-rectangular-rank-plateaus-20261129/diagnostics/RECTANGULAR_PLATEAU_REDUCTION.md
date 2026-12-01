# Uniform rectangular rank-plateau reduction

## Mathematical result (complete proof, independent of code)

Let \(r_0(a,b,c)=\lceil abc/(a+b+c-2)\rceil\). Assume
\(r_0(a,b,c)=r_0(a,b,c+1)=r\), and there are \(r\) rank-one
tensors in \(\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^{c+1}\)
whose tangent spaces span the entire larger tensor space.

**Then** the truncated rank-one tensors in
\(\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^{c}\)
also have tangent spaces spanning the entire smaller space:
choose the natural coordinate projection
\(P=\mathrm{id}_a\otimes\mathrm{id}_b\otimes\pi\)
on the third factor. Its action on the tangent map satisfies
\(P\circ D\Phi_{a,b,c+1,r}=D\Phi_{a,b,c,r}\circ Q\), with
\(Q\) the coordinate restriction on tangent parameters.
More simply, any target \(T\) in the smaller space can be extended
by zero to \(T'\) in the larger space; solve the tangent equation for
\(T'\); restrict all third-direction coefficient vectors back to
their first \(c\) coordinates to solve the original equation.

Thus spanning descends with **the same r**, and because the dimension
lower bound is \(r_0(a,b,c)=r\), the generic rank of the smaller tensor
format is also \(r\).

The exact Lean statements in [TangentTruncationPlateau.lean](./TangentTruncationPlateau.lean)
implement third- and second-axis truncation and compose the third-axis
result with the published `R1.generic_of_bounded` theorem to yield the
**original** `IsGenericRank` proposition on a constant-rank plateau.

**Verification status:** These new declarations are not claimed
Lean-accepted until an official pinned check succeeds. The proof in
the paragraph above is mathematical and independent of the Lean
implementation.

## Concrete finite simplification

At `a=7,b=9` the critical interval is `c=9,...,48`,
containing **40** formats. Exact division separates these into
**23** distinct constant-critical-rank blocks. Instead of separately
computing 40 finite tangent witnesses, one can prove the 23 right
endpoints, obtaining the other 17 formats by projection. This is
a reduction of **verification targets**, not proof of the 23 endpoints.

The script `friedland_rank_plateaus.py --a 7 --b 9` prints every
exact integer interval. For other fixed a,b the number of blocks
differs; the procedure does not reduce all infinitely many (a,b)
to one finite collection.

## Relation to the larger proof architecture

1. Use known published results for `a≤4`, the fully balanced
   `(n,n,n)` line, and the critical boundary.
2. On all remaining square/rectangular families, use `grow`/
   `Border`/`Cross`, projection plateaus, and other uniform
   geometric specializations.
3. For remaining anchors, prove literal modular tangent surjectivity,
   lift through nonzero integral minors to ℂ, and conclude via
   `R1.generic_of_bounded`.
4. The **still open gap** is a uniform family of anchors / structural
   induction covering all a,b,c. The present plateau theorem is a
   proved *implication* and not a proof of the general conjecture.
