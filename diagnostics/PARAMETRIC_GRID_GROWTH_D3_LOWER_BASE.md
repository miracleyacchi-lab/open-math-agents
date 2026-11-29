# Smaller base for the d=3 parametric grid construction

The previously created
[27×27 GF(3) gadget](../FriedlandGridExtensionGadget27.lean)
used the Lean-kernel-accepted local 8×3×3 base from 8×33×33
to derive the infinite square family
\[
(a,m,r)=(8+3t,33+12t,(11+4t)^2).
\]

**New exact finite certificate:** A 13-point GF(3) local
5×3×3 Jacobian of shape **45×47** has full row rank.
The 13 original rank-one factor triples, as base-three integer
words, are in
[\`certify_parametric_grid_growth_d3_q1.py\`](./certify_parametric_grid_growth_d3_q1.py).
Their common distinguished first two local factors are
\(a_{00}=(0,2,2), b_{00}=(2,2,2)\), exactly the same
vectors as in the already-constructed 27×27 gadget.
Therefore no gadget change or ad hoc matching is required.

The full local matrix is block diagonal after reindexing,
with one **45×47** base and \(t\) copies of the
**27×27** invertible gadget. For every \(t\ge0\), the
dimension-count formula satisfies
\[
a=5+3t,\quad g=7+4t,\quad m=3g=21+12t,\quad
a+2m-2=9a.
\]
Hence the published private grid-gluing theorem and
the dimension-count lower bound give
\[
\boxed{\operatorname{grank}_{\mathbb C}
 (5+3t,21+12t,21+12t)=(7+4t)^2}.
\]

This **contains the earlier 8×33×33 family** as the
subsequence starting at \(t=1\), but now reaches
first-axis dimension five.

The independent bitpacked exact GF(3) checker reconstructs
the actual local Jacobian and right inverse for
\(t=0,1,2,3,4,5\), covering 5×21×21 through
20×81×81. These are finite regression tests of an
arbitrarily extensible **direct-sum construction**, not the
basis of an invalid inference from finite samples.

**Formal status:** The original 8×33×33 grid witness
was Lean-kernel accepted in
[run 46203809329](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203809329).
The *new* 5×21 base and its all-t proof are not yet
kernel accepted. The full Friedland conjecture for arbitrary
ordered a,b,c remains open.
