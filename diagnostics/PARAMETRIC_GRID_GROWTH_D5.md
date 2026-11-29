# Fourth unbounded first-dimension family from a 7×85×85 base

**Published accepted seed:** The exact 7×85×85 local grid
certificate was already **Lean kernel accepted** against the
unmodified private \`SixSliceTensor.Grid.spans_of_cell\`, with
only standard axioms, in
[GitHub Actions run 46183422419](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46183422419).
The accepted theorem is \`SixSliceCertificate.Grid85.square85 :
SixSliceTensor.Spans 7 85 85 289\`. The present work reuses its
33 original GF(3) factor points without modification.

For every \(t\in\mathbb N\), put
\[
a_t=7+5t,\qquad g_t=17+12t,\qquad m_t=5g_t=85+60t.
\]
We have constructed exact GF(3) data and a symbolic
direct-sum growth argument for the partial infinite family
\[
\boxed{\operatorname{grank}_{\mathbb C}(a_t,m_t,m_t)
      =g_t^2=(17+12t)^2}.
\]

**This new growth induction is not yet formalized in Lean;
the full Friedland conjecture remains open.**

## Exact extension gadget

The base local cell has \(d=5,s=1,a=7,g=17\) and a
**175×177 full-row-rank GF(3) Jacobian**. The source
certificate has 17 U groups and 17 V groups sharing one
distinguished rank-one point. Its short factors are
\[
a_{00}=(1,1,1,1,0),\qquad b_{00}=(0,0,0,0,1).
\]

One increment adds **five** third-mode coordinates
and **twelve** new U/V groups. The twelve new
short and long factor quadruples have been matched to
the above distinguished vectors by invertible coordinate
transformations and fixed as exact base-three integer words in
[certify_parametric_grid_growth_d5.py](./certify_parametric_grid_growth_d5.py).

In each new \(5\times5\times5\) block, the variations
of the distinguished old point provide five W columns, while
the twelve new groups provide \(12×(5+5)=120\)
U/V columns. The resulting 125×125 matrix \(E\)
has a fully verified right inverse over GF(3):
all **15,625** entries of \(EE^{-1}=I\) were checked.

## Why all t follow mathematically

Pad old long factor vectors with zeros outside their original
seven-dimensional support and give each new group long-factor
vectors supported only in its own new five-dimensional
coordinate block. The special W variations are indexed by
the entire expanded third-mode dimension.

The local tangent Jacobian is therefore, up to coordinate
and column permutations, a direct sum
\[
J_t\simeq J_0\oplus E^{\oplus t},
\]
where \(J_0\) has shape 175×177 and E is the
125×125 invertible block. Hence the local map has
full row rank \(175+125t=25(7+5t)\).
The already-published private
\`SixSliceTensor.Grid.spans_of_cell\` lemma for \(d=5,s=1\)
turns a local full-rank witness for \(g=17+12t\)
into a global \(\mathrm{Spans}(a_t,5g_t,5g_t,g_t^2)\).

The critical lower bound agrees exactly, because
\[
a_t+2m_t-2=25a_t,\qquad
\left\lceil\frac{a_tm_t^2}{a_t+2m_t-2}\right\rceil=g_t^2.
\]

This is an actual uniform finite-block induction argument
for every \(t\), not an extrapolation from bounded
experiments. It proves only the specified subfamily and
requires a separate Lean formalization to be a fully
kernel-accepted result.

## Additional exact finite tests

| \(t\) | \(a_t\) | \(m_t\) | Predicted rank \(g_t^2\) | Local Jacobian |
|---:|---:|---:|---:|---|
| 0 | 7 | 85 | 289 | 175×177 |
| 1 | 12 | 145 | 841 | 300×302 |
| 2 | 17 | 205 | 1,681 | 425×427 |
| 3 | 22 | 265 | 2,809 | 550×552 |

The independent bitpacked GF(3) code reconstructs the
**actual local tangent entries** and exact right inverses for
these four cases. The four matrices have been checked with
\(30,625+90,000+180,625+302,500\)
right-inverse entries respectively. Their finite tests
support the symbolic direct-sum argument, but do not
replace the missing Lean proof of arbitrary-t block support.

## Remaining steps for complete formalization

1. Verify the new 125×125 fixed GF(3) inverse inside Lean.
2. Formally prove the arbitrarily many disjoint third-mode
   block decomposition using the upstream exact private
   \`Grid.LocalSpan\` definition.
3. Compose the accepted base theorem and the published
   grid gluing theorem to obtain the original \`IsGenericRank\`
   at every \(t\).
4. Derive a construction covering **all** admissible
   triples \(a,b,c\); this infinite sequence alone
   does not do so.
