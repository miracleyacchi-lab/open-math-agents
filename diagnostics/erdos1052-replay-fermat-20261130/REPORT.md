# Erdős 1052 — recovered pinned replay and Fermat-filtered chain bounds (2026-11-30)

Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. All numerical branch results below require the earlier conditional 68-prime prefix S in the odd-e branch; no claim about the whole H2.

## Reproduction of the previous 77→72→69 calculation

Recovered the original files from the conversation attachment prefix_tree_20261130.zip (SHA256 666afb26297d2f26bd6d12063fd66b6ea5e11d0724a123e65fa82baf13416466).
- owner_chain.py: faf7dece1d23986b8820ac7dc1e2d2a60d01a9cac9383468945c796e98909285
- prior_result.json: 2fe21772c2df064e05ea1cac76a21909d795602ee8a52f2cd9eb31f592d68fc1
- owner_result.json: 94660766f1aa70078b6a92929f3262214665880cc5820731b873620b843b6a2d

All pins match. Ran owner_chain.py with prior_result.json; its output was byte-identical to owner_result.json. Five excluded first-prime cases: 3898628599, 3981408127, 3985999999, 3999804799, 3999996799. Ran pinned_deep_tree.py: output byte-identical to deep_result.json (SHA256 6632e23ebdb367989ffef7a439866d2befbfa259ba0002d84d5a70bcb2fb8257). Ran audit_closed.py: CLOSED_SUBTREES_EXACT_BOUND_AND_CHILD_COVERAGE_ACCEPTED, 3 subtrees, 54 nodes, 51 edges, 35 internal and 19 terminal. This resolves the earlier missing-input obstacle for reproduction from the archive, not a new independent proof of the previous numerical majorant. The GitHub copies of the three pinned input bytes have not been repaired; the recovered original bytes are bundled in the conversation output archive.

## New conditional majorant

For an ascending prime chain with p>1 and q>=2p-1,
((p+1)/p)*((q+1)/(q-1)) <= (p+1)/(p-1).
Cross-multiplication has nonnegative difference (p+1)(q-2p+1). Thus V0(p)=(p+1)/(p-1) majorizes the full remaining finite chain. Under the earlier 68-prefix assumptions, a successor multiplier c<C=2498 must be 2,5-smooth with odd u+v. For c>=C the bound at the smallest successor is Cp/(Cp-2). Recursively,
Vd(p)=(p+1)/p * max(1, Cp/(Cp-2), max_{c<C, admissible(cp-1)} V(d-1)(cp-1)).
A prime n>10000 must pass the small-prime divisor tests and b^(n-1)=1 mod n for bases 2,3,5,7,11. Each failure is a rigorous compositeness certificate. A pass is not a primality proof; retaining pseudoprimes can only increase the bound. The depth is a majorant recursion depth, not an assumed bound on actual chain length. Use min(old_path,Vd), and retain the prior rigorous tail remainder and packing rules. No assertion of a new fully verified global bound independent of those assumptions.

## Executed results (integer/Fraction comparisons)

- Depth 4: smooth-tail candidates 562→154. Cached tests: 12413 trial-divisor rejections, 2276 Fermat-witness rejections, 1498 retained. All 69 conditional upper bounds strictly improved, none closed. Nearest gap above 2: approx 2.3233e-11 at r=2906790499.
- Depth 8: still 69 cases, same nearest gap to reported precision.
- New conditional global cutoff: 3900969649→3121399999. Exact bound at the latter is <2 (approx 1.999999999732476). All 69 previously remaining cases already lie at or below the new cutoff; no additional elimination.
- Expanding candidate window to 5e12 for the two largest survivors: 340→588 retained rows; no closure. Deeper search: 1800-node budget exhausted, no new first-prime subtree. The exploratory traversal processed the smallest selected root first, and used mixed cached depth-4 and depth-12 majorants. Not counted as a homogeneous benchmark or a proof.
- Reproduce with python fermat_path.py 4, python fermat_path.py 8, python cutoff_replay.py, using the original pinned input files and deep_result.json. Exact outputs and auxiliary experiments are in the bundled conversation artifact replay_fermat_20261130.zip (SHA256 491d5b8b7726f3179adf100f7f629ef515f9a4610aca22794e59cd71f26848a0).
- SHA256 fermat_path.py: 91d6a16233834841154358d5d92c26f21af14127bc9416008e78dc6efb82e875; fermat_result.json: 03936550a42646348861c9757daeabd28ef7387c0ec935562ac6443c096e92dc; fermat_result_depth8.json: bf4fa2ab9ab8b7fac0addaf7e76b9c39e1a6f2c4dcca719cfd8f5ed6ca87dab6; cutoff_replay.json: fd299bcd90fda59c3b9ad47dea75d38144bb59f1f5e6d79c71363d8aa159dd28.
- Lean candidate: Erdos1052FermatPath.lean (chain_step, high_multiplier). No sorry/new axioms in source; Lean/lake and pinned Mathlib unavailable here, so no kernel acceptance or axiom audit. Formalization of the recursion and full search remains separate.
- Original H2 uniform upper bound: open. Manual phase6 tasks left untouched. No authenticated Left to Solve API action performed.
