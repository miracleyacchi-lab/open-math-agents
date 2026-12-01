# Erdős 1052 H2: global jump and adaptive cutoff, 2026-11-30

Conditional on the earlier, not fully formalized, 33-prime core in the odd-e/1951 branch. Not a solution to H2.

Upstream PR #42923 merged; parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, rechecked. No official desk operation.

Reproduce: `python global_jump.py > global_jump_result.json` (requires SciPy to propose multipliers and witness). `python adaptive_prefix.py > adaptive_prefix_result.json`; `python verify_global_jump.py` (standard library only; verifies exact multipliers and recomputes the model and adaptive upper); `python frontier_prefix_certificate.py > prior_prefix_recheck.json` (independent rerun of earlier prefix code). The model shares the earlier finite support sieve and assumes the mandatory core. No Lean runtime available; the two candidate lemmas are not kernel-verified.

The exact rational dual lower bound on additional v2 is >53, hence >=54. With core weight 98 and a=2 mod 4, a>=154, unchanged from previous run. Extra prime count >=16, unchanged. A 68-prime finite prefix remains feasible in the relaxation. For its ratio B, any extra prime r must satisfy B(1+1/r)<2, hence r>B/(2-B). This yields r>227903678, without assuming a bound on actual primes. For a frontier q, first parent p=2qk-1 <=100000000000 forces k<=floor(B/(2-B)), so all ordinary children of p must be in the known unowned frontier. Enumerate squarefree subsets of the frontier and factors 2^u5^v with u+v odd. Bound larger first parents by telescoping; all-large leaf paths by a geometric tail. The global majorant 2.000007557600532 becomes 2.000000144620933 after the adaptive cutoff. It remains above 2. This is not an exclusion of the new witness. The original 50-prime prefix exclusion was reproduced.

GitHub commits: adaptive script 36e95fc1ea2e43a7330df4adfc631b9ec396069e; Lean candidates bb97f6ac028c438c1a6ba9210577fea192faf52e; mathematical record a78b692e910a4d1025f244ec1fe4f4cdd53e1bb1.
