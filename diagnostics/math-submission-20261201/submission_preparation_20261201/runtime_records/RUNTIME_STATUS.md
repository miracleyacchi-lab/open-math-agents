# Lean runtime recovery — 2026-12-01

The local Lean runtime and the pinned Mathlib dependency environment are usable.
Both the repaired Erdős 1052 R2 reduction and the prepared Friedland seven-family split passed the complete unchanged local official checker, including their actual ancestor imports, root-qualified statement guards, and final axiom audits.
The runtime smoke check and the two complete submission checks are recorded separately below.

## Exact versions

| Component | Verified revision |
|---|---|
| Open Math Agents initial checkout | `6e235ef60c6eda226038e53a43595abe1f8640d2` |
| Open Math Agents final checker checkout | `31c30ca6899c6dd1a66b267570edeed880b662a1` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean | `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Lake | `5.0.0-src+819816b` |

The Formal Conjectures revision comes from the current Open Math Agents `data/catalog.json`.
Its `lean-toolchain` and `lake-manifest.json` agree with the recovered Lean and Mathlib versions.
All eight transitive package revisions were checked against Mathlib's manifest.
Formal Conjectures shares these exact package checkouts through local symbolic links.

## SDK integrity and cache

The official asset was downloaded from:

<https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst>

The release metadata came from:

<https://api.github.com/repos/leanprover/lean4/releases/tags/v4.33.1>

- Asset size: `570405234` bytes.
- SHA-256: `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
- Both size and digest were verified before extraction.
- The official Mathlib cache command downloaded and decompressed all `8690` requested artifacts and exited with code `0`.
- These are prebuilt upstream Mathlib artifacts; this was not a local rebuild of every Mathlib source module.
- The disposable SDK archive and compressed cache files were then removed, reclaiming `1013823634` bytes. Installed SDK files, all sources, extracted cache artifacts, and integrity receipts remain.

Normal public Git and HTTPS reads succeeded. No credential substitution or access-control workaround was used.

## Runtime smoke check

`RuntimeSmoke.lean` imports Mathlib and proves three small ring, prime, and coprimality statements using proof-producing tactics. It contains no `sorry` and no `native_decide`.

The compiler ran with:

```text
-j1 -M7000 -DautoImplicit=false -DrelaxedAutoImplicit=false
```

Result:

- Exit code: `0`.
- Elapsed time: `105.58` seconds.
- Maximum child RSS: `5192536` KiB (about `4.95` GiB).
- Axiom reports contained only `propext`, `Classical.choice`, and `Quot.sound`.

The large memory use comes from this umbrella-import smoke workload. It is a reason to serialize further umbrella-import checks and use focused imports for new small modules.

## Project build status

The focused `--wfail` build of `FormalConjectures.ErdosProblems.«1052»` completed with exit code `0`.
The build compiled `282` project modules and reported `8987` successful build jobs in total, including already available dependencies.
Its project import closure is large because `FormalConjecturesUtil` imports the shared `FormalConjecturesForMathlib` umbrella.
Elapsed time was `579.635` seconds and maximum child RSS was `3198448` KiB (about `3.05` GiB).

This checkout has one deliberate local resource configuration change:

```toml
weakLeanArgs = ["-j1", "-M7000"]
```

This changes compiler resource settings for project modules. It does not change theorem sources, dependency revisions, or the Lake build trace. The exact before/after configuration digests are recorded in `local_resource_options.json`.

For the later standalone rebuild of the large accepted ancestor, the resource arguments were extended with `-DElab.async=false` and `--profile`. That change is recorded separately in `retry_resource_options.json`. The first unchanged official R2 checker attempt reached its 1200-second imported-module build budget after successfully building the first three ancestors; its source and checker digests remained unchanged.

The exact 8996-line ancestor subsequently compiled successfully in `2307.070` seconds, with maximum child RSS `5417228` KiB (about `5.17` GiB). Its source SHA-256 remained `0ec741ce252ff123ef0a9001df9fbaa06b25b9b46366534eb39093a387d3b44b`. Profiling reports substantial elaboration work, including one declaration taking `403` seconds. No ancestor proof was changed. This resolves that local ancestor-compilation obstacle, but does not by itself establish that the new reduction passes its final guard and axiom audit.

The complete R2 checker subsequently accepted the repaired submission against the newer Open Math Agents revision `31c30ca6899c6dd1a66b267570edeed880b662a1`, using its unchanged normal checker mode. The current checker SHA-256 is `6c797d8d6116a0fde8088d99aff05cc52e65e2a31f9d0727dec272ddd6060115`. The pinned mathematics and relevant ancestor source files are unchanged across these two Open Math Agents revisions. All attempts are retained under `../verification/r2_integrated/`.

## R2 integration history and exact accepted source

| Stage | Observed result |
|---|---|
| First official cold check, original source | Imported-module build reached the 1200-second budget; the new submission had not yet been checked. |
| Exact large ancestor, standalone build | Exit `0` after `2307.070` seconds; source unchanged. |
| Latest official check, original source | Rejected because the bridge annotation had the wrong product scope; errors appeared at the bridge proof and its use by `main`. |
| One-line bridge annotation repair | Changed the conclusion annotation to explicit `Finset.prod P (fun p : ℕ => p + 1)`. The previously checked core, H1, H2, bridge proof body, main proof, and parent hypotheses were preserved. |
| Latest official check, repaired source | Exit `0`, verdict `accepted`, in `165.971` seconds. The root-qualified statement guard passed and the main theorem's axioms were only `propext`, `Classical.choice`, and `Quot.sound`. |

The accepted source SHA-256 is:

```text
7884d55d4077d0d2e571b88d20cf89cab99e91cba7583666d665aec996185c33
```

The preserved original source SHA-256 is:

```text
5237bdc89cc5594c9e5574d98a4fccb8d9d2acd9cf4ef0f8b3fed028fd9d76da
```

This is a real type correction, not a formatting change. In the pinned Mathlib, the product notation's body uses precedence `67`, while Lean's `+` has precedence `65`. Consequently, the old unparenthesized `∏ p ∈ P, p+1` grouped as `(∏ p ∈ P, p) + 1`. The explicit function in the repair specifies the intended product of the individual successors.

The successful result is local acceptance by the unchanged official checker. It is not a claim of publication or upstream CI acceptance. The result is a reduction with two open hypotheses; neither child has been proved by this check.

## Friedland integration history and exact accepted source

The prepared seven-family split passed the unchanged normal official checker at the same Open Math Agents revision `31c30ca6899c6dd1a66b267570edeed880b662a1`.
Its mathematical source was not changed during integration. Preparation had only removed an original diagnostic `#print axioms main` command, which is forbidden in the submitted source.

| Stage | Observed result |
|---|---|
| First official check | Fault while building the 4291-line second ancestor; that Lean process exited with code `1`. The new submission had not been reached. |
| Exact second ancestor, complete-log retry | Exit `0` in `609.257` seconds, maximum child RSS `7111628` KiB. Source, dependency pins, and resource options were unchanged. |
| Second normal official check | Exit `0`, verdict `accepted`, in `95.759` seconds. Maximum child RSS was `6379592` KiB (about `6.08` GiB). |

The first fault's precise cause remains unknown: the official checker retained only the final 6000 characters of the build log, which did not include the initial diagnostic. The complete-log retry succeeded under the same resource settings. This history does not justify labeling the first fault as a proven memory-limit error, a source error, or a timeout.

All three staged ancestors were checked byte-for-byte against their source files and current-main Git blobs. Their successful Lake traces are retained. The actual checker-generated submission, including the root-qualified guard and axiom query, was copied while the final check was running.

The accepted source SHA-256 is:

```text
54935d342c3e257c96a28c5c7d0f46ac8dc387c72902fbb94fe91e093ff792c5
```

The final main theorem's axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
The seven-family child and the residual square-family child both remain open. This is local official-checker acceptance of the reduction, with no claim that the children were proved or that publication/upstream CI has completed.

The complete history and final verdict are in `../verification/friedland_integrated/`. `attempt_01/` preserves the initial fault, `ancestor_full_log/` preserves the unchanged successful retry, and `attempt_02_warm/` contains the accepted complete check.

## Resource-option scope

The Lake process also receives `LEAN_NUM_THREADS=1`. Lean's native runtime supports that environment variable for its task-manager initialization. Direct Lean CLI checks should still pass `-j1` explicitly, because the CLI obtains its default worker count through a separate hardware-concurrency path.

The local `weakLeanArgs` resource options apply to the ancestor modules built by Lake. For each final submission, the direct Lean command was exactly the one in the unchanged official checker; it was not replaced with a custom checker command. Heavy ancestor builds were serialized, and no additional Lean job remains running from this recovery work.

## Using the recovered runtime

```bash
source /workspace/scratch/8ae63d7eac75/submission_preparation_20261201/runtime/activate.sh
cd "$ERDOS_LEAN_RUNTIME_ROOT/mathlib"
lake env lean -j1 -M7000 -DautoImplicit=false -DrelaxedAutoImplicit=false /absolute/path/to/File.lean
```

For Formal Conjectures and Open Math Agents integration checks, use:

```bash
source /workspace/scratch/8ae63d7eac75/submission_preparation_20261201/runtime/activate.sh
export OMA_FC="$ERDOS_LEAN_RUNTIME_ROOT/formal-conjectures"
export LEAN_NUM_THREADS=1
```

The exact upstream checker still needs to run against each actual submission. The runtime smoke result must not be used as a substitute for that check.

## Evidence files

- `lean_release_source.json` and `lean_install_verified.json`: official SDK origin and integrity.
- `dependency_fetch.json`: exact Mathlib transitive package heads.
- `formal_conjectures_recovery.json`: exact Formal Conjectures head and shared package mapping.
- `cache_result.json`: successful official cache retrieval.
- `runtime_smoke_result.json` and `runtime_smoke.log`: exact smoke command, resource measurement, and axiom reports.
- `local_resource_options.json`: local resource-only Lake configuration change.
- `formal_conjectures_1052_build.log` and `formal_conjectures_1052_build_result.json`: successful focused Formal Conjectures build log and resource measurements.
- `disposable_download_cleanup.json`: disposal of reproducible download files.
