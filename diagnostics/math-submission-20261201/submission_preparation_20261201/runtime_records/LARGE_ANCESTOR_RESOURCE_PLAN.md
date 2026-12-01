# Resource plan for the 8996-line accepted ancestor

## Identity

- Upstream checkout: `6e235ef60c6eda226038e53a43595abe1f8640d2`.
- Source: `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean`.
- Git blob: `f8a45ed409ecd994fdd0ad3d387956387a3cb379`.
- SHA-256: `0ec741ce252ff123ef0a9001df9fbaa06b25b9b46366534eb39093a387d3b44b`.
- Size: `511904` bytes, `8996` lines.
- Direct import: `OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1`.

These values identify the actual current ancestor, rather than a rewritten or shortened surrogate.

## First attempt

Use the unchanged current Open Math Agents checker and the exact recovered Formal Conjectures pin.
The local Formal Conjectures `lakefile.toml` already has this resource-only setting:

```toml
weakLeanArgs = ["-j1", "-M7000"]
```

Run the native Lake process with `LEAN_NUM_THREADS=1` and serialize all large checks across agents.
Record the source digest, process exit code, elapsed time, complete compiler log, and maximum child RSS.
The local runtime smoke check alone used `5192536` KiB RSS while importing the Mathlib umbrella.

The compiler resource arguments are not theorem changes and do not relax kernel checking, the implicit-variable policy, or the axiom audit.
The checker intentionally enables the historical implicit-variable settings for previously accepted ancestor libraries; the new reduction is checked with strict settings. Preserve this distinction exactly as specified by the current checker.

## If memory exhaustion recurs

Distinguish a reported Lean memory-limit exception from an external process kill.
Exit `137` alone does not establish which actor killed the process or prove an out-of-memory cause.

A second resource-only attempt can add:

```text
-DElab.async=false
```

Lean 4.33.1's `Lean/Elab/Frontend.lean` explicitly enables asynchronous elaboration for the command line when it has not been set. `-j1` controls workers but does not itself explicitly clear that option. Disabling asynchronous elaboration may reduce retained pending work. This is a diagnostic option; success and resource use must be measured, not assumed.

Do not remove hypotheses, replace proofs by assumptions, disable axiom checks, substitute trimmed ancestor files, or report an isolated helper build as an integrated success.

## If the cold dependency build reaches the checker timeout

The current checker gives imported-module builds a separate 1200-second limit.
A timeout while compiling several unchanged ancestors from scratch is different from a mathematical or elaboration error in the new submission.
Record the failed official attempt, complete the same exact ancestor module with a measured standalone Lake build, and rerun the unchanged official checker against the completed artifacts.
The final statement guard and axiom audit must still pass in that rerun.
Do not describe the standalone build by itself as official acceptance.

## Local primary references

- `lean-4.33.1-linux/src/lean/Lean/Shell.lean`: `-j` and `-M`, command-line worker-count default.
- `lean-4.33.1-linux/src/lean/Lean/CoreM.lean`: definition and documentation of `Elab.async`.
- `lean-4.33.1-linux/src/lean/Lean/Elab/Frontend.lean`: command-line default for asynchronous elaboration.
- `lean-4.33.1-linux/src/lean/lake/Lake/Config/LeanConfig.lean`: `weakLeanArgs` and its exclusion from the build trace.
- `lean-4.33.1-linux/src/lean/lake/Lake/Config/LeanLib.lean`: propagation of package resource arguments to modules.
- `lean_runtime_object.cpp`, retrieved from the exact official Lean commit: `LEAN_NUM_THREADS` is read by native `lean_init_task_manager`; hardware concurrency is a separate function.
- `../upstream/tools/check.sh`: historical ancestor settings, strict new-submission settings, statement guard, and axiom audit.

Official runtime source:

<https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/runtime/object.cpp>
