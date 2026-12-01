#!/usr/bin/env python3
"""Build the reviewable, source-only submission archive from this workspace.

Preserve provenance paths. Do not package the Lean SDK, caches, git databases,
compiled proof objects, or transfer helpers. This script performs no network
request and does not submit a PR.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import shutil
import zipfile


PREP = Path(__file__).resolve().parents[1]
PREVIOUS = PREP.parent / "research_resume_20261201"
SKIP_PARTS = {".git", "__pycache__", "build", ".lake", "library_helpers"}
SKIP_SUFFIXES = {".olean", ".ilean", ".trace", ".pyc", ".index", ".tar"}


def copy_tree(source: Path, target: Path) -> None:
    if not source.exists():
        return
    paths = [source] if source.is_file() else source.rglob("*")
    for path in paths:
        if not path.is_file():
            continue
        relative = Path(path.name) if source.is_file() else path.relative_to(source)
        if any(part in SKIP_PARTS or (part.startswith(".") and part != ".github")
               for part in relative.parts):
            continue
        if path.suffix in SKIP_SUFFIXES:
            continue
        if path.name in {"publication_tree_first.json", "publication-local.index"}:
            continue
        if path == PREP / "verification/package_receipt.json":
            continue
        destination = target if source.is_file() else target / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, destination)


def successful_records() -> list[dict]:
    specifications = [
        ("prime_ray", "lean_new/verification/20261201T023927Z/verification.json", 7, 32, "lean_new"),
        ("friedland_aux", "lean_other/verification/20261201T020925Z/verification.json", 5, 10, "lean_other"),
        ("five_source", "verification/five_source_recheck/20261201T021851Z/verification.json", 1, 9, "source/five_source_prior"),
        ("coin_arithmetic", "lean_portfolio/verification/20261201T022148Z/verification.json", 1, 2, "lean_portfolio"),
        ("grid_extra", "lean_recovered_extra/verification/20261201T022436Z/verification.json", 2, 5, "lean_recovered_extra"),
        ("grid_and_circuits", "lean_extended/verification/20261201T025745Z/verification.json", 4, 15, "lean_extended"),
    ]
    output = []
    all_theorems: set[str] = set()
    for name, relative, modules, theorems, source_directory in specifications:
        path = PREP / relative
        record = json.loads(path.read_text(encoding="utf-8"))
        assert record["all_passed"], name
        assert record["axiom_audit"]["passed"], name
        assert record["axiom_audit"]["theorem_count"] == theorems, name
        names = set(record["axiom_audit"]["theorems"])
        assert not names.intersection(all_theorems), (name, names.intersection(all_theorems))
        all_theorems.update(names)
        if name == "five_source":
            module_rows = [{"module": "Erdos1052FiveSourceBound",
                            "source_sha256": record["source_sha256"]["Erdos1052FiveSourceBound.lean"]}]
            for filename, digest in record["source_sha256"].items():
                assert hashlib.sha256((PREP / source_directory / filename).read_bytes()).hexdigest() == digest
        else:
            module_rows = record["modules"]
        assert len(module_rows) == modules, name
        for module in module_rows:
            source = PREP / source_directory / (module["module"] + ".lean")
            assert hashlib.sha256(source.read_bytes()).hexdigest() == module["source_sha256"], source
        output.append({"unit": name, "proof_modules": modules, "audited_theorems": theorems,
                       "record": "submission_preparation_20261201/" + relative,
                       "record_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                       "local_kernel_accepted": True, "official_ci_acceptance_claimed": False})
    return output


def accepted_reductions() -> list[dict]:
    specifications = [
        ("erdos1052_r2", "erdos1052-r2.json", "r2_integrated/attempt_03_bridge_fixed"),
        ("friedland_seven_split", "friedland-seven-split.json", "friedland_integrated/attempt_02_warm"),
    ]
    output = []
    for unit, config_name, attempt in specifications:
        config = json.loads((PREP / "submissions" / config_name).read_text())
        source = PREP / "submissions" / config["source_file"]
        source_sha256 = hashlib.sha256(source.read_bytes()).hexdigest()
        run_path = PREP / "verification" / attempt / "run.json"
        verdict_path = run_path.with_name("verdict.json")
        run = json.loads(run_path.read_text())
        verdict = json.loads(verdict_path.read_text())
        assert source_sha256 == config["source_sha256"] == run["source_sha256"], unit
        assert run["status"] == "completed" and run["exit_code"] == 0, unit
        assert verdict["verdict"] == "accepted" and verdict["ok"], unit
        output.append({
            "unit": unit, "source_sha256": source_sha256,
            "local_commit": config["expected_head_sha"],
            "local_complete_official_checker_accepted": True,
            "verdict_record": "submission_preparation_20261201/verification/" + attempt + "/verdict.json",
            "verdict_sha256": hashlib.sha256(verdict_path.read_bytes()).hexdigest(),
            "run_record": "submission_preparation_20261201/verification/" + attempt + "/run.json",
            "run_sha256": hashlib.sha256(run_path.read_bytes()).hexdigest(),
            "checked_upstream_commit": run["upstream_head"],
            "remote_pr_created": False, "github_ci_acceptance_claimed": False,
        })
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    if output == PREP or PREP in output.parents:
        raise ValueError("Output must be outside the source preparation directory")
    if output.exists() and any(output.iterdir()):
        raise ValueError("Output must be empty; choose a new directory to avoid stale files")
    output.mkdir(parents=True, exist_ok=True)
    packaged = output / "submission_preparation_20261201"
    for relative in ["inventory", "papers", "submissions", "lean_new", "lean_other",
                     "lean_portfolio", "lean_recovered_extra", "lean_extended", "source/phase9",
                     "source/five_source_prior", "source/other_math", "source/erdos_prior_extra", "source/fork_recovery",
                     "source/upstream_rules", "source/github_readonly", "verification", "release"]:
        copy_tree(PREP / relative, packaged / relative)
    copy_tree(PREP / "source/current_upstream_target_files.json",
              packaged / "source/current_upstream_target_files.json")
    for name in ["RUNTIME_STATUS.md", "verification.json", "final_handoff.json", "lean_install_verified.json",
                 "formal_conjectures_1052_build_result.json", "LARGE_ANCESTOR_RESOURCE_PLAN.md",
                 "local_resource_options.json", "run_measured.py"]:
        copy_tree(PREP / "runtime" / name, packaged / "runtime_records" / name)
    copy_tree(PREVIOUS, output / "research_resume_20261201")
    copy_tree(PREP / "source/phase9/LICENSE", output / "LICENSE")
    copy_tree(PREP / "release/PACKAGE_README.md", output / "README.md")
    records = successful_records()
    status = {
        "assembled_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "scope": "all recovered worthwhile unsubmitted mathematics, with duplicates and open obligations identified",
        "fresh_local_proof_modules": sum(row["proof_modules"] for row in records),
        "fresh_audited_theorems": sum(row["audited_theorems"] for row in records),
        "fresh_verified_units": records,
        "historical_phase9": {"proof_modules": 66, "source_files": 282,
                              "source_hashes_rechecked": True, "all_modules_rebuilt_this_turn": False},
        "historical_source_budget": {"proof_modules": 9, "axiom_reports": 29,
                                     "source_and_log_hashes_rechecked": True,
                                     "all_modules_rebuilt_this_turn": False,
                                     "record": "submission_preparation_20261201/verification/source_budget_historical_audit.json"},
        "final_main_compatibility_record": "submission_preparation_20261201/verification/FINAL_MAIN_COMPATIBILITY.json",
        "formal_reduction_records": [
            "submission_preparation_20261201/submissions/erdos1052_r2/SUBMISSION.json",
            "submission_preparation_20261201/submissions/friedland_seven_split/ELIGIBILITY.json",
            "submission_preparation_20261201/submissions/friedland_seven_split/SUBMISSION.json",
        ],
        "formal_reductions": accepted_reductions(),
        "publication_attempt_record": "submission_preparation_20261201/verification/publication_attempt.json",
        "upstream_original_conjectures_solved": False,
        "runtime_and_compiled_artifacts_included": False,
    }
    (output / "STATUS.json").write_text(json.dumps(status, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    manifest = []
    for path in sorted(output.rglob("*")):
        if path.is_file() and path not in {output / "MANIFEST.json", output / "SHA256SUMS"}:
            manifest.append({"path": str(path.relative_to(output)), "bytes": path.stat().st_size,
                             "sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    (output / "MANIFEST.json").write_text(json.dumps({"files": manifest}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (output / "SHA256SUMS").write_text("".join(row["sha256"] + "  " + row["path"] + "\n" for row in manifest), encoding="utf-8")
    archive = output.with_suffix(".zip")
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as target:
        for path in sorted(output.rglob("*")):
            if path.is_file():
                target.write(path, output.name + "/" + str(path.relative_to(output)))
    receipt = {"directory": str(output), "archive": str(archive), "files": len(manifest) + 2,
               "archive_bytes": archive.stat().st_size,
               "archive_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
               "fresh_local_proof_modules": status["fresh_local_proof_modules"],
               "fresh_audited_theorems": status["fresh_audited_theorems"]}
    (PREP / "verification/package_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
