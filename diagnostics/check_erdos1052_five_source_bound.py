#!/usr/bin/env python3
"""Build the source bound in the pinned project and audit its actual axioms.

Python 3.11+ and an existing pinned Formal Conjectures checkout are required.
Use --fetch-cache to fetch only the four Mathlib import closures.
The checker adds one lean_lib target and copies the proof into that checkout;
it preserves the existing Lake options and does not modify dependency source.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib


FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
MODULE = "Erdos1052FiveSourceBound"
IMPORTS = (
    "Mathlib.Algebra.BigOperators.Associated",
    "Mathlib.Algebra.Ring.GeomSum",
    "Mathlib.Data.Nat.Factorization.Basic",
    "Mathlib.Tactic.NormNum",
)
THEOREMS = (
    "two_pow_mod_125",
    "exists_odd_mul_fifty_of_125_dvd",
    "two_pow_fifty_add_one_dvd_of_125_dvd",
    "forty_one_and_one_hundred_one_dvd_of_125_dvd",
    "source_41_101_collision",
    "not_dvd_125_of_balance",
    "source_factorization_five_le_two",
    "source_padicValNat_five_le_two",
    "unitary_balance_source_bound",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    here = Path(__file__).resolve().parent
    repo = here.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fc", type=Path,
        default=Path(os.environ.get("OMA_FC", repo / ".oma/formal-conjectures")),
    )
    parser.add_argument("--lake", default=shutil.which("lake") or "lake")
    parser.add_argument("--fetch-cache", action="store_true")
    parser.add_argument("--log", type=Path,
                        default=here / "erdos1052_five_source_bound_build_output.txt")
    parser.add_argument("--report", type=Path,
                        default=here / "erdos1052_five_source_bound_verification.json")
    args = parser.parse_args()
    fc = args.fc.resolve()
    log_parts = []
    report = {"status": "failed", "checked_at_utc": datetime.now(timezone.utc).isoformat()}

    def emit(text):
        text = str(text)
        log_parts.append(text)
        print(text, flush=True)

    def run(command, *, show=True):
        if show:
            emit("COMMAND: " + " ".join(map(str, command)))
        result = subprocess.run(command, cwd=fc, text=True, encoding="utf-8",
                                errors="replace", stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=1800)
        if show and result.stdout:
            emit(result.stdout.rstrip())
        if result.returncode:
            raise RuntimeError(f"Command failed with exit code {result.returncode}: {command}")
        return result.stdout.strip()

    try:
        if not fc.is_dir():
            raise RuntimeError("Formal Conjectures checkout not found; run tools/oma.sh setup or pass --fc.")
        catalog = repo / "data/catalog.json"
        if catalog.exists():
            current_pin = json.loads(catalog.read_text(encoding="utf-8"))["meta"]["upstreamCommit"]
            if current_pin != FC_COMMIT:
                raise RuntimeError("Repository catalog pin differs from this verified artifact.")
        if run(["git", "rev-parse", "HEAD"], show=False) != FC_COMMIT:
            raise RuntimeError("Formal Conjectures checkout is not at the verified commit.")
        if (fc / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
            raise RuntimeError("Unexpected Lean toolchain.")
        manifest = json.loads((fc / "lake-manifest.json").read_text(encoding="utf-8"))
        mathlib_pin = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
        if mathlib_pin != MATHLIB_COMMIT:
            raise RuntimeError("Unexpected pinned Mathlib revision.")
        if args.fetch_cache:
            run([args.lake, "exe", "cache", "get", *IMPORTS])
        mathlib = fc / ".lake/packages/mathlib"
        if run(["git", "-C", str(mathlib), "rev-parse", "HEAD"], show=False) != MATHLIB_COMMIT:
            raise RuntimeError("Mathlib checkout does not match the manifest.")
        run(["git", "-C", str(mathlib), "diff", "--quiet", "HEAD", "--"], show=False)

        source = here / f"{MODULE}.lean"
        audit = here / f"{MODULE}Audit.lean"
        target = fc / source.name
        source_hash = sha256(source)
        shutil.copyfile(source, target)
        config_path = fc / "lakefile.toml"
        config_text = config_path.read_text(encoding="utf-8")
        config = tomllib.loads(config_text)
        options = config.get("leanOptions", {})
        if options.get("autoImplicit") is not False or options.get("relaxedAutoImplicit") is not False:
            raise RuntimeError("The original strict implicit-variable options are missing.")
        libraries = config.get("lean_lib", [])
        matches = [item for item in libraries if item.get("name") == MODULE]
        if matches and matches != [{"name": MODULE}]:
            raise RuntimeError("The proof target already exists with unexpected custom options.")
        if not matches:
            config_path.write_text(config_text + f'\n[[lean_lib]]\nname = "{MODULE}"\n', encoding="utf-8")

        emit("PINNED_FORMAL_CONJECTURES=" + FC_COMMIT)
        emit("PINNED_MATHLIB=" + MATHLIB_COMMIT)
        emit("SOURCE_SHA256=" + source_hash)
        lean_version = run([args.lake, "env", "lean", "--version"])
        run([args.lake, "--wfail", "build", MODULE])
        emit("LAKE_BUILD_ACCEPTED")
        axiom_log = run([args.lake, "env", "lean", "-DautoImplicit=false",
                         "-DrelaxedAutoImplicit=false", str(audit)])
        reports = {}
        for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", axiom_log, re.S):
            reports[name] = {a.strip() for a in axioms.replace("\n", " ").split(",") if a.strip()}
        for name in re.findall(r"'([^']+)' does not depend on any axioms", axiom_log):
            reports[name] = set()
        for short_name in THEOREMS:
            name = MODULE + "." + short_name
            if name not in reports:
                raise RuntimeError("Missing axiom report: " + name)
            forbidden = reports[name] - ALLOWED_AXIOMS
            if forbidden:
                raise RuntimeError(f"Forbidden axioms in {name}: {sorted(forbidden)}")
        if sha256(target) != source_hash or sha256(source) != source_hash:
            raise RuntimeError("Source changed during verification.")
        olean = fc / ".lake/build/lib/lean" / f"{MODULE}.olean"
        if not olean.is_file():
            raise RuntimeError("The compiled module was not produced.")
        report.update(
            status="accepted", formal_conjectures_commit=FC_COMMIT,
            mathlib_commit=MATHLIB_COMMIT, lean_toolchain=TOOLCHAIN,
            lean_version=lean_version, source_sha256=source_hash,
            olean_sha256=sha256(olean),
            lake_manifest_sha256=sha256(fc / "lake-manifest.json"),
            lake_build_exit_code=0, warnings_as_errors=True,
            axioms={name: sorted(reports[name]) for name in sorted(reports)},
        )
        emit(f"AXIOM_AUDIT_ACCEPTED: {len(THEOREMS)} declarations; standard whitelist only")
        emit("ERDOS1052_FIVE_SOURCE_BOUND_LEAN_ACCEPTED")
        return 0
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as error:
        report["error"] = str(error)
        emit("VERIFICATION_FAILED: " + str(error))
        return 1
    finally:
        args.log.parent.mkdir(parents=True, exist_ok=True)
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.log.write_text("\n".join(log_parts) + "\n", encoding="utf-8")
        args.report.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    sys.exit(main())
