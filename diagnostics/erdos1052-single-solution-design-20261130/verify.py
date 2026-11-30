#!/usr/bin/env python3
"""Verify the stated finite/algebraic scope; this does not prove H2."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mathlib", type=Path, required=True)
    args = ap.parse_args()
    mathlib = args.mathlib.resolve()
    out = ROOT / "verification"
    out.mkdir(exist_ok=True)
    manifest = json.loads((ROOT / "pr_snapshots/manifest.json").read_text())
    source_checks = []
    for row in manifest:
        local = ROOT / "pr_snapshots" / (f"pr{row['n']}_" + Path(row["path"]).name)
        data = local.read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        assert digest == row["sha"], (str(local), digest, row["sha"])
        source_checks.append({"file": str(local.relative_to(ROOT)), "git_blob_sha": digest})
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=mathlib, text=True).strip()
    mathlib_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip()
    assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    assert mathlib_sha == "0df444a360eaa60ab8c11dca51a86af692955474"

    with tempfile.TemporaryDirectory(prefix="erdos1052-single-solution-") as fresh:
        jobs = []
        for name in ("ConditionalCompression", "InternalDefect"):
            jobs.append((name, ["lake", "env", "lean", "--root", str(ROOT), str(ROOT / (name + ".lean")),
                         "-o", str(Path(fresh) / (name + ".olean"))], mathlib, True))
        for name, relative, extra in (
            ("source_completeness", "source_completeness_probe.py", ["120"]),
            ("root_order", "root_order_probe.py", ["1000000"]),
            ("pr42_negative_control", "pr_snapshots/pr42_erdos1052_global_budget_audit.py", []),
            ("pr49_precision", "pr_snapshots/pr49_erdos1052_finite_precision_bridge_audit.py", []),
        ):
            jobs.append((name, [sys.executable, "-I", str(ROOT / relative), *extra], ROOT, False))

        def run(job):
            name, cmd, cwd, is_lean = job
            result = subprocess.run(cmd, cwd=cwd, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=600)
            (out / (name + ".log")).write_text(result.stdout)
            assert result.returncode == 0, (name, result.returncode, result.stdout[-3000:])
            axioms = {}
            if is_lean:
                parsed = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
                assert len(parsed) == 5, (name, parsed, result.stdout)
                for theorem, raw in parsed:
                    used = {a.strip() for a in raw.split(",") if a.strip()}
                    assert used <= ALLOWED_AXIOMS, (theorem, used)
                    axioms[theorem] = sorted(used)
                assert "sorryAx" not in result.stdout
            return {"name": name, "exit_code": 0, "fresh_lean_output": is_lean,
                    "axioms": axioms, "log": "verification/" + name + ".log"}

        with ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(run, jobs))
    report = {
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "lean_version": version, "mathlib_commit": mathlib_sha,
        "reviewed_source_hashes": source_checks, "checks": results,
        "theorem_axiom_lists_checked": sum(len(x["axioms"]) for x in results),
        "original_h2_proved": False, "compression_estimate_proved": False,
        "forest_formalized": False,
        "scope": "Conditional arithmetic closure, exact frontier algebra, and finite controls only.",
    }
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"ok": True, "source_hashes": len(source_checks),
                      "checks": len(results), "axiom_lists": report["theorem_axiom_lists_checked"],
                      "original_h2_proved": False, "compression_estimate_proved": False}, indent=2))

if __name__ == "__main__":
    main()
