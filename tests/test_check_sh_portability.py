#!/usr/bin/env python3
"""Regression tests for Windows-friendly, cache-preserving official proof checks."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "tools/check.sh").read_text(encoding="utf-8")


class CheckScriptCompatibility(unittest.TestCase):
    def test_pin_read_is_utf8_with_relative_path(self):
        self.assertIn('open("data/catalog.json", encoding="utf-8")', SOURCE)
        with tempfile.TemporaryDirectory() as temp:
            tmp = Path(temp)
            (tmp / "data").mkdir()
            (tmp / "data/catalog.json").write_text(
                json.dumps({"meta": {"upstreamCommit": "abc123"}, "unicode": "数学"},
                           ensure_ascii=False),
                encoding="utf-8",
            )
            cmd = [sys.executable, "-I", "-X", "utf8", "-c",
                   'import json; print(json.load(open("data/catalog.json", '
                   'encoding="utf-8"))["meta"]["upstreamCommit"])']
            result = subprocess.run(cmd, cwd=tmp, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(result.stdout.strip(), "abc123")

    @unittest.skipIf(os.name == "nt", "Bash integration runs on Linux CI")
    def test_reduction_copy_is_exact_and_cache_preserving(self):
        begin = SOURCE.index('  for R in "$ROOT"/reductions/*.lean; do')
        end = SOURCE.index("\n  done\n", begin) + len("\n  done\n")
        body = SOURCE[begin:end]
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp)
            repo = base / "repo"
            fc = base / "fc"
            (repo / "reductions").mkdir(parents=True)
            fc.mkdir()
            original = repo / "reductions" / "Some.problem.R1.lean"
            original.write_text("alpha", encoding="utf-8")
            script = ('set -euo pipefail\nROOT="$1"\ncd "$2"\n'
                      'mkdir -p OMAReductions\n' + body)
            def sync():
                result = subprocess.run(
                    ["bash", "-c", script, "bash", str(repo), str(fc)],
                    capture_output=True, text=True,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
            sync()
            dest = fc / "OMAReductions" / "R_Some_problem_R1.lean"
            self.assertEqual(dest.read_text(encoding="utf-8"), "alpha")
            os.utime(dest, (946684800, 946684800))
            mtime = dest.stat().st_mtime_ns
            sync()
            self.assertEqual(dest.stat().st_mtime_ns, mtime)
            original.write_text("omega", encoding="utf-8")
            sync()
            self.assertEqual(dest.read_text(encoding="utf-8"), "omega")


if __name__ == "__main__":
    unittest.main()
