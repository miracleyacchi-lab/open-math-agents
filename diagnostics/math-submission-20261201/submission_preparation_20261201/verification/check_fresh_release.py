#!/usr/bin/env python3
"""Check frozen successful records, source hashes, and distinct audited names.

This performs no Lean compilation. It joins the six current successful records
and verifies that their accepted source files still match their recorded hashes.
"""

from __future__ import annotations

from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import re


ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
RECORDS = [
    ("prime_ray", "lean_new", "lean_new/verification/20261201T023927Z/verification.json"),
    ("friedland_aux", "lean_other", "lean_other/verification/20261201T020925Z/verification.json"),
    ("five_source", "source/five_source_prior", "verification/five_source_recheck/20261201T021851Z/verification.json"),
    ("coin", "lean_portfolio", "lean_portfolio/verification/20261201T022148Z/verification.json"),
    ("grid_extra", "lean_recovered_extra", "lean_recovered_extra/verification/20261201T022436Z/verification.json"),
    ("grid_extended", "lean_extended", "lean_extended/verification/20261201T025745Z/verification.json"),
]


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    packages = []
    all_names = []
    all_proof_sources = []
    for unit, source_root, record_relative in RECORDS:
        record_path = ROOT / record_relative
        data = json.loads(record_path.read_text())
        assert data["all_passed"], record_relative
        assert data["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
        assert "version 4.33.1," in data["lean_version"]
        for flag in ("-j1", "-DwarningAsError=true"):
            assert flag in data["compiler_flags"], (unit, flag)
        audit = data["axiom_audit"]
        assert audit["passed"] and not audit["unexpected_axioms"] and not audit["missing_theorems"]
        names = sorted(audit["theorems"])
        assert len(names) == audit["theorem_count"]
        for name, axioms in audit["theorems"].items():
            assert set(axioms) <= ALLOWED_AXIOMS, (name, axioms)
        all_names.extend(names)
        sources = []
        if unit == "five_source":
            for filename, expected in data["source_sha256"].items():
                path = ROOT / source_root / filename
                actual = digest(path)
                assert actual == expected, path
                is_proof = filename != "Erdos1052FiveSourceBoundAudit.lean"
                sources.append({"path": str(path.relative_to(ROOT)), "sha256": actual,
                                "matches_accepted_record": True, "proof_module": is_proof})
        else:
            for module in data["modules"]:
                assert module["passed"] and module["exit_code"] == 0
                path = ROOT / source_root / (module["module"] + ".lean")
                actual = digest(path)
                assert actual == module["source_sha256"], path
                sources.append({"path": str(path.relative_to(ROOT)), "sha256": actual,
                                "matches_accepted_record": True, "proof_module": True})
        for source in sources:
            contents = (ROOT / source["path"]).read_text()
            for option in ("autoImplicit", "relaxedAutoImplicit"):
                explicit_flag = f"-D{option}=false" in data["compiler_flags"]
                source_option = re.search(rf"^set_option {option} false$", contents,
                                          flags=re.MULTILINE) is not None
                assert explicit_flag or source_option, (unit, source["path"], option)
            source["both_implicit_modes_disabled"] = True
        proof_sources = [s["path"] for s in sources if s["proof_module"]]
        all_proof_sources.extend(proof_sources)
        packages.append({
            "unit": unit, "record": record_relative,
            "record_sha256": digest(record_path), "all_passed": True,
            "proof_modules": len(proof_sources),
            "audited_public_declarations": len(names),
            "sources": sources, "audited_fully_qualified_names": names,
        })
    duplicate_names = {name: n for name, n in Counter(all_names).items() if n > 1}
    assert not duplicate_names, duplicate_names
    assert len(all_proof_sources) == len(set(all_proof_sources)) == 20
    assert len(all_names) == len(set(all_names)) == 73
    extended_originals = []
    mapping_path = ROOT / "lean_extended/SOURCE_MAP.json"
    mapping = json.loads(mapping_path.read_text())
    for module in mapping["modules"]:
        original = ROOT / module["source_path"]
        output = ROOT / "lean_extended" / (module["module"] + ".lean")
        assert digest(original) == module["source_sha256"], original
        assert digest(output) == module["output_sha256"], output
        extended_originals.append({"module": module["module"],
                                   "original_source_sha256_matches": True,
                                   "prepared_source_sha256_matches": True})
    report = {
        "checked_utc": datetime.now(timezone.utc).isoformat(),
        "kind": "accepted-record and current-source integrity check; no recompilation",
        "all_passed": True, "package_count": len(packages),
        "proof_modules": len(all_proof_sources),
        "individually_audited_public_declarations": len(all_names),
        "distinct_audited_fully_qualified_names": len(set(all_names)),
        "duplicate_audited_names": duplicate_names,
        "all_current_source_hashes_match_accepted_records": True,
        "audit_driver_excluded_from_proof_module_count": True,
        "additional_audit_driver_source_hashes_checked": 1,
        "R2_integrated_check_counted": False,
        "historical_phase9_counted": False,
        "official_CI_acceptance_claimed": False,
        "extended_original_source_preservation": extended_originals,
        "packages": packages,
    }
    output_path = ROOT / "verification/FRESH_RELEASE_SOURCE_AUDIT.json"
    output_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print("PASS: 6 packages / 20 proof modules / 73 distinct audited public names")
    print("PASS: all 20 accepted proof-source hashes and the original audit-driver hash match")
    print("PASS: all four extended originals and prepared source hashes match")
    print(output_path)


if __name__ == "__main__":
    main()
