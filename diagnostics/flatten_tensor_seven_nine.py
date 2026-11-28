#!/usr/bin/env python3
"""Assemble the locally Lean-checked 63-module 7x9x9 proof into one source file.

Run from .oma/formal-conjectures with Python 3. Does not overwrite any
original certificate, chunk or linker.
"""
from pathlib import Path
import re
import sys

root = Path.cwd()
core = root / "TensorSevenNineCore.lean"
linker = root / "TensorSevenNineComplete.lean"
chunks = [root / f"TensorSevenNineChunk_{i}_{j}.lean"
          for i in range(7) for j in range(9)]
target = root / "TensorSevenNineStandalone.lean"
reduction = ("import OMAReductions."
             "R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2")
sources = [core, *chunks, linker]
missing = [p.name for p in sources if not p.is_file()]
if missing:
    sys.exit("Missing source files: " + ", ".join(missing))

def body(p):
    lines = []
    for line in p.read_text(encoding="utf-8").splitlines():
        if re.fullmatch(r"import\s+[\w.]+\s*", line):
            continue
        if re.fullmatch(r"\s*#print\s+axioms\s+OMA\.solution\s*", line):
            continue
        lines.append(line)
    return "\n".join(lines).strip() + "\n"

header = core.read_text(encoding="utf-8").splitlines()[:5]
if reduction not in header or "import Mathlib" not in header:
    sys.exit("Unexpected Core imports")
parts = [body(core)]
for p in chunks:
    chunk = body(p)
    if ("namespace OMA.TensorSevenNine" not in chunk or
            "end OMA.TensorSevenNine" not in chunk):
        sys.exit("Unexpected chunk namespace: " + p.name)
    parts.append(chunk)
final = body(linker).replace(
    "/-- Complex tangent surjectivity for the concrete 7 × 9 × 9 format,",
    "/- Complex tangent surjectivity for the concrete 7 × 9 × 9 format,")
if "theorem OMA.solution :" not in final:
    sys.exit("Missing OMA.solution in final linker")
parts.append(final)
assembled = reduction + "\nimport Mathlib\n\n" + "\n\n".join(parts)
if assembled.count("theorem OMA.solution :") != 1:
    sys.exit("Unexpected number of final theorems")
if len(assembled.encode("utf-8")) > 512*1024:
    sys.exit("Upstream size limit (512 KiB) exceeded")
target.write_text(assembled, encoding="utf-8")
print(f"GENERATED {target.name}: {len(assembled.encode('utf-8'))} bytes")
print("63 chunks inlined; only upstream reduction and Mathlib imports remain.")
print("Run: lake env lean TensorSevenNineStandalone.lean")
print("If successful, run the official linter and tools/check.sh on a proof copy.")
