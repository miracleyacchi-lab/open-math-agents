#!/usr/bin/env python3
"""Generate a candidate Lean 4.33.1-compatible Lucas/Pratt proof.

The original Formal Conjectures pin uses Mathlib v4.33.1, which lacks
Mathlib.Tactic.Primality and Lean core Nat.powMod. We instead use the
existing Mathlib.NumberTheory.LucasPrimality theorem and a small
kernel-computable radix-16 modular powering checker.

Input: diagnostics/erdos1052_e67_pratt_certificate.py
       diagnostics/Erdos1052SixtySevenExclusion.lean
Output: a *scratch* Lean file. No untrusted axioms and no 'sorry'.

EXPERIMENTAL: the generator and output must be compiled against the
exact pinned environment before any Lean acceptance may be claimed.
"""
from __future__ import annotations
import runpy
import sys
from pathlib import Path

if len(sys.argv) != 4:
    raise SystemExit("usage: generate_erdos1052_e67_pinned.py CERT.py OLD.lean OUT.lean")
cert_path, old_path, output_path = map(Path, sys.argv[1:])
cert_data=runpy.run_path(str(cert_path))
Q=int(cert_data["Q"])
CERT=cert_data["CERT"]
assert len(CERT)==31
assert 6*Q==5**67+1

helper=r"""
namespace PrimePratt

/-- Radix-16 modular exponentiation whose intermediates remain small.
Unlike Nat.powMod, this works on the pinned Lean 4.33.1 toolchain. -/
@[expose] def powMod16 (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else (powMod16 b (e / 16) m)^16 * b^(e % 16) % m

theorem powMod16_def (b e m : ℕ) :
    powMod16 b e m = b^e % m := by
  fun_induction powMod16 b e m with
  | case1 => simp
  | case2 e _ ih =>
    simp [ih, ← ZMod.natCast_eq_natCast_iff', ← pow_mul,
      ← pow_add, Nat.div_add_mod']

/-- Full, checkable Lucas certificate. The special q=2 check both
shows the required nontriviality and supplies the Fermat check.
Only small modular powers are computed by the kernel. -/
@[expose] def lucasCheck (p a : ℕ) (fac : List (ℕ × ℕ)) : Bool :=
  p % 2 == 1 &&
  powMod16 a ((p-1)/2) p == p-1 &&
  fac.all (fun f => f.1 == 2 || powMod16 a ((p-1)/f.1) p != 1) &&
  (fac.map (fun f => f.1 ^ f.2)).prod == p-1

/-- A successful computation proves primality, provided *all* factors
of p-1 in the certificate have already been proved prime. -/
theorem prime_of_lucasCheck {p a : ℕ} {fac : List (ℕ × ℕ)}
    (hprime : ∀ f ∈ fac, f.1.Prime) (h : lucasCheck p a fac = true) :
    p.Prime := by
  simp only [lucasCheck, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨hodd, hpow2⟩, hpow⟩, hprod⟩ := h
  have hp : 2 < p := by
    grind [List.prod_eq_zero_iff, pow_eq_zero_iff', Nat.Prime.ne_zero]
  have hneg : (a : ZMod p)^((p-1)/2) = -1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod,
        ← powMod16_def, hpow2, Nat.cast_pred (by omega),
        ZMod.natCast_self, zero_sub]
  refine lucas_primality p a ?_ fun q hq hqp h1 => ?_
  · rw [← Nat.mul_div_cancel' (by omega : 2 ∣ p-1),
      pow_mul', hneg, neg_one_sq]
  · obtain ⟨_, hx, hqf⟩ := hq.prime.dvd_prod_iff.mp (hprod ▸ hqp)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hprime f hf)).mp
      (hq.dvd_of_dvd_pow hqf)
    rcases hpow f hf with h2 | hne
    · haveI : Fact (2 < p) := ⟨hp⟩
      exact (ZMod.neg_one_ne_one (n := p))
        (by rwa [h2, hneg] at h1)
    · apply hne
      rw [powMod16_def, ← ZMod.val_natCast,
        Nat.cast_pow, h1, ZMod.val_one'' (by omega)]

"""
# For numbers below 1024 use the pinned norm_num primality prover.
big=[n for n in sorted(CERT) if n>1024]
lines=[helper]
for n in big:
    row=CERT[n]
    # The authoritative portable certificate stores (root, factors).
    # Also support the earlier dict-based diagnostic if encountered.
    if isinstance(row, tuple):
        root, original_factors = row
    else:
        root, original_factors = row["root"], row["factors"]
    factors=sorted((int(p),int(e)) for p,e in original_factors.items())
    assert n-1==__import__("math").prod(p**e for p,e in factors)
    fs="["+", ".join(f"({p}, {e})" for p,e in factors)+"]"
    lines.extend([
      f"/-- Complete Lucas/Pratt certificate for {n}. -/",
      f"theorem prime_{n} : Nat.Prime {n} := by",
      f"  apply prime_of_lucasCheck (p := {n}) (a := {root})",
      f"    (fac := {fs})",
      "  · intro f hf",
      "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf",
      "    rcases hf with "+" | ".join("h"+str(i) for i in range(len(factors)))
    ])
    for i,(p,e) in enumerate(factors):
        rhs=f"prime_{p}" if p>1024 else f"(by norm_num : Nat.Prime {p})"
        lines.append(f"    · simpa [h{i}] using {rhs}")
    lines.append("  · decide +kernel")
    lines.append("")
lines.extend([
  f"#print axioms prime_{Q}",
  "end PrimePratt",
  ""
])
old=old_path.read_text(encoding="utf-8")
# The auditor uses the *public fully qualified* declaration name.
# A Lean 'private theorem' receives a compiler-generated internal name
# and would pass kernel compilation yet fail this exact name audit.
prime_7717_decl="theorem prime_7717 : Nat.Prime 7717 := by"
if prime_7717_decl not in old:
    raise SystemExit(
        "prime_7717 must remain a public theorem for pinned #print axioms audit")
old_import="import Mathlib.Tactic.Primality"
assert old_import in old
old=old.replace(old_import,"import Mathlib.NumberTheory.LucasPrimality")
begin=old.index("theorem Q_prime : Nat.Prime Q := by")
stop=old.index("private theorem Q_divides_five_pow_sixtyseven_add_one",begin)
old=old[:begin]+f"""theorem Q_prime : Nat.Prime Q := by
  change Nat.Prime {Q}
  exact PrimePratt.prime_{Q}

"""+old[stop:]
namespace="namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3\n"
assert old.count(namespace)==1
old=old.replace(namespace,namespace+"\n".join(lines)+"\n",1)
# Remove the outdated comment that the unsupported new tactic was available.
old=old.replace("with explicit `primality (cert := .witnesses [...])` Lean certificates",
                "with a generated, radix-16 Lucas certificate")
old=old.replace("import Mathlib.NumberTheory.LucasPrimality\n","import Mathlib.NumberTheory.LucasPrimality\n\nset_option maxRecDepth 12000\nset_option maxHeartbeats 0\n")
output_path.write_text(old,encoding="utf-8")
print("GENERATED_PINNED_LUCAS_LEAN",output_path)
print("LUCAS_CERTIFICATES_EXPANDED",len(big))
print("GENERATED_BYTES",len(old.encode("utf-8")))
print("STATUS","not Lean-checked")
