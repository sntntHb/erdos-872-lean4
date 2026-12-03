#!/usr/bin/env python3
"""Static scan, single-threaded (-j 1) Lean 4 compilation, and Lean.collectAxioms audit."""

from __future__ import annotations

import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
FC_DIR = ROOT / "open-math-agents" / ".oma" / "formal-conjectures"
ATTACK_DIR = pathlib.Path(__file__).resolve().parent
BASH = shutil.which("bash") or "/usr/bin/bash"

FORBIDDEN = [
    (r"(?<![\w.'])sorry(?![\w'])", "sorry"),
    (r"(?<![\w.'])admit(?![\w'])", "admit"),
    (r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial|scoped)[ \t]+)*axiom(?![\w'])", "axiom"),
    (r"(?<![\w.'])unsafe(?![\w'])", "unsafe"),
    (r"(?<![\w.'])implemented_by(?![\w'])", "implemented_by"),
    (r"(?<![\w.'])extern(?![\w'])", "extern"),
    (r"debug\.skipKernelTC", "debug.skipKernelTC"),
    (r"(?m)^[ \t]*#exit(?![\w'])", "#exit"),
    (r"(?<![\w.'])native_decide(?![\w'])", "native_decide"),
]

AUDIT_SNIPPET = """
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array String := #[]
  let mut n : Nat := 0
  for (c, _) in env.constants.map₂.toList do
    n := n + 1
    let axs ← _root_.Lean.collectAxioms c
    for a in axs do
      unless allowed.contains a do
        bad := bad.push s!"{c} uses {a}"
  if bad.isEmpty then
    IO.println s!"AXIOMS_OK decls={n} allowed=[propext, Classical.choice, Quot.sound]"
  else
    for b in bad do
      IO.println s!"BAD_AXIOM {b}"
"""


def strip_comments(src: str) -> str:
    s = re.sub(r"/-.*?-/", "", src, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    return s


def run_lake_lean(posix_target: str) -> subprocess.CompletedProcess[str]:
    cmd = (
        'export PATH="/c/Users/sntnt/.elan/bin:/usr/bin:$PATH"; '
        'cd /c/Users/sntnt/lefttosolve/open-math-agents/.oma/formal-conjectures && '
        f'lake env lean -j 1 "{posix_target}"'
    )
    return subprocess.run([BASH, "-lc", cmd], capture_output=True, text=True, encoding="utf-8")


def main() -> int:
    src_name = sys.argv[1] if len(sys.argv) >= 2 else "AbcFoundation.lean"
    out_name = sys.argv[2] if len(sys.argv) >= 3 else "lean_audit_output.txt"
    src_path = ATTACK_DIR / src_name
    out_path = ATTACK_DIR / out_name
    tmp_path = ATTACK_DIR / "_audit_tmp.lean"

    logs: list[str] = []
    src_text = src_path.read_text(encoding="utf-8")

    logs.append("=== 1. STATIC FORBIDDEN-TOKEN SCAN ===")
    stripped = strip_comments(src_text)
    hits = [name for pat, name in FORBIDDEN if re.search(pat, stripped)]
    if hits:
        logs.append(f"STATIC_SCAN_FAILED: {hits}")
        out_path.write_text("\n".join(logs) + "\n", encoding="utf-8")
        print("\n".join(logs))
        return 1
    logs.append("STATIC_SCAN_OK (0 forbidden tokens)")

    posix_src = f"/c/Users/sntnt/lefttosolve/attacks/erdos-abc-arsenal/{src_name}"
    posix_tmp = "/c/Users/sntnt/lefttosolve/attacks/erdos-abc-arsenal/_audit_tmp.lean"

    logs.append(f"\n=== 2. LAKE ENV LEAN -j 1 COMPILE ({src_name}) ===")
    res1 = run_lake_lean(posix_src)
    if res1.stdout.strip():
        logs.append(res1.stdout.strip())
    if res1.stderr.strip():
        logs.append(res1.stderr.strip())
    logs.append(f"COMPILE_EXIT_CODE={res1.returncode}")
    if res1.returncode != 0:
        out_path.write_text("\n".join(logs) + "\n", encoding="utf-8")
        print("\n".join(logs))
        return res1.returncode

    logs.append("\n=== 3. AXIOM AUDIT (Lean.collectAxioms) ===")
    try:
        tmp_path.write_text(src_text + "\n" + AUDIT_SNIPPET, encoding="utf-8")
        res2 = run_lake_lean(posix_tmp)
        if res2.stdout.strip():
            logs.append(res2.stdout.strip())
        if res2.stderr.strip():
            logs.append(res2.stderr.strip())
        logs.append(f"AUDIT_EXIT_CODE={res2.returncode}")
    finally:
        if tmp_path.exists():
            tmp_path.unlink()

    out_path.write_text("\n".join(logs) + "\n", encoding="utf-8")
    print("\n".join(logs))
    if res2.returncode != 0 or "AXIOMS_OK" not in (res2.stdout + res2.stderr):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
