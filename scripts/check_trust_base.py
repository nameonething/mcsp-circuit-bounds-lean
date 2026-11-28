#!/usr/bin/env python3
"""
Static trust-base & axiom auditor for McspLean.

Checks:
1. Comment-stripped scan across McspLean.lean and McspLean/*.lean for forbidden
   tokens (sorry, admit, axiom, native_decide, unsafe, implemented_by, extern, partial).
2. Optional (--check-axioms): executes `lake env lean scripts/AuditAxioms.lean`
   and verifies every audited theorem depends strictly on a subset of
   {propext, Classical.choice, Quot.sound}.
"""

import argparse
import pathlib
import re
import subprocess
import sys

FORBIDDEN_TOKENS = [
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "extern",
    "partial",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            out.append(src[i] if depth == 0 else ("\n" if src[i] == "\n" else " "))
            i += 1
    return "".join(out)


def audit_static_tokens(repo_root: pathlib.Path) -> tuple[int, int, int, list[tuple[str, int, str]]]:
    pat = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")
    lean_files = [repo_root / "McspLean.lean"] + sorted((repo_root / "McspLean").glob("*.lean"))
    hits: list[tuple[str, int, str]] = []
    total_lines = 0
    total_theorems = 0
    for f in lean_files:
        raw = f.read_text(encoding="utf-8")
        if f.parent.name == "McspLean":
            total_lines += len(raw.splitlines())
            total_theorems += len(re.findall(r"^(?:private\s+)?theorem\s+", raw, re.M))
        cleaned = strip_lean_comments(raw)
        for line_no, line in enumerate(cleaned.splitlines(), 1):
            if pat.search(line):
                hits.append((str(f.relative_to(repo_root)), line_no, line.strip()))
    return len(lean_files) - 1, total_lines, total_theorems, hits


def audit_axioms(repo_root: pathlib.Path, lake_bin: str) -> list[str]:
    proc = subprocess.run(
        [lake_bin, "env", "lean", "scripts/AuditAxioms.lean"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout, file=sys.stderr)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"AuditAxioms.lean failed with exit code {proc.returncode}")

    bad: list[str] = []
    checked = 0
    for line in proc.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_dep:
            checked += 1
            thm = m_dep.group(1)
            axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            extra = axioms - ALLOWED_AXIOMS
            if extra:
                bad.append(f"{thm}: disallowed axioms {sorted(extra)}")
        elif m_none:
            checked += 1
        else:
            bad.append(f"Unexpected output line: {line}")

    if checked == 0:
        bad.append("No theorems were checked by AuditAxioms.lean")
    else:
        print(f"Axiom audit: {checked} headline theorems checked, all within {sorted(ALLOWED_AXIOMS)}.")
    return bad


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit McspLean trust base and axioms.")
    parser.add_argument("--check-axioms", action="store_true", help="Also run lake env lean scripts/AuditAxioms.lean")
    parser.add_argument("--lake", default="lake", help="Path to lake executable (default: lake)")
    args = parser.parse_args()

    repo_root = pathlib.Path(__file__).resolve().parent.parent
    n_mods, total_lines, total_thms, hits = audit_static_tokens(repo_root)
    print(f"Static audit: {n_mods} modules, {total_lines} lines, {total_thms} theorems, forbidden code hits = {len(hits)}")
    if hits:
        for path, ln, text in hits:
            print(f"  FORBIDDEN: {path}:{ln}: {text}", file=sys.stderr)
        return 1

    if args.check_axioms:
        bad = audit_axioms(repo_root, args.lake)
        if bad:
            for item in bad:
                print(f"  AXIOM ERROR: {item}", file=sys.stderr)
            return 1

    print("ALL TRUST-BASE CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
