#!/usr/bin/env python3
"""
Static trust-base and axiom auditor for McspLean and Monograph.

Checks:
1. Comment-stripped scan across both Lake libraries for forbidden
   tokens (sorry, admit, axiom, native_decide, unsafe, implemented_by, extern, partial).
2. Optional (--check-axioms): executes each maintained axiom audit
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
    modules = sorted(f for lib in ("McspLean", "Monograph") for f in (repo_root / lib).rglob("*.lean"))
    lean_files = [repo_root / "McspLean.lean", repo_root / "Monograph.lean", *modules]
    hits: list[tuple[str, int, str]] = []
    total_lines = 0
    total_theorems = 0
    for f in lean_files:
        raw = f.read_text(encoding="utf-8")
        if f in modules:
            total_lines += len(raw.splitlines())
            total_theorems += len(re.findall(r"^(?:private\s+)?theorem\s+", raw, re.M))
        cleaned = strip_lean_comments(raw)
        for line_no, line in enumerate(cleaned.splitlines(), 1):
            if pat.search(line):
                hits.append((str(f.relative_to(repo_root)), line_no, line.strip()))
    return len(modules), total_lines, total_theorems, hits


def audit_axioms(repo_root: pathlib.Path, lake_bin: str, audit: str) -> list[str]:
    source = strip_lean_comments((repo_root / "scripts" / audit).read_text(encoding="utf-8"))
    names = re.findall(r"^#print\s+axioms\s+(\S+)\s*$", source, re.M)
    proc = subprocess.run(
        [lake_bin, "env", "lean", f"scripts/{audit}"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout, file=sys.stderr)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"{audit} failed with exit code {proc.returncode}")

    bad: list[str] = []
    checked: list[str] = []
    # Lean wraps long axiom lists. Match the complete declaration report while
    # continuing to reject diagnostics or unrelated text before or after it.
    for record in re.split(r"(?m)(?=^')", proc.stdout):
        line = " ".join(record.split())
        if not line:
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_dep:
            thm = m_dep.group(1)
            checked.append(thm)
            axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            extra = axioms - ALLOWED_AXIOMS
            if extra:
                bad.append(f"{thm}: disallowed axioms {sorted(extra)}")
        elif m_none:
            checked.append(m_none.group(1))
        else:
            bad.append(f"Unexpected output line: {line}")

    if not names or sorted(checked) != sorted(names) or len(set(names)) != len(names):
        bad.append(f"{audit} did not return a unique result for every listed declaration")
    if not bad:
        print(f"{audit}: {len(checked)} declarations checked within {sorted(ALLOWED_AXIOMS)}.")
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
        bad = []
        for audit in ("AuditAxioms.lean", "AuditMonographLegacy.lean", "AuditMonograph.lean"):
            bad.extend(audit_axioms(repo_root, args.lake, audit))
        if bad:
            for item in bad:
                print(f"  AXIOM ERROR: {item}", file=sys.stderr)
            return 1

    print("ALL TRUST-BASE CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
