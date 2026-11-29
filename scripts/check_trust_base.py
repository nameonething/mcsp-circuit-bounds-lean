#!/usr/bin/env python3
"""
Static trust-base and axiom auditor for McspLean and Monograph.

Checks:
1. Check both root import closures, the archived source and declaration
   inventory, and forbidden code tokens in the two libraries. Compare the
   module, theorem and audit counts published in the README and the
   verification ledger with the checkout.
2. Optional (--check-axioms): execute the three named axiom audits and
   reject repeated declarations or dependencies outside
   {propext, Classical.choice, Quot.sound}.
"""

import argparse
from hashlib import sha256
import pathlib
import re
import subprocess
import sys

FORBIDDEN_TOKENS = [
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "extern",
    "partial",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_COMMAND = re.compile(r"^#print\s+axioms\s+(\S+)\s*$", re.M)
LEAN_LITERAL = re.compile(r'''"(?:\\[\s\S]|[^"\\])*"|'(?:\\[^\n]|[^'\\\n])' ''', re.X)
RAW_OPEN = re.compile(r'r(#+)?"')
IMPORT_LINE = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w. ]+)")
# A theorem may carry attributes such as `@[simp]` and modifiers on its own line.
THEOREM = re.compile(r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|nonrec)[ \t]+)*(?:theorem|lemma)\s+", re.M)
AUDITS = ("AuditAxioms.lean", "AuditMonographLegacy.lean", "AuditMonograph.lean")


def strip_lean_comments(src: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i] == "r":
            opening = RAW_OPEN.match(src, i)
            if opening:
                closing = '"' + (opening[1] or "")
                finish = src.find(closing, opening.end())
                if finish >= 0:
                    end = finish + len(closing)
                    out.append(src[i:end])
                    i = end
                    continue
        if depth == 0 and src[i] in "\"'":
            literal = LEAN_LITERAL.match(src, i)
            if literal:
                out.append(literal[0])
                i = literal.end()
                continue
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            out.append(" ")
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            out.append(" ")
            depth -= 1
            i += 2
        else:
            out.append(src[i] if depth == 0 else ("\n" if src[i] == "\n" else " "))
            i += 1
    return "".join(out)


def local_imports(cleaned: str) -> set[str]:
    imports = set()
    for line in cleaned.splitlines():
        text = line.strip()
        if not text or text in {"module", "prelude"}:
            continue
        match = IMPORT_LINE.fullmatch(text)
        if match is None:
            break
        imports.update(name for name in match[1].split()
                       if name.split(".", 1)[0] in {"McspLean", "Monograph"})
    return imports


def audit_static_tokens(repo_root: pathlib.Path) -> tuple[int, int, int, list[tuple[str, int, str]]]:
    pat = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")
    modules = sorted(f for lib in ("McspLean", "Monograph") for f in (repo_root / lib).rglob("*.lean"))
    lean_files = [repo_root / "McspLean.lean", repo_root / "Monograph.lean", *modules]
    hits: list[tuple[str, int, str]] = []
    imports: dict[str, set[str]] = {}
    total_lines = 0
    total_theorems = 0
    for f in lean_files:
        raw = f.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)
        if f in modules:
            total_lines += len(raw.splitlines())
            total_theorems += len(THEOREM.findall(cleaned))
        name = ".".join(f.relative_to(repo_root).with_suffix("").parts)
        imports[name] = local_imports(cleaned)
        for line_no, line in enumerate(cleaned.splitlines(), 1):
            if pat.search(line):
                hits.append((str(f.relative_to(repo_root)), line_no, line.strip()))
    pending = ["McspLean", "Monograph"]
    reached = set()
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(imports.get(name, ()))
    missing = set(imports) - reached
    if missing:
        raise ValueError(f"Lean sources outside both root import closures: {sorted(missing)}")
    return len(modules), total_lines, total_theorems, hits


def audit_legacy_inventory(repo_root: pathlib.Path) -> None:
    """Match every archived source and its public theorem inventory to the actual checkout."""
    source = (repo_root / "Monograph" / "LegacySources.md").read_text(encoding="utf-8")
    sections = re.findall(r"^## \x60([\w.]+)\x60\n(.*?)(?=^## |\Z)", source, re.M | re.S)
    names = []
    if len(sections) != 37 or len({module for module, _ in sections}) != 37:
        raise ValueError("The archived inventory must identify its 37 distinct Lean modules")
    for module, body in sections:
        path = repo_root.joinpath(*module.split(".")).with_suffix(".lean")
        digest = sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        if not re.search(r"^Integrated SHA-256 \x60" + digest + r"\x60\.$", body, re.M):
            raise ValueError(f"Archived Lean source digest differs for {module}")
        found = re.findall(r"^- \x60([\w.]+)\x60$", body, re.M)
        if not re.search(r"^Public theorems \(" + str(len(found)) + r"\)$", body, re.M):
            raise ValueError(f"Public theorem count differs for {module}")
        names.extend(found)
    audit = (repo_root / "scripts" / "AuditMonographLegacy.lean").read_text(encoding="utf-8")
    expected = AUDIT_COMMAND.findall(strip_lean_comments(audit))
    if len(set(names)) != 290 or sorted(names) != sorted(expected) or len(names) != 290:
        raise ValueError("Archived theorem inventory differs from the 290 named axiom checks")
    print("Verified 37 archived Lean source digests and 290 public audit entries.")


def audit_published_counts(repo_root: pathlib.Path, modules: int, theorems: int) -> None:
    """Keep the counts stated in the README and the verification ledger equal to the checkout."""
    listed = [len(AUDIT_COMMAND.findall(strip_lean_comments(
        (repo_root / "scripts" / audit).read_text(encoding="utf-8")))) for audit in AUDITS]
    manifest = (repo_root / "lake-manifest.json").read_text(encoding="utf-8")
    packages = re.search(r'"packages"\s*:\s*\[(.*?)\]', manifest, re.S)
    dependencies = len(re.findall(r'"name"\s*:', packages[1])) if packages else -1
    actual = (modules, theorems, sum(listed), dependencies)

    readme = (repo_root / "README.md").read_text(encoding="utf-8")
    row = re.search(r"^\|([^\n]+)\|\n\|[ :|-]+\|\n"
                    r"\| Lean modules \| theorems \| axiom-audited declarations \| external dependencies \|$",
                    readme, re.M)
    stated = tuple(int(cell.replace(",", "")) for cell in row[1].split("|")) if row else None
    if stated != actual:
        raise ValueError(f"README.md states the counts {stated}; this checkout has {actual} "
                         "(modules, theorems, audited declarations, dependencies)")

    ledger = (repo_root / "docs" / "monograph" / "verification.md").read_text(encoding="utf-8")
    sentence = re.search(r"scanned ([\d,]+) Lean modules for proof escapes and checked the axiom dependencies of "
                         r"([\d,]+) distinct named declarations\. The core list contributed ([\d,]+), the archival "
                         r"list ([\d,]+), and the continuation list ([\d,]+)\.", ledger)
    stated = tuple(int(n.replace(",", "")) for n in sentence.groups()) if sentence else None
    if stated != (modules, sum(listed), *listed):
        raise ValueError(f"The verification ledger states {stated}; this checkout has "
                         f"{(modules, sum(listed), *listed)} (modules, audited declarations, then each audit list)")
    reference = (repo_root / "McspLean" / "README.md").read_text(encoding="utf-8")
    unlisted = sorted(path.stem for path in (repo_root / "McspLean").glob("*.lean")
                      if f"]({path.name})" not in reference)
    if unlisted:
        raise ValueError(f"McspLean/README.md does not list these modules: {unlisted}")
    print("The counts published in README.md and the verification ledger match this checkout, "
          "and the library reference lists every McspLean module.")


def audit_axioms(repo_root: pathlib.Path, lake_bin: str, audit: str, seen: set[str]) -> list[str]:
    source = strip_lean_comments((repo_root / "scripts" / audit).read_text(encoding="utf-8"))
    names = AUDIT_COMMAND.findall(source)
    proc = subprocess.run(
        [lake_bin, "env", "lean", "-DwarningAsError=true", f"scripts/{audit}"],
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
    repeated = seen.intersection(names)
    if repeated:
        bad.append(f"{audit} repeats declarations from another audit: {sorted(repeated)}")
    seen.update(names)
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
    parser.add_argument("--check-axioms", action="store_true", help="Also run all three named Lean axiom audits")
    parser.add_argument("--lake", default="lake", help="Path to lake executable (default: lake)")
    args = parser.parse_args()

    repo_root = pathlib.Path(__file__).resolve().parent.parent
    n_mods, total_lines, total_thms, hits = audit_static_tokens(repo_root)
    print(f"Static audit: {n_mods} modules, {total_lines} lines, {total_thms} theorems, forbidden code hits = {len(hits)}")
    if hits:
        for path, ln, text in hits:
            print(f"  FORBIDDEN: {path}:{ln}: {text}", file=sys.stderr)
        return 1
    audit_legacy_inventory(repo_root)
    audit_published_counts(repo_root, n_mods, total_thms)

    if args.check_axioms:
        bad = []
        seen: set[str] = set()
        for audit in AUDITS:
            bad.extend(audit_axioms(repo_root, args.lake, audit, seen))
        if bad:
            for item in bad:
                print(f"  AXIOM ERROR: {item}", file=sys.stderr)
            return 1

    print("ALL TRUST-BASE CHECKS PASSED." if args.check_axioms else "STATIC TRUST-BASE CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
