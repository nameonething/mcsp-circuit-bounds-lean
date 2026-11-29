"""Verify the master, its chapter edition, and the accompanying replay payloads."""

import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import posixpath
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
MASTER = DOCS / "Levin-MCSP-Master-Monograph.md"
READER = DOCS / "monograph"
ANCHOR = re.compile(r'^<a id="([\w.-]+)"></a>\s*$', re.M)
SECTION = re.compile(r'^<a id="([\w.-]+)"></a>\n+#{2,6} ([^\n]+)', re.M)
PAYLOAD = re.compile(r"^<!-- master-source (\S+) ([a-f0-9]{64}) -->\n"
                     r"~~~~~~~[a-z0-9]+\n(.*?)^~~~~~~~$", re.M | re.S)
PARTS = ("model", "foundations", "records", "writers", "selection", "questions",
         "quad", "record", "pnp", "current-results", "supplements", "open", "verification")
SOURCE_MANIFEST = ROOT / "research" / "embedded-sources.sha256"
REPORT_INDEX = ROOT / "research" / "reports" / "index.json"
REPORTS_BEGIN = "<!-- research-reports-start -->"
REPORTS_END = "<!-- research-reports-end -->"


def safe_path(root, name):
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts or "\\" in name or ":" in name:
        raise ValueError(f"Invalid manifest path {name!r}")
    resolved = (root / path).resolve()
    if not resolved.is_relative_to(root.resolve()):
        raise ValueError(f"Path outside destination {name!r}")
    return resolved


def sources(book, extract):
    entries = {}
    bodies = {}
    for name, expected, body in PAYLOAD.findall(book):
        safe_path(ROOT, name)
        data = body.encode("utf-8")
        if name in entries or sha256(data).hexdigest() != expected:
            raise ValueError(f"Embedded digest or unique path check failed for {name}")
        entries[name] = expected
        if extract is not None:
            bodies[name] = data
    recorded = read_manifest(SOURCE_MANIFEST)
    if entries != recorded or len(entries) != 76 or book.count("<!-- master-source-count 76 -->") != 1:
        raise ValueError("The embedded files differ from the supplied master manifest")
    if extract is not None:
        if extract.exists():
            raise ValueError(f"Extraction destination already exists: {extract}")
        extract.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=extract.parent) as tmp:
            output = Path(tmp) / "sources"
            for name, data in bodies.items():
                path = safe_path(output, name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
            output.rename(extract)
    print(f"Verified all {len(entries)} original embedded source digests.")


def read_manifest(path):
    pairs = [line.split(maxsplit=1) for line in path.read_text(encoding="utf-8-sig").splitlines() if line.strip()]
    result = {name: digest for digest, name in pairs}
    if len(result) != len(pairs):
        raise ValueError(f"Repeated path in {path}")
    return result


def check_navigation(paths):
    """Check relative page and evidence links in the maintained navigation documents."""
    for page in paths:
        content = page.read_text(encoding="utf-8")
        content = re.sub(r"(?ms)^(`{3,}|~{3,})[^\n]*\n.*?^\1\s*$", "", content)
        for match in re.finditer(r"\]\(([^)\s]+)\)", content):
            dest = match[1]
            if dest.startswith(("#", "http:", "https:", "mailto:", "data:")):
                continue
            local, _, fragment = dest.partition("#")
            target = (page.parent / unquote(local)).resolve()
            if not target.is_relative_to(ROOT) or not target.exists():
                raise ValueError(f"Missing navigation target {dest} in {page.relative_to(ROOT)}")
            if target == MASTER and fragment and f'<a id="{fragment}"></a>' not in MASTER.read_text(encoding="utf-8"):
                raise ValueError(f"Unknown master fragment {fragment} in {page.name}")


def verify_files(root, files):
    for name, digest in files.items():
        if sha256(safe_path(root, name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Digest mismatch for {root.name}/{name}")


def report_chapters():
    """Include the complete reports in the master while preserving their local navigation."""
    index = json.loads(REPORT_INDEX.read_text(encoding="utf-8"))
    chapters = []
    for number, report in enumerate(index, 1):
        path = safe_path(REPORT_INDEX.parent, report["file"])
        lines = path.read_text(encoding="utf-8").splitlines()
        if not lines or not lines[0].startswith("# "):
            raise ValueError(f"Missing Markdown report title in {path.name}")
        anchors = re.findall(r'^<a id="section-(?:a-)?\d+"></a>$', "\n".join(lines), re.M)
        if len(anchors) != report["sections"] or "## Contents" not in lines:
            raise ValueError(f"Numbered sections or contents differ in {path.name}")
        key = f"supplement-{number:02}"
        title = lines[0][2:]
        body = [f'<a id="{key}"></a>', "", f"### 10.{number}  {title}", "",
                f"[Standalone Markdown edition](../research/reports/{path.name})", ""]
        fence = None
        ids = set(ANCHOR.findall("\n".join(lines)))
        for line in lines[1:]:
            marker = re.match(r"^ {0,3}(`{3,}|~{3,})", line)
            if marker:
                mark = marker[1]
                if fence is None:
                    fence = mark
                elif mark[0] == fence[0] and len(mark) >= len(fence):
                    fence = None
            elif fence is None:
                if line.startswith("[Monograph contents]("):
                    continue
                anchor = ANCHOR.fullmatch(line)
                if anchor:
                    body.append(f'<a id="{key}-{anchor[1]}"></a>')
                    continue
                def resolve(match):
                    target = match[1]
                    if target.startswith(("http:", "https:", "mailto:", "data:")):
                        return match[0]
                    if target.startswith("#"):
                        if target[1:] in ids:
                            return "](#" + key + "-" + target[1:] + ")"
                        return "](../research/reports/" + path.name + target + ")"
                    if not re.search(r"(?:\.[A-Za-z0-9]{1,8}(?:#|$)|^\.{1,2}/)", target):
                        return match[0]
                    return "](" + posixpath.normpath(posixpath.join("../research/reports", target)) + ")"
                line = re.sub(r"\]\(([^)\s]+)\)", resolve, line)
                h = re.match(r"^(#{1,6}) (.+)$", line)
                if h:
                    line = "#" * min(6, len(h[1]) + 2) + " " + h[2]
            body.append(line)
        if fence is not None:
            raise ValueError(f"Unclosed Markdown code fence in {path.name}")
        chapters.append("\n".join(body).rstrip())
    return "\n\n".join(chapters)


def chapter_files(book):
    narrative, _, tail = book.partition("<!-- master-source-count 76 -->")
    headings = {m[1]: (m.start(), m[2]) for m in SECTION.finditer(narrative)}
    chunks = []
    for i, part in enumerate(PARTS):
        start, title = headings[part]
        end = headings[PARTS[i + 1]][0] if i + 1 < len(PARTS) else len(narrative)
        first = 0 if i == 0 else start
        cuts = [(first, title)]
        for m in SECTION.finditer(narrative, start, end):
            if m.start() - cuts[-1][0] >= 52_000 and end - m.start() >= 9_000:
                cuts.append((m.start(), m[2]))
        for j, (a, heading) in enumerate(cuts):
            b = cuts[j + 1][0] if j + 1 < len(cuts) else end
            chunks.append((part, title, heading, f"{part}-{j+1:02}.md", narrative[a:b]))
    links = {key: "../../" + MASTER.name for key in ANCHOR.findall(tail)}
    for _, _, _, name, content in chunks:
        for key in ANCHOR.findall(content):
            if key in links:
                raise ValueError(f"Duplicate book anchor {key}")
            links[key] = name

    result = {}
    groups = {}
    for part, title, heading, name, content in chunks:
        def rebase(match):
            dest = match[1]
            if dest.startswith("#"):
                target = links.get(dest[1:])
                if target is None:
                    raise ValueError(f"Unknown master anchor {dest} in {name}")
                return "](" + ("" if target == name else target) + dest + ")"
            local, _, fragment = dest.partition("#")
            target = (DOCS / local).resolve()
            if not target.is_relative_to(ROOT) or (target != READER / "README.md" and not target.is_file()):
                raise ValueError(f"Missing local citation {dest} in {name}")
            return "](../../" + local + ("#" + fragment if fragment else "") + ")"
        # Adapt Markdown destinations in prose. Preserve the executable replay and source examples.
        fence = None
        lines = []
        for line in content.splitlines(keepends=True):
            marker = re.match(r"^ {0,3}(`{3,}|~{3,})", line)
            if marker:
                mark = marker[1]
                if fence is None:
                    fence = mark
                elif mark[0] == fence[0] and len(mark) >= len(fence):
                    fence = None
            elif fence is None:
                line = re.sub(r"\]\((#[\w.-]+|(?:\.\.?/|monograph/)[^\s)]+)\)", rebase, line)
            lines.append(line)
        header = "[Contents](../README.md) · [Verification ledger](../verification.md)\n\n"
        result[READER / "read" / name] = header + "".join(lines).strip() + "\n"
        groups.setdefault((part, title), []).append((heading, name))
    index = [
        "# Levin’s question and the Minimum Circuit Size Problem",
        "Read the current results for the graph-cutoff theorem, its hypotheses, and the matching example. "
        "The verification ledger links each claim to its proof or finite check. "
        "[Current results](read/current-results-01.md) · [Verification ledger](verification.md) · "
        f"[Complete master and embedded replay sources](../{MASTER.name})",
    ]
    for (_, title), entries in groups.items():
        index.extend(["## " + title, "\n".join(f"- [{label}](read/{name})" for label, name in entries)])
    result[READER / "README.md"] = "\n\n".join(index) + "\n"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-reader", action="store_true", help="synchronize Part 10 and regenerate the chapter edition")
    parser.add_argument("--extract-to", type=Path, help="also extract the embedded sources into this directory")
    parser.add_argument("--run-replays", action="store_true", help="also execute each portable research replay")
    args = parser.parse_args()
    book = MASTER.read_text(encoding="utf-8")
    if book.count(REPORTS_BEGIN) != 1 or book.count(REPORTS_END) != 1:
        raise ValueError("Missing markers for the complete research supplements")
    before, previous = book.split(REPORTS_BEGIN)
    _, after = previous.split(REPORTS_END)
    updated = before + REPORTS_BEGIN + "\n\n" + report_chapters() + "\n\n" + REPORTS_END + after
    if book != updated:
        if not args.write_reader:
            raise ValueError("Master report text is stale; regenerate with --write-reader")
        MASTER.write_text(updated, encoding="utf-8", newline="\n")
        book = updated
    if "chatgpt.com/library" in book:
        raise ValueError("The publication contains a private file-sharing URL")
    sources(book, args.extract_to)
    files = chapter_files(book)
    for path, content in files.items():
        if args.write_reader:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8", newline="\n")
        elif not path.is_file() or path.read_text(encoding="utf-8") != content:
            raise ValueError(f"Chapter edition differs at {path.name}; run with --write-reader")
    if set((READER / "read").glob("*.md")) != {p for p in files if p.parent.name == "read"}:
        raise ValueError("Unexpected or missing chapter file in the reader")
    root = ROOT / "research" / "replays"
    catalog = json.loads((root / "index.json").read_text(encoding="utf-8"))
    for name, group in catalog.items():
        if group["runner"] not in group["files"]:
            raise ValueError(f"Missing replay entry point for {name}")
        verify_files(safe_path(root, name), group["files"])
    reports = ROOT / "research" / "reports"
    report_files = read_manifest(reports / "SHA256SUMS")
    edition = json.loads(REPORT_INDEX.read_text(encoding="utf-8"))
    if set(report_files) != {r["file"] for r in edition} or len(edition) != 16:
        raise ValueError("The Markdown report manifest and the supplement index differ")
    if {p.name for p in reports.iterdir()} != set(report_files) | {"SHA256SUMS", "index.json"}:
        raise ValueError("Unexpected file in the Markdown report collection")
    if any(not name.endswith(".md") for name in report_files):
        raise ValueError("Reports must be Markdown files")
    for page in DOCS.rglob("*"):
        if page.is_file() and page.suffix != ".md":
            raise ValueError(f"Documentation outside Markdown: {page.relative_to(ROOT)}")
    for group in catalog.values():
        if any(name.lower().endswith((".html", ".pdf", ".docx", "readme.txt", "read-me.txt",
                                      "verification.txt", "verified.txt", "edge-placements.txt",
                                      "proofs.html", "paper.txt")) for name in group["files"]):
            raise ValueError("A replay group still publishes a prose document outside Markdown")
    verify_files(reports, report_files)
    check_navigation((ROOT / "README.md", DOCS / "README.md", READER / "README.md",
                      READER / "verification.md", ROOT / "research" / "README.md"))
    print(f"Verified {len(files)-1} readable chapters, {sum(len(g['files']) for g in catalog.values())} "
          f"replay files in {len(catalog)} groups and {len(report_files)} research reports.")
    if args.run_replays:
        for name, group in catalog.items():
            print(f"Running {name}", flush=True)
            with TemporaryDirectory(prefix="mcsp-replay-") as tmp:
                directory = Path(tmp) / name
                shutil.copytree(root / name, directory)
                subprocess.run([sys.executable, "-X", "utf8", "-B", group["runner"]], cwd=directory,
                               check=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
