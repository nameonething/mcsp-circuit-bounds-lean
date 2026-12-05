"""Verify the monograph pages, their embedded sources and the accompanying replay payloads."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
READER = DOCS / "monograph"
PARTS_DIR = READER / "parts"
SOURCES_DIR = READER / "sources"
REPO_URL = "https://github.com/nameonething/mcsp-circuit-bounds-lean"
ANCHOR = re.compile(r'^<a id="([\w.-]+)"></a>\s*$', re.M)
SECTION = re.compile(r'^<a id="([\w.-]+)"></a>\n+#{1,6} ([^\n]+)', re.M)
PAYLOAD = re.compile(r"^<!-- master-source (\S+) ([a-f0-9]{64}) -->\n"
                     r"~~~~~~~[a-z0-9]+\n(.*?)^~~~~~~~$", re.M | re.S)
# The pages under parts/ are the monograph. One entry per part: the anchor
# that opens it, its number and its name. A part that fits on one page is the
# file parts/NN-name.md. A longer part is the folder parts/NN-name/ holding
# page-1.md, page-2.md and so on.
PARTS = (
    ("model", "00", "introduction"),
    ("foundations", "01", "foundations"),
    ("records", "02", "conditional-reduction"),
    ("writers", "03", "partial-tables-and-writers"),
    ("selection", "04", "graph-encodings"),
    ("questions", "05", "alternative-questions"),
    ("quad", "06", "quadratic-varieties"),
    ("record", "07", "affine-record"),
    ("pnp", "08", "joshlf-pnp"),
    ("current-results", "09", "current-results"),
    ("supplements", "10", "research-reports"),
    ("open", "11", "open-problems"),
    ("verification", "12", "replay-and-sources"),
)
# The 76 embedded source files live on these pages under sources/: file name,
# title, and the original source directories each page holds.
SOURCE_PAGES = (
    ("standalone-checks", "Standalone checking programs",
     ("initial", "alternative", "lift", "one_read", "quadratic", "sixbit", "source_limit")),
    ("rounds-4-7", "Rounds 4 to 7", ("round4", "round5", "round6", "round7")),
    ("rounds-9-12", "Rounds 9 to 12", ("round9", "round10", "round11", "round12")),
    ("rank-two-lean", "The rank-two Lean patch", ("ranklean",)),
)
# How the contents page groups the parts. Pages still follow one another in
# the numbered order above.
PART_GROUPS = (
    ("Main text", "The question, the constructions, the results and what remains open.",
     ("model", "records", "writers", "selection", "questions", "quad", "record", "current-results", "open")),
    ("Background", "An earlier monograph reproduced in full and a review of a related Lean project. "
                   "The main text cites both for specific results.",
     ("foundations", "pnp")),
    ("Appendices", "The research reports, the replay record and, further down this page, the embedded source files.",
     ("supplements", "verification")),
)
# One line per part for the contents page.
PART_SUMMARIES = {
    "model": "Levin’s question, the circuit model, and a map of where the main proofs lead.",
    "foundations": "The earlier monograph, Revision 5, in full, with the public Lean library and the first results "
                   "on completion and separated gates.",
    "records": "A deterministic polynomial-time reduction from SAT to one ordinary MCSP instance under stated "
               "assumptions, and the limits of that construction.",
    "writers": "Completing partial truth tables, what a writer of a total table can hide, and the cost of "
               "unrestricted gate sharing.",
    "selection": "Graph encodings of SAT, constructions whose circuit minima coincide, and self-reduction.",
    "questions": "Other forms of the question: which evidence of hardness can be checked, and exact synthesis "
                 "in restricted settings.",
    "quad": "The quadratic varieties behind the weighted gate-elimination bound: obstructions, extractors and "
            "exact small cases.",
    "record": "An attempt to improve the affine gate-elimination coefficient, and why the potential studied "
              "stops at four.",
    "pnp": "A review of the joshlf/pnp Lean project and what it adds.",
    "current-results": "The tagged graph-cutoff theorem, exact matching and multiplexer "
                       "minima, and the later graph, grammar and hard-output results.",
    "supplements": "Sixteen research reports, each a standalone study with its own finite checks.",
    "open": "What the proofs supply for each outstanding problem, and what would resolve it.",
    "verification": "How the finite checks were run, and the driver that replays them.",
}
SOURCE_MANIFEST = ROOT / "research" / "embedded-sources.sha256"
REPORT_INDEX = ROOT / "research" / "reports" / "index.json"
# GitHub renders the equations of a page in order and stops for good once a
# fixed budget is used up. An old 153 KB page of this repository lost every
# equation after its first 1,379. Pages here stay well below that count.
MAX_FORMULAS_PER_PAGE = 850
# This script maintains the navigation blocks of every page and the report
# table of Part 10. Everything else on a page is written by hand.
NAV_START = "<!-- navigation:start (written by scripts/check_monograph.py --write-reader) -->"
NAV_END = "<!-- navigation:end -->"
TABLE_START = "<!-- report-table:start (written by scripts/check_monograph.py --write-reader) -->"
TABLE_END = "<!-- report-table:end -->"
GENERATED = "<!-- Generated by scripts/check_monograph.py --write-reader from the pages under parts/. -->\n\n"
REPLAY_RUNNERS = {
    "records-and-quadratics": "replay_all.py",
    "affine-records": "replay.py",
    "circuit-evidence": "verify.py",
    "exact-multiplexer": "verify.py",
    "masked-keys": "verify.py",
    "hidden-support": "run_checks.py",
    "cover-recovery": "run_checks.py",
    "graph-cutoffs": "run_checks.py",
    "global-queries": "run_checks.py",
    "hard-restrictions": "run_checks.py",
    "connected-edge-grids": "check_connected.py",
    "code-membership": "code_membership.py",
    "mobius-ladder": "verify.py",
    "signed-isolation": "check_signed_isolation.py",
    "single-budget-cubic": "check_single_budget_cubic.py",
    "polynomial-hadamard-frontier": "check_ph_obstructions.py",
    "minimal-circuit-4n": "probe_4n_minimal_cycles.py",
    "six-input-r0": "check_no_six_r0.py",
    "anisotropic-cutwidth": "check_cutwidth_bound.py",
    "randomness-and-circuits": "check_randomness_monograph.py",
}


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
    if entries != recorded or len(entries) != 76:
        raise ValueError("The embedded files differ from the source manifest")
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
    return entries


def read_manifest(path):
    pairs = [line.split(maxsplit=1) for line in path.read_text(encoding="utf-8-sig").splitlines() if line.strip()]
    result = {name: digest for digest, name in pairs}
    if len(result) != len(pairs):
        raise ValueError(f"Repeated path in {path}")
    return result


def verify_files(root, files, destination=None):
    for name, digest in files.items():
        data = safe_path(root, name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Digest mismatch for {root.name}/{name}")
        if destination is not None:
            target = safe_path(destination, name)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate replay catalog key {key!r}")
        result[key] = value
    return result


def replay_catalog(root):
    catalog = json.loads((root / "index.json").read_text(encoding="utf-8"),
                         object_pairs_hook=unique_keys)
    if set(catalog) != set(REPLAY_RUNNERS):
        raise ValueError("Replay catalog differs from the published set of groups")
    if {p.name for p in root.iterdir()} != set(catalog) | {"index.json"}:
        raise ValueError("Unexpected or missing entry at the replay root")
    for name, group in catalog.items():
        directory = root / name
        if directory.is_symlink() or not directory.is_dir():
            raise ValueError(f"Expected a replay directory for {name}")
        files = group["files"]
        if group["runner"] != REPLAY_RUNNERS[name] or group["runner"] not in files:
            raise ValueError(f"Wrong or missing replay entry point for {name}")
        actual = set()
        for file in directory.rglob("*"):
            relative = file.relative_to(directory)
            if file.is_symlink() or not file.resolve().is_relative_to(directory.resolve()):
                raise ValueError(f"Unexpected replay link in {name}: {relative}")
            if file.is_dir():
                continue
            if not file.is_file():
                raise ValueError(f"Unexpected replay entry in {name}: {relative}")
            # Files generated by a previous Python run are never staged.
            if "__pycache__" in relative.parts[:-1] and file.suffix == ".pyc":
                continue
            actual.add(relative.as_posix())
        if set(files) != actual:
            raise ValueError(f"Replay file list differs for {name}: {sorted(actual ^ set(files))}")
        verify_files(directory, files)
        for manifest in ("SHA256SUMS", "SHA256SUMS.txt"):
            if manifest in files:
                expected = {path: digest for path, digest in files.items() if path != manifest}
                if read_manifest(directory / manifest) != expected:
                    raise ValueError(f"Replay manifest disagrees with the catalog: {name}/{manifest}")
    return catalog


def run_replay(root, name, group):
    # Propagate paths to the interpreter and its system dependencies while
    # dropping Python flags that could disable assertions or replace imports.
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith("PYTHON")}
    env.update(PYTHONUTF8="1", PYTHONIOENCODING="utf-8", PYTHONDONTWRITEBYTECODE="1")
    with TemporaryDirectory(prefix="mcsp-replay-") as tmp:
        directory = Path(tmp) / name
        # Execute exactly the bytes that were hashed, in a fresh directory.
        verify_files(root / name, group["files"], directory)
        subprocess.run([sys.executable, "-X", "utf8", "-B", group["runner"]],
                       cwd=directory, env=env, check=True)


def relative(target, page):
    """Markdown destination for `target` as written on `page`."""
    return posixpath.relpath(target.as_posix(), page.parent.as_posix())


def plain(heading):
    """Shorten a heading to the label used in navigation."""
    heading = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", heading)
    return re.sub(r"\s+", " ", re.sub(r"^Part \d+\.\s+", "", heading)).strip()


def outside_fences(text, rewrite):
    """Apply `rewrite` to every line of prose, leaving fenced code and data untouched."""
    fence = None
    lines = []
    for line in text.splitlines(keepends=True):
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})", line)
        if marker:
            mark = marker[1]
            if fence is None:
                fence = mark
            elif mark[0] == fence[0] and len(mark) >= len(fence):
                fence = None
        elif fence is None:
            line = rewrite(line)
        lines.append(line)
    return "".join(lines)


def page_body(text):
    """The written part of a page, without the navigation blocks this script maintains."""
    if text.startswith(NAV_START):
        text = text[text.index(NAV_END) + len(NAV_END):]
    text = text.rstrip()
    if text.endswith(NAV_END):
        text = text[:text.rindex(NAV_START)]
    return text.strip()


def report_table(page):
    """The Part 10 list of standalone reports, built from their index."""
    index = json.loads(REPORT_INDEX.read_text(encoding="utf-8"))
    if len(index) != 16:
        raise ValueError("The report index must list sixteen reports")
    rows = ["| | Report | Sections | Finite checks |", "|---:|---|---:|---|"]
    for number, report in enumerate(index, 1):
        path = safe_path(REPORT_INDEX.parent, report["file"])
        lines = path.read_text(encoding="utf-8").splitlines()
        if not lines or not lines[0].startswith("# "):
            raise ValueError(f"Missing Markdown report title in {path.name}")
        anchors = re.findall(r'^<a id="section-(?:a-)?\d+"></a>$', "\n".join(lines), re.M)
        if len(anchors) != report["sections"] or "## Contents" not in lines:
            raise ValueError(f"Numbered sections or contents differ in {path.name}")
        replay = ROOT / "research" / "replays" / report["replay"]
        rows.append(f"| 10.{number} | [{lines[0][2:]}]({relative(path, page)}) | {report['sections']} | "
                    f"[`{report['replay']}`]({relative(replay, page)}) |")
    return "\n".join(rows)


def load_pages():
    """Read the monograph in reading order. A part is one file or a folder of numbered pages."""
    chunks = []
    for part, prefix, slug in PARTS:
        single = PARTS_DIR / f"{prefix}-{slug}.md"
        folder = PARTS_DIR / f"{prefix}-{slug}"
        if single.is_file() == folder.is_dir():
            raise ValueError(f"Expected either {single.name} or the folder {folder.name}/ under parts/")
        paths = [single] if single.is_file() else [folder / f"page-{k}.md" for k in range(1, len(list(folder.iterdir())) + 1)]
        if missing := [p for p in paths if not p.is_file()]:
            raise ValueError(f"Pages of {folder.name}/ must be numbered page-1.md onwards: {missing[0].name} is missing")
        title = None
        for k, path in enumerate(paths, 1):
            body = page_body(path.read_text(encoding="utf-8"))
            if part == "supplements":
                if body.count(TABLE_START) != 1 or body.count(TABLE_END) != 1:
                    raise ValueError("Missing markers for the report table in Part 10")
                before, rest = body.split(TABLE_START)
                body = before + TABLE_START + "\n" + report_table(path) + "\n" + TABLE_END + rest.split(TABLE_END)[1]
            if k == 1:
                opening = next((m for m in SECTION.finditer(body) if m[1] == part), None)
                if opening is None:
                    raise ValueError(f"{path.relative_to(ROOT)} must open with the anchor {part!r} above its title")
                title = opening[2]
            heading = re.search(r"^#{1,6} (.+)$", body, re.M)
            chunks.append(dict(part=part, title=title, heading=heading[1] if heading else title,
                               page=k, pages=len(paths), path=path, body=body))
    return chunks


def monograph_files(chunks, payloads):
    """Every file this script writes: each page with its navigation, and the contents page."""
    result = {}
    for n, chunk in enumerate(chunks):
        page = chunk["path"]

        def label(other):
            if other["part"] == chunk["part"]:
                return f"Page {other['page']}"
            text = plain(other["title"])
            return text if other["pages"] == 1 else f"{text}, page {other['page']}"
        nav = []
        if n:
            nav.append(f"[← {label(chunks[n - 1])}]({relative(chunks[n - 1]['path'], page)})")
        nav.extend([f"[Contents]({relative(READER / 'README.md', page)})",
                    f"[Verification ledger]({relative(READER / 'verification.md', page)})"])
        if chunk["pages"] > 1:
            nav.append(f"Page {chunk['page']} of {chunk['pages']}")
        if n + 1 < len(chunks):
            nav.append(f"[{label(chunks[n + 1])} →]({relative(chunks[n + 1]['path'], page)})")
        nav = " · ".join(nav)
        # A continuation page repeats the title of its part above the text.
        top = nav if chunk["page"] == 1 else f"{nav}\n\n# {chunk['title']}"
        result[page] = (f"{NAV_START}\n\n{top}\n\n{NAV_END}\n\n{chunk['body']}\n\n"
                        f"{NAV_START}\n\n---\n\n{nav}\n\n{NAV_END}\n")

    def href(path):
        return path.relative_to(READER).as_posix()
    first = {chunk["part"]: href(chunk["path"]) for chunk in chunks if chunk["page"] == 1}
    titles = {chunk["part"]: plain(chunk["title"]) for chunk in chunks}
    index = [
        GENERATED.strip(),
        "# Levin’s question and the Minimum Circuit Size Problem",
        "**Is the Minimum Circuit Size Problem NP-complete?** This monograph studies that question. It gives a "
        "conditional reduction from SAT to a single MCSP instance, proves limits on several concrete approaches, "
        "and records what is proved, what a computer has checked and what is still open.",
        "Every page renders on GitHub and links to the previous and the next one.",
        "| New here? Read these first | |\n|---|---|\n"
        f"| [The question and the circuit model]({first['model']}) | "
        "Levin’s question in plain terms, why it is hard and what this monograph does. |\n"
        f"| [{titles['current-results']}]({first['current-results']}) | "
        "The graph-cutoff theorem, its hypotheses and the matching example. |\n"
        "| [Verification ledger](verification.md) | "
        "Which claims have a Lean proof, a written proof, a finite check, or remain open. |\n"
        f"| [Open proof obligations]({first['open']}) | "
        "What would resolve each outstanding question. |",
        "## Contents",
    ]
    overview = {}
    detail = []
    for chunk in chunks:
        link = href(chunk["path"])
        if chunk["page"] == 1:
            title = re.sub(r"^(Part \d+)\.", r"\1 ·", chunk["title"])
            overview[chunk["part"]] = f"| [{title}]({link}) | {PART_SUMMARIES[chunk['part']]} | {chunk['pages']} |"
            detail.append(f"### [{title}]({link})")
            entries = []
        sections = [f"[{plain(m[2])}]({link}#{m[1]})" for m in SECTION.finditer(chunk["body"])
                    if m[0].split("\n")[-1].startswith("### ")]
        if chunk["pages"] == 1:
            entries.extend("- " + section for section in sections)
        else:
            entry = f"- **[Page {chunk['page']}]({link})**"
            if chunk["page"] > 1 and plain(chunk["heading"]) not in "".join(sections[:1]):
                entry += f" · from *{plain(chunk['heading'])}*"
            entries.append(entry)
            entries.extend("  - " + section for section in sections)
        if chunk["page"] == chunk["pages"] and entries:
            detail.append("\n".join(entries))
    if sorted(part for _, _, parts in PART_GROUPS for part in parts) != sorted(overview):
        raise ValueError("PART_GROUPS must place every part in exactly one group")
    for name, note, parts in PART_GROUPS:
        index.extend([f"### {name}", note,
                      "| Part | What it covers | Pages |\n|---|---|---:|\n" + "\n".join(overview[p] for p in parts)])
    index.extend(["## Sections", "Every section of every part, in reading order.", *detail])
    counts = {stem: sum(name.split("/")[0] in groups for name in payloads) for stem, _, groups in SOURCE_PAGES}
    index.extend([
        "## Embedded sources and certificates",
        "The programs, data and proof files that the monograph cites: 76 files, each with its SHA-256 digest.",
        "| Page | Original directories | Files |\n|---|---|---:|\n"
        + "\n".join(f"| [{title}](sources/{stem}.md) | {', '.join(f'`{g}/`' for g in groups)} | {counts[stem]} |"
                    for stem, title, groups in SOURCE_PAGES),
        "## One-file copy",
        "These pages are the monograph. To read it offline, or to run the replay driver of the last part, build "
        "a single Markdown file that holds the chapter pages and all 76 embedded source files. The sixteen "
        "reports indexed in Part 10 can be read offline from `research/reports/` in a repository checkout.",
        "~~~sh\npython scripts/check_monograph.py --write-single-file Levin-MCSP-Master-Monograph.md\n~~~",
    ])
    result[READER / "README.md"] = "\n\n".join(index) + "\n"
    return result


def single_file(chunks, source_text):
    """One self-contained Markdown file: every page, then the embedded sources the replay driver reads."""
    home = {}
    for chunk in chunks:
        anchors = ANCHOR.findall(chunk["body"])
        home[chunk["path"]] = anchors[0] if anchors else None
    for stem, _, _ in SOURCE_PAGES:
        home[SOURCES_DIR / f"{stem}.md"] = "embedded-sources"
    home[READER / "README.md"] = "contents"
    parts = []
    for chunk in chunks:
        page = chunk["path"]

        def absolute(match):
            dest = match[1]
            if dest.startswith("#") or re.match(r"[a-z][a-z0-9+.-]*:", dest):
                return match[0]
            local, _, fragment = dest.partition("#")
            target = (page.parent / local).resolve()
            if not target.is_relative_to(ROOT) or not target.exists():
                return match[0]
            if target in home:
                return "](#" + (fragment or home[target] or "contents") + ")"
            kind = "tree" if target.is_dir() else "blob"
            return (f"]({REPO_URL}/{kind}/main/{target.relative_to(ROOT).as_posix()}"
                    + ("#" + fragment if fragment else "") + ")")
        parts.append(outside_fences(chunk["body"], lambda line: re.sub(r"\]\(([^)\s]+)\)", absolute, line)).strip())
    blocks = []
    for stem, _, _ in SOURCE_PAGES:
        text = (SOURCES_DIR / f"{stem}.md").read_text(encoding="utf-8")
        blocks.append(text[ANCHOR.search(text).start():].strip())
    count = len(PAYLOAD.findall(source_text))
    return ("\n\n".join(parts) + '\n\n<a id="embedded-sources"></a>\n\n## Embedded sources and certificates\n\n'
            f"<!-- master-source-count {count} -->\n\n" + "\n\n".join(blocks) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-reader", action="store_true",
                        help="rewrite the navigation of every page, the Part 10 report table and the contents page")
    parser.add_argument("--write-single-file", type=Path, metavar="PATH",
                        help="also build the whole monograph, with its embedded sources, as one Markdown file")
    parser.add_argument("--extract-to", type=Path, help="also extract the embedded sources into this directory")
    parser.add_argument("--run-replays", action="store_true", help="also execute each portable research replay")
    args = parser.parse_args()

    source_paths = [SOURCES_DIR / f"{stem}.md" for stem, _, _ in SOURCE_PAGES]
    if set(SOURCES_DIR.iterdir()) != set(source_paths):
        raise ValueError("docs/monograph/sources must hold exactly the pages named in SOURCE_PAGES")
    source_text = "\n".join(path.read_text(encoding="utf-8") for path in source_paths)
    if "chatgpt.com/library" in source_text:
        raise ValueError("The publication contains a private file-sharing URL")
    payloads = sources(source_text, args.extract_to)
    for (stem, _, groups), path in zip(SOURCE_PAGES, source_paths):
        held = {name.split("/")[0] for name, _, _ in PAYLOAD.findall(path.read_text(encoding="utf-8"))}
        if held != set(groups):
            raise ValueError(f"sources/{stem}.md must hold exactly the directories {sorted(groups)}")

    chunks = load_pages()
    files = monograph_files(chunks, payloads)
    for path, content in files.items():
        if "chatgpt.com/library" in content:
            raise ValueError("The publication contains a private file-sharing URL")
        if args.write_reader:
            path.write_text(content, encoding="utf-8", newline="\n")
        elif path.read_text(encoding="utf-8") != content:
            raise ValueError(f"{path.relative_to(ROOT)} has stale navigation or contents; run with --write-reader")
    pages = {chunk["path"] for chunk in chunks}
    if set(PARTS_DIR.rglob("*")) - {p.parent for p in pages} != pages:
        raise ValueError("Unexpected file under the monograph parts")
    if set(READER.iterdir()) != {READER / "README.md", READER / "verification.md", PARTS_DIR, SOURCES_DIR}:
        raise ValueError("Unexpected entry in docs/monograph")
    from check_markdown import inspect
    for path in sorted(pages):
        count = inspect(files[path], path.relative_to(ROOT))[1]
        if count > MAX_FORMULAS_PER_PAGE:
            raise ValueError(f"{path.relative_to(ROOT)} has {count} formulas, above the {MAX_FORMULAS_PER_PAGE} "
                             "that GitHub is known to render on one page. Move part of it to a new page.")
    if args.write_single_file:
        args.write_single_file.write_text(single_file(chunks, source_text), encoding="utf-8", newline="\n")
        print(f"Wrote the one-file copy to {args.write_single_file}.")

    root = ROOT / "research" / "replays"
    catalog = replay_catalog(root)
    reports = ROOT / "research" / "reports"
    report_files = read_manifest(reports / "SHA256SUMS")
    edition = json.loads(REPORT_INDEX.read_text(encoding="utf-8"))
    if set(report_files) != {r["file"] for r in edition} or len(edition) != 16:
        raise ValueError("The Markdown report manifest and the report index differ")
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
    subprocess.run([sys.executable, "-B", str(ROOT / "scripts" / "check_markdown.py")], check=True)
    print(f"Verified {len(pages)} monograph pages in {len(PARTS)} parts, {len(source_paths)} source pages, "
          f"{sum(len(g['files']) for g in catalog.values())} "
          f"replay files in {len(catalog)} groups and {len(report_files)} research reports.")
    if args.run_replays:
        for name, group in catalog.items():
            print(f"Running {name}", flush=True)
            run_replay(root, name, group)
    return 0


if __name__ == "__main__":
    sys.exit(main())
