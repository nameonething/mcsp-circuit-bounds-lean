"""Verify the master, its chapter edition, and the accompanying replay payloads."""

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
MASTER = READER / "master" / "Levin-MCSP-Master-Monograph.md"
PARTS_DIR = READER / "parts"
# Location of the standalone reports as seen from the master.
REPORT_LINK = "../../../research/reports"
ANCHOR = re.compile(r'^<a id="([\w.-]+)"></a>\s*$', re.M)
SECTION = re.compile(r'^<a id="([\w.-]+)"></a>\n+#{2,6} ([^\n]+)', re.M)
PAYLOAD = re.compile(r"^<!-- master-source (\S+) ([a-f0-9]{64}) -->\n"
                     r"~~~~~~~[a-z0-9]+\n(.*?)^~~~~~~~$", re.M | re.S)
# One entry per part: master anchor, number and name. A part that fits on one
# page is published as parts/NN-name.md, a longer one as parts/NN-name/page-K.md.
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
# The 76 embedded source files are published on these pages beside the master:
# file name, title, and the original source directories each page holds.
SOURCE_PAGES = (
    ("sources-standalone-checks", "Standalone checking programs",
     ("initial", "alternative", "lift", "one_read", "quadratic", "sixbit", "source_limit")),
    ("sources-rounds-4-7", "Rounds 4 to 7", ("round4", "round5", "round6", "round7")),
    ("sources-rounds-9-12", "Rounds 9 to 12", ("round9", "round10", "round11", "round12")),
    ("sources-rank-two-lean", "The rank-two Lean patch", ("ranklean",)),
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
    "current-results": "The newest results: the tagged graph-cutoff theorem, exact matching and multiplexer "
                       "minima, and the later graph, grammar and hard-output results.",
    "supplements": "Sixteen research reports, each a standalone study with its own finite checks.",
    "open": "What the proofs supply for each outstanding problem, and what would resolve it.",
    "verification": "How the finite checks were run, and the driver that replays them.",
}
SOURCE_MANIFEST = ROOT / "research" / "embedded-sources.sha256"
REPORT_INDEX = ROOT / "research" / "reports" / "index.json"
REPORTS_BEGIN = "<!-- research-reports-start -->"
REPORTS_END = "<!-- research-reports-end -->"
# GitHub renders the equations of a page in order and stops for good once a
# fixed budget is used up. An old 153 KB page of this repository lost every
# equation after its first 1,379. Pages here stay well below that count.
MAX_FORMULAS_PER_PAGE = 850
# A long part continues on a new page at each of these master anchors. Page
# URLs and section anchors stay fixed across source edits.
CHAPTER_BREAKS = {
    "rev5--4-5-affine-masks-and-batched-factorization",
    "rev5--7-the-14-input-benchmark",
    "rev5--theorem-9-10-public-compression-gives-a-deterministic-test-for-the-source-promise",
    "rev5--reproducing-the-nonlinear-first-gate-exclusions",
    "records-imagecompletions",
    "records-rangesampler--two-samplers",
    "records-shortsetuparguments--more-setups-with-a-smaller-soundness-error",
    "writers-layered-tables--synthesizing-the-memory-with-binary-gates",
    "writers-sharppartialoptimum--parameters-and-the-lower-bound",
    "writers-commonheaderencodings--header-information-and-affine-total-writers",
    "writers-scalarpayloads",
    "writers-signedorbitcompletion--what-the-signed-action-actually-recognizes",
    "writers-ilangolistdecoding",
    "selection-maskedtrace",
    "selection-canonicalorbit",
    "questions-hardnessevidence--what-forms-of-evidence-can-one-check",
    "questions-liveregisters--minimizing-a-tree-when-old-signals-can-be-used-repeatedly",
    "quad-sumset-obstruction",
    "quad-affinethreshold--affine-geometry-of-one-equation",
    "quad-algebraicfrontier--a-necessary-lower-bound-on-boolean-algebraic-degree",
    "quad-tracesubspace--finite-witnesses",
    "pnp-taggedrange--running-the-code",
}
GENERATED = "<!-- Generated by scripts/check_monograph.py --write-reader from the single-file master. -->\n\n"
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
                f"[Standalone Markdown edition]({REPORT_LINK}/{path.name})", ""]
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
                        return "](" + REPORT_LINK + "/" + path.name + target + ")"
                    if not re.search(r"(?:\.[A-Za-z0-9]{1,8}(?:#|$)|^\.{1,2}/)", target):
                        return match[0]
                    return "](" + posixpath.normpath(posixpath.join(REPORT_LINK, target)) + ")"
                line = re.sub(r"\]\(([^)\s]+)\)", resolve, line)
                h = re.match(r"^(#{1,6}) (.+)$", line)
                if h:
                    line = "#" * min(6, len(h[1]) + 2) + " " + h[2]
            body.append(line)
        if fence is not None:
            raise ValueError(f"Unclosed Markdown code fence in {path.name}")
        chapters.append("\n".join(body).rstrip())
    return "\n\n".join(chapters)


def relative(target, page):
    """Markdown destination for `target` as written on `page`."""
    return posixpath.relpath(target.as_posix(), page.parent.as_posix())


def source_pages(tail):
    """Publish the embedded source files on a few pages that GitHub can preview."""
    blocks = {}
    locations = {}
    anchors = list(ANCHOR.finditer(tail))
    for i, anchor in enumerate(anchors):
        end = anchors[i + 1].start() if i + 1 < len(anchors) else len(tail)
        block = tail[anchor.start():end].strip()
        marker = PAYLOAD.search(block)
        if not marker:
            raise ValueError(f"Missing source payload at {anchor[1]}")
        name = marker[1]
        blocks.setdefault(name.split("/")[0], []).append((name, anchor[1], block))
    listed = [group for _, _, groups in SOURCE_PAGES for group in groups]
    if sorted(listed) != sorted(blocks):
        raise ValueError(f"Source directories without a page: {sorted(set(blocks) ^ set(listed))}")
    pages = {}
    for stem, title, groups in SOURCE_PAGES:
        path = MASTER.parent / f"{stem}.md"
        index = []
        sections = []
        for group in groups:
            index.append(f"**`{group}/`**\n\n" + "\n".join(f"- [`{name}`](#{key})" for name, key, _ in blocks[group]))
            for _, key, block in blocks[group]:
                locations[key] = path
                sections.append(block)
        pages[path] = (
            "[Contents](../README.md) · [Verification ledger](../verification.md) · "
            "[All source pages](../README.md#embedded-sources-and-certificates)\n\n"
            f"# Embedded sources: {title}\n\n" + "\n\n".join(index) + "\n\n" + "\n\n".join(sections) + "\n"
        )
    if len(locations) != 76:
        raise ValueError("The source reader must link to all 76 original payloads")
    return pages, locations, {stem: sum(len(blocks[g]) for g in groups) for stem, _, groups in SOURCE_PAGES}


def plain(heading):
    """Shorten a master heading to the label used in navigation."""
    heading = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", heading)
    return re.sub(r"\s+", " ", re.sub(r"^Part \d+\.\s+", "", heading)).strip()


def report_table():
    """List the standalone reports and map each Part 10 anchor of the master to them."""
    index = json.loads(REPORT_INDEX.read_text(encoding="utf-8"))
    rows = ["| | Report | Sections | Finite checks |", "|---:|---|---:|---|"]
    targets = {}
    for number, report in enumerate(index, 1):
        path = REPORT_INDEX.parent / report["file"]
        text = path.read_text(encoding="utf-8")
        title = text.splitlines()[0][2:]
        key = f"supplement-{number:02}"
        targets[key] = (path, None)
        for anchor in ANCHOR.findall(text):
            targets[f"{key}-{anchor}"] = (path, anchor)
        # Written as the master would write them. The page generator rebases every local link.
        rows.append(f"| 10.{number} | [{title}]({REPORT_LINK}/{report['file']}) | {report['sections']} | "
                    f"[`{report['replay']}`](../../../research/replays/{report['replay']}/) |")
    return "\n".join(rows), targets


def chapter_files(book):
    narrative, _, tail = book.partition("<!-- master-source-count 76 -->")
    headings = {m[1]: (m.start(), m[2]) for m in SECTION.finditer(narrative)}
    if missing := CHAPTER_BREAKS - headings.keys():
        raise ValueError(f"Missing published chapter boundaries: {sorted(missing)}")
    table, report_links = report_table()
    chunks = []
    for i, (part, prefix, slug) in enumerate(PARTS):
        start, title = headings[part]
        end = headings[PARTS[i + 1][0]][0] if i + 1 < len(PARTS) else len(narrative)
        cuts = [(0 if i == 0 else start, title)]
        for m in SECTION.finditer(narrative, start, end):
            if m[1] in CHAPTER_BREAKS:
                cuts.append((m.start(), m[2]))
        for j, (a, heading) in enumerate(cuts):
            b = cuts[j + 1][0] if j + 1 < len(cuts) else end
            content = narrative[a:b]
            if part == "supplements":
                # The reader links to each standalone report. Only the master repeats their text.
                before, rest = content.split(REPORTS_BEGIN)
                content = before + table + rest.split(REPORTS_END)[1]
            # A part that fits on one page is a file. A longer part is a folder of pages.
            path = (PARTS_DIR / f"{prefix}-{slug}.md" if len(cuts) == 1
                    else PARTS_DIR / f"{prefix}-{slug}" / f"page-{j + 1}.md")
            chunks.append(dict(part=part, title=title, heading=heading, page=j + 1, pages=len(cuts),
                               path=path, content=content))
    pages, source_links, source_counts = source_pages(tail)
    links = dict(report_links)
    links.update({key: (target, key) for key, target in source_links.items()})
    for chunk in chunks:
        for key in ANCHOR.findall(chunk["content"]):
            if key in links:
                raise ValueError(f"Duplicate book anchor {key}")
            links[key] = (chunk["path"], key)

    result = dict(pages)
    for n, chunk in enumerate(chunks):
        page = chunk["path"]

        def rebase(match):
            dest = match[1]
            if dest.startswith("#"):
                if dest[1:] not in links:
                    raise ValueError(f"Unknown master anchor {dest} in {page.name}")
                target, fragment = links[dest[1:]]
                return "](" + ("" if target == page else relative(target, page)) + ("#" + fragment if fragment else "") + ")"
            local, _, fragment = dest.partition("#")
            target = (MASTER.parent / local).resolve()
            if not target.is_relative_to(ROOT) or (target != READER / "README.md" and not target.exists()):
                raise ValueError(f"Missing local citation {dest} in {page.name}")
            return "](" + relative(target, page) + ("#" + fragment if fragment else "") + ")"
        # Adapt Markdown destinations in prose. Preserve the executable replay and source examples.
        fence = None
        lines = []
        for line in chunk["content"].splitlines(keepends=True):
            marker = re.match(r"^ {0,3}(`{3,}|~{3,})", line)
            if marker:
                mark = marker[1]
                if fence is None:
                    fence = mark
                elif mark[0] == fence[0] and len(mark) >= len(fence):
                    fence = None
            elif fence is None:
                line = re.sub(r"\]\((#[\w.-]+|\.\.?/[^\s)]+)\)", rebase, line)
            lines.append(line)
        body = "".join(lines).strip()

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
        if n + 1 < len(chunks):
            nav.append(f"[{label(chunks[n + 1])} →]({relative(chunks[n + 1]['path'], page)})")
        nav = " · ".join(nav)
        if chunk["page"] > 1:
            body = (f"# {chunk['title']}\n\n*Page {chunk['page']} of {chunk['pages']}. "
                    f"This part begins [on page 1](page-1.md).*\n\n" + body)
        elif n:
            # The opening page of a part carries the part title as the page title.
            body = body.replace("\n## ", "\n# ", 1)
            if chunk["pages"] > 1:
                title_line = f"# {chunk['title']}\n"
                body = body.replace(title_line, f"{title_line}\n*Page 1 of {chunk['pages']}.*\n", 1)
        result[page] = f"{GENERATED}{nav}\n\n{body}\n\n---\n\n{nav}\n"

    def href(path):
        return path.relative_to(READER).as_posix()
    first = {chunk["part"]: href(chunk["path"]) for chunk in chunks if chunk["page"] == 1}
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
        f"| [What the later proofs settle]({first['current-results']}) | "
        "The graph-cutoff theorem, its hypotheses and the matching example. |\n"
        "| [Verification ledger](verification.md) | "
        "Which claims have a Lean proof, a written proof, a finite check, or remain open. |\n"
        f"| [Open proof obligations]({first['open']}) | "
        "What would resolve each outstanding question. |",
        "## Contents",
    ]
    overview = ["| Part | What it covers | Pages |", "|---|---|---:|"]
    detail = []
    for chunk in chunks:
        link = href(chunk["path"])
        if chunk["page"] == 1:
            title = re.sub(r"^(Part \d+)\.", r"\1 ·", chunk["title"])
            overview.append(f"| [{title}]({link}) | {PART_SUMMARIES[chunk['part']]} | {chunk['pages']} |")
            detail.append(f"### [{title}]({link})")
            entries = []
        sections = [f"[{plain(m[2])}]({link}#{m[1]})" for m in SECTION.finditer(chunk["content"])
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
    index.extend(["\n".join(overview), "## Sections", *detail])
    index.extend([
        "## Embedded sources and certificates",
        "The programs, data and proof files that the monograph cites: 76 files, each with its SHA-256 digest.",
        "| Page | Original directories | Files |\n|---|---|---:|\n"
        + "\n".join(f"| [{title}](master/{stem}.md) | {', '.join(f'`{g}/`' for g in groups)} | {source_counts[stem]} |"
                    for stem, title, groups in SOURCE_PAGES),
        "## Single-file edition",
        "The whole monograph is also kept as one Markdown file, from which these pages are generated. "
        "It is too large for GitHub to preview. "
        "[About the single-file edition](master/README.md)",
    ])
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
            raise ValueError(f"Generated page differs at {path.relative_to(ROOT)}; run with --write-reader")
    part_pages = {p for p in files if PARTS_DIR in p.parents}
    source_files = {p for p in files if p.parent == MASTER.parent}
    if set(PARTS_DIR.rglob("*")) - {p.parent for p in part_pages} != part_pages:
        raise ValueError("Unexpected or missing page under the monograph parts")
    if set(MASTER.parent.glob("sources-*.md")) != source_files:
        raise ValueError("Unexpected or missing source page beside the master")
    if set(READER.iterdir()) != {READER / "README.md", READER / "verification.md", PARTS_DIR, MASTER.parent}:
        raise ValueError("Unexpected entry in docs/monograph")
    from check_markdown import inspect
    for path in sorted(part_pages):
        count = inspect(files[path], path.relative_to(ROOT))[1]
        if count > MAX_FORMULAS_PER_PAGE:
            raise ValueError(f"{path.relative_to(ROOT)} has {count} formulas, above the "
                             f"{MAX_FORMULAS_PER_PAGE} that GitHub is known to render on one page")
    root = ROOT / "research" / "replays"
    catalog = replay_catalog(root)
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
    subprocess.run([sys.executable, "-B", str(ROOT / "scripts" / "check_markdown.py")], check=True)
    print(f"Verified {len(part_pages)} monograph pages in {len(PARTS)} parts, {len(source_files)} source pages, "
          f"{sum(len(g['files']) for g in catalog.values())} "
          f"replay files in {len(catalog)} groups and {len(report_files)} research reports.")
    if args.run_replays:
        for name, group in catalog.items():
            print(f"Running {name}", flush=True)
            run_replay(root, name, group)
    return 0


if __name__ == "__main__":
    sys.exit(main())
