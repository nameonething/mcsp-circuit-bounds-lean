"""Check the Markdown conventions used for equations and local links in this edition."""

from collections import Counter
from functools import lru_cache
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit


# GitHub recognizes dollar-delimited inline math and math fences. Its TeX
# renderer rejects operatorname, and its HTML sanitizer can swallow raw x<y.
START = re.compile(r"<!--|^( {0,3})(`{3,}|~{3,})([^\n]*)$|\$`|`+|\\[\[(]|\$\$|\$", re.M)
LINK = re.compile(r"\]\((?:<([^>\n]+)>|([^\s()]+(?:\([^\s()]*\)[^\s()]*)*))(?:\s+\"[^\"]*\")?\)")
HEADING = re.compile(r"^ {0,3}#{1,6}\s+(.+?)\s*#*\s*$", re.M)


def escaped(text, index):
    start = index
    while start and text[start - 1] == "\\":
        start -= 1
    return (index - start) % 2 == 1


def equation(tex, protected):
    if re.search(r"\\operatorname\b", tex):
        return "GitHub rejects \\operatorname. Use an upright name such as \\mathrm{Maj}."
    if "<" in tex:
        return "Use \\lt in a formula so GitHub preserves the less-than sign."
    if re.search(r"\\[ \t]*\n", tex):
        return "GitHub rewrites a backslash at the end of a math line. Use \\cr for a matrix row."
    if not protected and re.search(r"\\[!\"#$%&'()*+,\-./:;<=>?@\[\]\\^_`{|}~]", tex):
        return "Use GitHub's backtick-protected dollar delimiters to retain TeX punctuation."
    depth = 0
    for bracket in re.finditer(r"[{}]", tex):
        if not escaped(tex, bracket.start()):
            depth += 1 if bracket[0] == "{" else -1
            if depth < 0:
                break
    if depth != 0:
        return "Unbalanced TeX braces."
    return None


def inspect(text, path):
    """Mask literal regions so links in code, TeX and historical payloads are never followed."""
    def fail(start, msg):
        raise ValueError(f"{path}:{text.count(chr(10), 0, start) + 1}: {msg}")

    pos = copied = equations = 0
    prose = []
    while match := START.search(text, pos):
        a, pos = match.span()
        mark = match[0]
        if mark == "<!--":
            end = text.find("-->", pos)
            if end < 0:
                fail(a, "Unclosed HTML comment.")
            pos = end + 3
        elif match[2]:
            fence = match[2]
            close = re.compile(r"(?m)^ {0,3}" + fence[0] + "{" + str(len(fence)) + r",}[ \t]*$").search(text, pos)
            if close is None:
                fail(a, "Unclosed Markdown fence.")
            if match[3].strip() == "math":
                problem = equation(text[pos:close.start()], True)
                if problem:
                    fail(a, problem)
                equations += 1
            pos = close.end()
        elif mark.startswith("`"):
            close = re.compile(r"(?<!`)" + mark + r"(?!`)").search(text, pos)
            if close is None or "\n\n" in text[pos:close.start()]:
                continue
            pos = close.end()
        elif escaped(text, a):
            continue
        else:
            if mark in (r"\(", r"\["):
                fail(a, "Use GitHub's dollar-delimited inline math or a math fence.")
            closing = {"$`": "`$", "$$": "$$", "$": "$"}[mark]
            end = text.find(closing, pos)
            while end >= 0 and escaped(text, end):
                end = text.find(closing, end + len(closing))
            if end < 0 or (mark != "$$" and "\n\n" in text[pos:end]):
                fail(a, "Unclosed math delimiter. Escape literal currency signs in prose.")
            tex = text[pos:end]
            if not tex.strip() or (mark == "$" and tex != tex.strip()):
                fail(a, "Malformed inline math delimiter.")
            if mark == "$" and a and text[a - 1] not in " \t\n([{":
                fail(a, "Use backtick-protected inline math next to a word or punctuation.")
            problem = equation(tex, mark == "$`")
            if problem:
                fail(a, problem)
            equations += 1
            pos = end + len(closing)
        prose.extend((text[copied:a], "\ufffc" + "\n" * text.count("\n", a, pos)))
        copied = pos
    prose.append(text[copied:])
    return "".join(prose), equations


def check(root):
    # Also works on a clean source archive without .git or any installed packages.
    pages = sorted(path for path in root.rglob("*.md")
                   if not any(part.startswith(".") for part in path.relative_to(root).parts))
    anchors = {}
    references = []
    counts = Counter()
    for path in pages:
        text = path.read_text(encoding="utf-8-sig")
        prose, count = inspect(text, path.relative_to(root))
        counts["equations"] += count
        ids = set(re.findall(r'<a\s+(?:id|name)="([^"]+)"', prose, re.I))
        # Published internal references use explicit anchors or these plain-text headings.
        heading_ids = set()
        for masked, original in zip(prose.split("\n"), text.split("\n")):
            if HEADING.match(masked):
                heading = re.sub(r"^ {0,3}#{1,6}\s+", "", original)
                heading = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", heading)
                base = re.sub(r"[^\w -]", "", heading.lower().strip()).replace(" ", "-")
                slug = base
                suffix = 0
                while slug in heading_ids:
                    suffix += 1
                    slug = f"{base}-{suffix}"
                heading_ids.add(slug)
        ids.update(heading_ids)
        anchors[path] = ids
        for link in LINK.finditer(prose):
            url = link[1] or link[2]
            parts = urlsplit(url)
            if not parts.scheme and not parts.netloc:
                references.append((path, url, parts))

    @lru_cache(maxsize=None)
    def target(directory, local):
        return (directory / unquote(local)).resolve()

    for path, url, parts in references:
        dest = target(path.parent, parts.path) if parts.path else path
        if not dest.is_relative_to(root) or not dest.exists():
            raise ValueError(f"Missing local link in {path.relative_to(root)}: {url}")
        if parts.fragment and dest in anchors and unquote(parts.fragment) not in anchors[dest]:
            raise ValueError(f"Missing Markdown anchor in {path.relative_to(root)}: {url}")
    print(f"Checked {len(pages)} Markdown files, {counts['equations']} equation occurrences "
          f"and {len(references)} local links.")


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[1])
