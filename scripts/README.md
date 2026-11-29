# Scripts

[Repository overview](../README.md) · [Contributing](../CONTRIBUTING.md)

Run every command from the repository root. The Python scripts need Python 3.10 or later and only the standard library.

## Checks

| Script | What it verifies | Command |
|---|---|---|
| [`check_trust_base.py`](check_trust_base.py) | No proof escapes in either Lean library, every module is imported, the archived-source inventory matches the files, and the counts in the README and the verification ledger match the checkout. | `python3 scripts/check_trust_base.py` |
| …with `--check-axioms` | Also runs the three audit files below and rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. Needs a finished `lake build`. | `python3 scripts/check_trust_base.py --check-axioms` |
| [`check_monograph.py`](check_monograph.py) | Every monograph page has current navigation and stays under the formula limit, the contents page is current, the 76 embedded sources and the report and replay files match their hash manifests, and all Markdown passes `check_markdown.py`. | `python3 scripts/check_monograph.py` |
| [`check_markdown.py`](check_markdown.py) | Local links, anchors and GitHub's equation conventions in every Markdown file. | `python3 scripts/check_markdown.py` |

`check_monograph.py` takes four options.

| Option | Effect |
|---|---|
| `--write-reader` | Rewrite the navigation blocks of every monograph page, the Part 10 report table and the contents page. The text of the pages is never changed. |
| `--write-single-file PATH` | Build one Markdown file with all chapter pages and 76 embedded sources for offline reading or the replay driver. The sixteen reports indexed in Part 10 are available in [the reports folder](../research/reports). |
| `--run-replays` | Also run the fourteen portable replay suites, each on a verified temporary copy. Needs NumPy: `pip install -r requirements.txt`. |
| `--extract-to PATH` | Also write the 76 embedded source files to a new directory. |

## Lean audit files

Each file prints the axioms behind a list of named declarations. `check_trust_base.py --check-axioms` runs all three.

| File | Declarations |
|---|---|
| [`AuditAxioms.lean`](AuditAxioms.lean) | Headline theorems of the `McspLean` circuit library. |
| [`AuditMonographLegacy.lean`](AuditMonographLegacy.lean) | The public theorems of the archived modules, exactly as listed in [`Monograph/LegacySources.md`](../Monograph/LegacySources.md). |
| [`AuditMonograph.lean`](AuditMonograph.lean) | Public theorems added for the continuation of the monograph. |

[`CheckMonographLRAT.lean`](CheckMonographLRAT.lean) is the LRAT checker used by [`research/lrat/replay.py`](../research/lrat/README.md). It parses a DIMACS formula and checks a certificate with the checker in Lean's standard library.
