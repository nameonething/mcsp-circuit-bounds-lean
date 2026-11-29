# Documentation

[Repository overview](../README.md)

| Document | What it covers |
|---|---|
| [Monograph](monograph/README.md) | *Levin’s question and the Minimum Circuit Size Problem.* The ordinary circuit model, the all-budgets graph theorems, and the remaining single-budget and general hardness questions. |
| [Verification ledger](monograph/verification.md) | Lean theorems, written arguments, finite evidence and open problems, claim by claim. |
| [`McspLean` library reference](lean-library.md) | What the circuit library formalizes, the scope of each headline theorem, and the module index. |
| [Research reports and replays](../research/README.md) | The sixteen reports, the replay programs and the LRAT certificates. |
| [Version 17 archive](archive/v17/README.md) | The earlier research notes and roadmap, with their scope and errata. |

## Reading the monograph

The monograph is published as [pages that GitHub renders](monograph/README.md), each linked to the previous and the next. Three entry points:

- [The question, the circuit model and the main implications](monograph/chapters/00-question-and-circuit-model.md)
- [Part 9. What the later proofs settle](monograph/chapters/09-what-the-later-proofs-settle.md)
- [Open proof obligations](monograph/chapters/11-open-proof-obligations.md)

The pages are generated from one [single-file master](monograph/single-file/README.md), which is too large for GitHub to preview. The 76 original source files embedded in it are browsable [by source directory](monograph/README.md#embedded-sources-and-certificates).

## Editing

Edit the single-file master, or a standalone report for a change to Part 10, then regenerate the pages and run the checks:

~~~sh
python scripts/check_monograph.py --write-reader
python scripts/check_monograph.py
~~~

The check verifies every local link, anchor and equation convention in the repository’s Markdown, along with the source, report and replay manifests.
