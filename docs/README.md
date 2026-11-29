# Documentation

[← Repository overview](../README.md)

| | What it is | Read it when you want… |
|---|---|---|
| 📖 | **[Monograph](monograph/README.md)** | the mathematics: the question, the constructions and the proofs |
| ✅ | **[Verification ledger](monograph/verification.md)** | to know whether a claim is a Lean theorem, a written proof, a computation or open |
| 🧮 | **[Lean library reference](lean-library.md)** | the exact scope of each formal result and an index of the modules |
| 🔁 | **[Reports and replays](../research/README.md)** | the supporting studies and the programs that reproduce their checks |
| 🗄️ | **[Archive](archive/v17/README.md)** | the earlier Version 17 notes, kept for the record with their errata |

## Three good starting points

1. [The question, the circuit model and the main implications](monograph/chapters/00-question-and-circuit-model.md)
2. [What the later proofs settle](monograph/chapters/09-what-the-later-proofs-settle.md)
3. [Open proof obligations](monograph/chapters/11-open-proof-obligations.md)

## Editing the monograph

The chapter pages are generated. Edit the [single-file master](monograph/single-file/README.md), or a report in `research/reports/` for a change to Part 10, then run:

~~~sh
python scripts/check_monograph.py --write-reader   # regenerate the pages
python scripts/check_monograph.py                  # check links, equations and manifests
~~~
