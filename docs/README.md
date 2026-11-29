# Documentation

[← Repository overview](../README.md)

| | What it is | Read it when you want… |
|---|---|---|
| 📖 | **[Monograph](monograph/README.md)** | the mathematics: the question, the constructions and the proofs |
| ✅ | **[Verification ledger](monograph/verification.md)** | to know whether a claim is a Lean theorem, a written proof, a computation or open |
| 🧮 | **[Lean library reference](../McspLean/README.md)** | the exact scope of each formal result and an index of the modules |
| 🔁 | **[Reports and replays](../research/README.md)** | the supporting studies and the programs that reproduce their checks |

## Three good starting points

1. [The question, the circuit model and the main implications](monograph/parts/00-introduction.md)
2. [What the later proofs settle](monograph/parts/09-current-results.md)
3. [Open proof obligations](monograph/parts/11-open-problems.md)

## Earlier notes

The Version 17 research notes and roadmap that preceded the monograph are no longer part of the documentation. They remain readable, with their errata, [at the last commit that carried them](https://github.com/nameonething/mcsp-circuit-bounds-lean/tree/7adc20b2f89510c6de7d461f1ddb77a5e407866b/docs/archive/v17).

## Editing the monograph

The chapter pages are generated. Edit the [single-file master](monograph/master/README.md), or a report in `research/reports/` for a change to Part 10, then run:

~~~sh
python scripts/check_monograph.py --write-reader   # regenerate the pages
python scripts/check_monograph.py                  # check links, equations and manifests
~~~
