# Contributing

Every claim in this repository is tied to something a reader can check: a Lean proof, a hashed file, or a replayable program. The checks below keep those ties intact. Run them before opening a pull request. CI runs the same commands.

```bash
lake build
python3 scripts/check_trust_base.py --check-axioms
python3 scripts/check_monograph.py
python3 -B research/lrat/replay.py
```

[What each script does](scripts/README.md)

## Lean

- **No proof escapes.** `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern` and `partial` are rejected anywhere in `McspLean/` and `Monograph/`.
- **No warnings and no dependencies.** The build must be warning-free, and the project uses only Lean's own `Init` and `Std`.
- **Every module must be imported.** A new file has to be reachable from `McspLean.lean` or `Monograph.lean`.
- **Audit new headline theorems.** Add a `#print axioms` line to `scripts/AuditAxioms.lean` for the circuit library, or to `scripts/AuditMonograph.lean` for the monograph proofs. A declaration may appear in one audit file only.
- **Archived modules are pinned.** The 37 modules listed in [`Monograph/LegacySources.md`](Monograph/LegacySources.md) are recorded with a SHA-256 digest and a list of public theorems. Changing one of those files, even a comment, fails the audit until the inventory is updated to match.

## Published counts

The README and the [verification ledger](docs/monograph/verification.md) state the number of modules, theorems and audited declarations. `check_trust_base.py` compares them with the checkout and fails on a mismatch, so update both when you add a module, a theorem or an audit line.

## Documentation

- **The monograph is the set of pages under `docs/monograph/parts/`.** Edit them directly. Each page begins and ends with a navigation block between `<!-- navigation:start -->` and `<!-- navigation:end -->`. Leave those blocks and `docs/monograph/README.md` to the script: run `python3 scripts/check_monograph.py --write-reader` after adding, splitting or retitling a page.
- **A page may hold at most 850 formulas.** GitHub stops rendering equations once a page uses up a fixed budget, so the check fails above that count. Move part of a long page to a new `page-N.md` in the folder of its part.
- **The source pages are pinned.** The four pages in `docs/monograph/sources/` hold the 76 embedded files, whose digests are listed in `research/embedded-sources.sha256`.
- **Part 10 lists the reports.** To change a report, edit it in `research/reports/` and update that folder's `SHA256SUMS`.
- **Links and anchors are checked** in every Markdown file in the repository.
- **Equations follow GitHub's renderer.** Write inline math as `$x$`, or with backtick-protected delimiters next to a word, punctuation or TeX punctuation. Use a `math` fence for display equations, `\lt` in place of `<`, and `\mathrm{...}` in place of `\operatorname{...}`.

## Research files

Replay inputs, programs and logs are listed with their hashes in `research/replays/index.json`. The LRAT certificates are listed in `research/lrat/SHA256SUMS`. A changed or added file must be reflected in the matching manifest, or the check fails.
