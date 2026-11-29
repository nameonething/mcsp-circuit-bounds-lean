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

- **The monograph pages are generated.** Do not edit `docs/monograph/parts/`, the `sources-*.md` pages in `docs/monograph/master/`, or `docs/monograph/README.md`. Edit the [single-file master](docs/monograph/master/README.md), then run `python3 scripts/check_monograph.py --write-reader`.
- **Part 10 comes from the reports.** To change it, edit the report in `research/reports/` and update that folder's `SHA256SUMS`.
- **Links and anchors are checked** in every Markdown file in the repository.
- **Equations follow GitHub's renderer.** Write inline math as `$x$`, or with backtick-protected delimiters next to a word, punctuation or TeX punctuation. Use a `math` fence for display equations, `\lt` in place of `<`, and `\mathrm{...}` in place of `\operatorname{...}`.

## Research files

Replay inputs, programs and logs are listed with their hashes in `research/replays/index.json`. The LRAT certificates are listed in `research/lrat/SHA256SUMS`. A changed or added file must be reflected in the matching manifest, or the check fails.
