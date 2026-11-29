# MCSP circuit bounds in Lean 4

[![Lean 4 Build & Axiom Audit](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](./lean-toolchain)
[![Dependencies](https://img.shields.io/badge/dependencies-zero%20(no%20Mathlib)-brightgreen)](./lakefile.toml)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey)](./LICENSE)

A zero-dependency Lean 4 formalization of lower bounds for unrestricted Boolean circuits over the full binary basis $`B_2`$, together with a research monograph on **Levin's question**: whether the Minimum Circuit Size Problem (MCSP) is NP-complete. The repository also holds the research reports behind the monograph and the programs that reproduce its finite checks.

**Levin's question remains open.** Each result here is labeled as a Lean theorem, a written proof, a finite computation, or an open problem.

## Start here

| If you want to… | Go to |
|---|---|
| Read the mathematics | [The monograph](docs/monograph/README.md), beginning with [the question and the circuit model](docs/monograph/chapters/00-question-and-circuit-model.md) |
| See the newest results | [What the later proofs settle](docs/monograph/chapters/09-what-the-later-proofs-settle.md) |
| Know exactly what Lean verifies | [Verification ledger](docs/monograph/verification.md) |
| Browse the circuit library | [`McspLean` scope and module reference](docs/lean-library.md) |
| Re-run the finite checks | [Research reports and replays](research/README.md) |
| See what is still unproved | [Open proof obligations](docs/monograph/chapters/11-open-proof-obligations.md) |

## What is in the repository

| Component | Location | Contents |
|---|---|---|
| Circuit library | [`McspLean/`](McspLean/) | The $`B_2`$ circuit model, gate-elimination lower bounds, reduction barriers, tagged graph tables and exact matching minima. |
| Monograph proofs | [`Monograph/`](Monograph/) | Archived and continuation proofs cited by the monograph, with a [declaration inventory](Monograph/LegacySources.md). |
| Monograph | [`docs/monograph/`](docs/monograph/README.md) | Ten parts in GitHub-readable pages, a verification ledger and the 76 embedded source files. |
| Research reports | [`research/reports/`](research/README.md) | Sixteen standalone reports. They form Part 10 of the monograph. |
| Replays and certificates | [`research/replays/`](research/README.md#reproduction), [`research/lrat/`](research/lrat/README.md) | Fourteen portable replay groups and ten LRAT certificates. |
| Archive | [`docs/archive/v17/`](docs/archive/v17/README.md) | The earlier Version 17 notes, with their errata. |

## Results

### Graph encodings and exact minima

On a triangle-free graph with `m` edges and minimum vertex-cover size `τ`, the tagged incidence table has exact rectangle cost `m + τ`. On a matching of `2^r` edges, the exact ordinary circuit cost is `2r + 1` gates and the exact rectangle cost is `2^(r+1)`. Lean proves all three statements.

For the 32-vertex Möbius ladder, Lean certifies a minimum vertex cover of 17, a minimum rectangle cover of 65, and ordinary circuit bounds of 13 to 52 gates. At cover budget 16 the rectangle-derived cutoff 64 accepts the table. A cutoff of 12 rejects it. [Circuit and essential inputs](Monograph/MobiusLadder.lean) · [Exact covers and cutoff proof](Monograph/MobiusCover.lean)

The written all-budgets theorem for this tagged table allows the cutoff to inspect the entire labeled graph. With edge numbering fixed across trials, such a polynomial-time cutoff exists if and only if P = NP, even on connected triangle-free cubic graphs with zero padding. Revision 5 already proves an all-budgets theorem for a separate polynomial–Hadamard encoding. Its single square-root budget remains open for an unrestricted cutoff, as does unconditional deterministic many-one NP-hardness of ordinary explicit MCSP.

### Circuit lower bounds

The library has no formal notion of polynomial time, so none of these is a complexity-class statement. Each lower bound is a theorem about a property class. [Exact hypotheses, declaration names and caveats](docs/lean-library.md#scope-of-each-result)

| Result | Status |
|---|---|
| `2n + t - 2` gates for functions with $t+2\le n$ passing the affine pair test $`R_t`$ | Lean theorem |
| `3n - 4d + 1` for affine dispersers and `3.05n` for quadratic dispersers | Lean theorem. Existence of such dispersers is proved by counting only. |
| `2n + ⌊n/2⌋ - 7` for the inverse-trace family | Conditional on an assumed Kloosterman bound |
| The 18-bit inverse trace needs at least 38 gates | Lean theorem |
| The seven-input `witness7` needs at least 12 gates | Lean theorem |
| Inner product on $n=2m$ inputs has exact size $n-1$ for $m\ge1$ | Lean theorem |
| The Ascon S-box has multiplicative complexity five | Lean theorem |
| Barriers for local, low-degree and low-rank reductions to explicit total MCSP | Lean theorems, proved as stated |
| Existence of a six-input $`R_0`$ function | Open |

- **Explicit family.** For every $n\ge18$, AND the 18-bit inverse trace with $n-18$ fresh inputs. Each step preserves nonconstancy and adds exactly one gate, giving an explicit family with lower bound $38+(n-18)=n+20$. [Finite inverse-trace bound](McspLean/InverseTraceCertificate.lean) · [AND padding](McspLean/AndPadding.lean)
- **Trust base.** Both libraries are scanned for proof escapes. The three explicit axiom audits accept only subsets of Lean’s standard axioms. The build and audit report the current module and declaration counts. [Audit and reproduction](docs/monograph/verification.md)
- **Earlier circuit-library milestone.** 27 modules · 40,884 lines · 1,155 theorems (878 public, 277 private). [Module reference](docs/lean-library.md#module-reference-27-module-milestone)

## Build and verify

**Prerequisites**

- [elan](https://github.com/leanprover/elan), which installs the pinned toolchain `leanprover/lean4:v4.36.0` from [`lean-toolchain`](./lean-toolchain). There are no external Lake packages and no Mathlib.
- Python 3.10 or later for the audits, manifests and replay runners. The complete portable research run also requires NumPy 2.0 or later for the three-gate equation census.

```bash
lake build                                          # both Lean libraries
python3 scripts/check_trust_base.py --check-axioms  # proof-escape scan and axiom audit
python3 scripts/check_monograph.py                  # monograph pages, links, equations and manifests
python3 -B research/lrat/replay.py                  # ten LRAT certificates
```

Add `--run-replays` to the monograph check to execute the fourteen portable research suites. [All reproduction commands](research/README.md#reproduction)

## Repository layout

```text
mcsp-circuit-bounds-lean/
├── McspLean/              Circuit library: bounds, barriers, graph encodings
├── McspLean.lean
├── Monograph/             Archived and continuation proofs, declaration inventory
├── Monograph.lean
├── docs/
│   ├── README.md          Documentation index
│   ├── lean-library.md    McspLean scope table and module reference
│   ├── monograph/
│   │   ├── README.md        Contents
│   │   ├── chapters/        The monograph, one readable page per file
│   │   ├── sources/         The 76 embedded source files, by directory
│   │   ├── single-file/     The complete master that the pages are generated from
│   │   └── verification.md  Verification ledger
│   └── archive/v17/       Earlier Version 17 notes and errata
├── research/
│   ├── reports/           Sixteen standalone reports
│   ├── replays/           Fourteen replay groups with hashed inputs
│   ├── lrat/              Ten LRAT certificates and their generators
│   └── proofs/
├── scripts/               Trust-base audit, axiom audits, monograph and Markdown checks
├── .github/workflows/     CI: build, zero-warning check, audits, replays
├── lakefile.toml          Lake package (zero dependencies)
└── lean-toolchain         Pinned Lean 4.36.0
```

## License

Licensed under the [Apache License, Version 2.0](./LICENSE).
