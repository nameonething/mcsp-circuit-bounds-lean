<div align="center">

# MCSP Circuit Bounds

### How small can a Boolean circuit be — and how hard is it to find out?

Machine-checked circuit lower bounds in Lean 4, and a research monograph on Levin’s question.

[![Lean 4 Build & Axiom Audit](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](./lean-toolchain)
[![Dependencies](https://img.shields.io/badge/dependencies-zero%20(no%20Mathlib)-brightgreen)](./lakefile.toml)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey)](./LICENSE)

**[📖 Read the monograph](docs/monograph/README.md)** &nbsp;·&nbsp;
**[✅ What Lean verifies](docs/monograph/verification.md)** &nbsp;·&nbsp;
**[🧮 Lean library](McspLean/README.md)** &nbsp;·&nbsp;
**[🔁 Reproduce](research/README.md)**

| 73 | 1,854 | 456 | 0 |
|:---:|:---:|:---:|:---:|
| Lean modules | theorems | axiom-audited declarations | external dependencies |

</div>

## The problem

The **Minimum Circuit Size Problem (MCSP)** asks: given the complete truth table of a Boolean function and a number `s`, is there a circuit with at most `s` gates that computes it?

A proposed circuit is easy to check, so MCSP is in NP. **Levin’s question** is whether it is NP-complete. It has been open since the 1970s.

This project works on that question from two directions:

- **Proofs a computer has checked.** A Lean 4 library, with no Mathlib and no other dependency, that proves lower bounds on circuit size and limits on reductions to MCSP.
- **A monograph.** A full written treatment of the question: a conditional reduction from SAT to a single MCSP instance, exact results for graph encodings, and a precise account of what is still missing.

> [!IMPORTANT]
> **Levin’s question remains open, and nothing here claims to settle it.** Every result is labeled as a Lean theorem, a written proof, a finite computation, or an open problem.

## What we formalized and proved

### ✅ Formalized in Lean

Every statement in this section is checked by the Lean kernel. Circuits are unrestricted: all sixteen two-input gates (the full binary basis $`B_2`$), free negations and unbounded fan-out.

**A ladder of circuit lower bounds.** Each rung is proved for a class of functions.

```mermaid
flowchart LR
    A["<b>2n + t − 2</b><br/>functions passing the<br/>affine pair test"] --> B["<b>2n + ⌊n/2⌋ − 7</b><br/>inverse-trace family<br/><i>conditional</i>"] --> C["<b>3n − 4d + 1</b><br/>affine dispersers"] --> D["<b>3.05n</b><br/>quadratic dispersers"]
```

The second rung assumes a Kloosterman bound. Dispersers with the required parameters are shown to exist by counting. No explicit family is constructed.

**Exact answers for concrete functions**

| Function | Result |
|---|---|
| Ascon S-box (NIST SP 800-232) | Multiplicative complexity exactly 5 |
| Inner product on $n=2m$ inputs | Exactly $n-1$ gates |
| 18-bit inverse trace | At least 38 gates |
| Seven-input `witness7` | At least 12 gates |
| AND with one fresh input | Adds exactly one gate to any nonconstant function |

**The circuit model itself**

- A verified exact decider for MCSP on explicit tables.
- Shannon’s exponential lower bound, by counting circuits.
- Partial and multi-output variants of the problem.

**Limits on reductions to MCSP**

- No local reduction from 3-SAT exists in a stated parameter regime, under a hypothesis on the size of one unsatisfiable image. The proof uses PPZ coding.
- Degree, rank and set-disjointness barriers for reductions that read the whole formula.
- A two-sided counting dichotomy for uniform-parameter reductions.

**Graph encodings with exact minima**

- On a triangle-free graph with `m` edges and minimum vertex cover `τ`, the tagged incidence table has rectangle cost exactly `m + τ`.
- On a matching of `2^r` edges, the circuit cost is exactly `2r + 1` gates and the rectangle cost exactly `2^(r+1)`.
- For the 32-vertex Möbius ladder: minimum vertex cover 17, minimum rectangle cover 65, and between 13 and 52 gates.

Hypotheses, declaration names and caveats: [circuit-library results](McspLean/README.md#scope-of-each-result) · [graph-encoding results](docs/monograph/verification.md#status-at-a-glance)

### 📝 Proved in writing

These have complete written proofs in the monograph. Lean checks supporting lemmas for some of them, but not the main statements. The library has no formal notion of polynomial time.

- **A cutoff theorem equivalent to P = NP.** For the tagged graph table, a polynomial-time exact cutoff at every cover budget exists if and only if P = NP. This holds even on connected triangle-free cubic graphs. [Part 9](docs/monograph/parts/09-current-results.md)
- **A conditional reduction from SAT to one MCSP instance.** One explicit truth table and one cutoff, under four stated hardness and proof-system assumptions. [Part 2](docs/monograph/parts/02-conditional-reduction/page-1.md)
- **The exact size of the eight-data multiplexer** over AND and OR gates with free negations, with every one of its 6,561 restrictions, by written proof and exhaustive computation. [Reports](research/README.md)

### 🔁 Checked by computation

Fourteen replay suites and ten LRAT certificates reproduce the finite checks that the monograph cites. Their inputs are pinned by hash. [How to run them](research/README.md#reproduction)

### ❓ Still open

- Levin’s question: unconditional NP-hardness of MCSP under deterministic many-one reductions.
- The same cutoff question at a single square-root budget, for an unrestricted cutoff.
- An explicit family of quadratic dispersers at the parameters the 3.05n bound needs.
- Whether a six-input function passes the full affine pair test.

[All open proof obligations](docs/monograph/parts/11-open-problems.md)

## Where to go

| If you want to… | Start here |
|---|---|
| Understand the question | [The question and the circuit model](docs/monograph/parts/00-introduction.md) |
| Read the monograph | [Contents](docs/monograph/README.md) |
| See the newest results | [Part 9 of the monograph](docs/monograph/parts/09-current-results.md) |
| Check a claim against Lean | [Verification ledger](docs/monograph/verification.md) |
| Browse the Lean modules | [`McspLean` reference](McspLean/README.md) · [`Monograph` proofs](Monograph/README.md) |
| Re-run the computations | [Reports and replays](research/README.md) |

## Build and verify

You need [elan](https://github.com/leanprover/elan), which installs the pinned Lean 4.36.0 toolchain, and Python 3.10 or later. The full replay run also needs NumPy (`pip install -r requirements.txt`). Where the interpreter is named `python`, as on Windows, use that in place of `python3`.

```bash
lake build                                          # both Lean libraries
python3 scripts/check_trust_base.py --check-axioms  # proof-escape scan and axiom audit
python3 scripts/check_monograph.py                  # monograph pages, links, equations, manifests
python3 -B research/lrat/replay.py                  # ten LRAT certificates
```

The audit confirms that the proofs use no `sorry`, no custom axioms and no `native_decide`, and that every audited declaration depends only on Lean’s three standard axioms. Add `--run-replays` to the monograph check to run the fourteen replay suites. [What each script checks](scripts/README.md)

## Contributing and citing

[CONTRIBUTING.md](CONTRIBUTING.md) lists the rules the checks enforce. To cite the project, use GitHub’s **Cite this repository** button, which reads [CITATION.cff](CITATION.cff).

## Repository layout

```text
McspLean/        Circuit library, with its reference in McspLean/README.md
Monograph/       Lean proofs that support the monograph
docs/
  monograph/     The monograph, its verification ledger and its sources
research/        Reports, replay programs and LRAT certificates
scripts/         Audits and documentation checks
```

## License

[Apache License 2.0](./LICENSE)
