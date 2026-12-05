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

Each result is labeled **Lean** (checked by the Lean kernel), **written** (proved on paper only), **computed** (a finite check you can [re-run](research/README.md#reproduction)) or **open**. The library has no formal notion of polynomial time, so anything about P, NP or polynomial-time reductions is written, even where Lean checks its lemmas.

Circuits are unrestricted: all sixteen two-input gates (the full binary basis $`B_2`$), free negations and unbounded fan-out. `C(f)` is the least number of gates computing `f`.

### The three main contributions

The first formalizes a known method. The other two are results of the monograph.

**1. A machine-checked `3.05n` circuit lower bound** (Lean)

Let `f` on `n` inputs be a *quadratic disperser*: non-constant on every common zero set of at most `K` quadratic polynomials that has at least `s` points. If `102n + 50 ≤ 50K`, `s ≥ 1` and `4s ≤ 2^t`, then `C(f) ≥ 3.05n - 5.1t`. Equations `ab + c = 0` with affine `a`, `b`, `c` suffice. Lean also proves by counting that such functions exist for `K(n² + n + 1) + 1 < s ≤ 2^n`, which allows `t = O(log n)`. No explicit family is constructed.

The method is Golovnev and Kulikov’s weighted gate elimination. The contribution is a complete formal proof of a bound of the strongest known kind, linear in `n`. Larger constants are published for explicit functions and are not formalized here. [Scope](McspLean/README.md#quadratic-dispersers) · [Lean](McspLean/WeightedQuadElim.lean) · [Context](docs/monograph/parts/00-introduction.md#model-difficulty)

**2. A graph encoding with exact costs, and a cutoff theorem equivalent to P = NP** (Lean for the costs, written for the theorem)

A fixed construction writes a graph `G` as a truth table `T_G`. Its *rectangle cost* is the least number of all-ones blocks, each a set of rows times a set of columns, that cover its ones. Lean proves that on a triangle-free graph with `m` edges and minimum vertex cover `τ` this cost is exactly `m + τ`. Gates count differently: a 32-edge matching needs exactly 64 rectangles and exactly 11 gates.

The written theorem considers a polynomial-time rule giving, for every triangle-free graph of maximum degree three and every budget `k`, a cutoff `s` with `τ(G) ≤ k` exactly when `C(T_G) ≤ s`. Such a rule exists if and only if P = NP, even restricted to connected cubic graphs—and even restricted to the single square-root-shifted budget `K(N) = N/2 + ⌊√N⌋` via a cross-wire parity swap `e_0 ↔ f_0` and zero-excess cubic padding. Lean checks only that proof’s arithmetic and gadget lemmas. The table is easy to write, so the difficulty lies in the cutoff. This is about one construction, not NP-hardness of MCSP. [Ledger](docs/monograph/verification.md#all-budgets-cutoff) · [General proof](research/replays/hard-restrictions/edge-numbered-writer.md) · [Connected cubic proof](research/replays/connected-edge-grids/connected-cubic.md) · [Single-budget cubic proof](research/proofs/single-budget-cubic-cutoff.md) · [Lean](McspLean/TaggedRectangles.lean)

**3. A conditional reduction from SAT to one MCSP instance** (written)

Under four unproved assumptions, a deterministic polynomial-time algorithm maps each formula to one fully written table `T` and one cutoff `s`, with `C(T) ≤ s` if the formula is satisfiable and `C(T) > hs` if not, for any fixed `h ≥ 1`. The assumptions are a locally accessible hard key, an independent hard hitting word, a one-bit-stretch generator exponentially secure against nondeterministic tests, and a compact non-interactive witness-indistinguishable proof. Part 2 states each one precisely. This is the output format Levin’s question asks for. [Part 2](docs/monograph/parts/02-conditional-reduction/page-1.md#records-conditional-reduction)

### Further results

| Result | Label |
|---|---|
| `C(f) ≥ 2n + t - 2` when `t + 2 ≤ n` and `f` passes the affine pair test `R_t`, a condition on all affine subspaces of codimension up to `t`. Formalizes Demenkov–Kulikov gate elimination. [Scope](McspLean/README.md#affine-pair-test) | Lean |
| No six-input function passes `R_0` (every `f : F_2^6 -> F_2` misses at least one direction pair on parity squares alone), fixing the exact onset of `R_0` to `n* = 7` and sharpening `t + 7 ≤ n` (`2n + t - 2 ≤ 3n - 9`) via Lean's `seven_remaining_of_no_six`. [Proof](research/proofs/six-input-r0-impossibility.md) · [Ledger](docs/monograph/verification.md#six-input-r0) | Written, computed (Lean bridge) |
| `C(f) ≥ 3n - 4d + 1` for *affine dispersers*, non-constant on every `d`-dimensional affine subspace. For small `d`, existence is by counting only. [Scope](McspLean/README.md#affine-dispersers) | Lean |
| `C(f) > 4.6177n` (`4.6178n - O(log^C n)`) for Xin Li’s polynomial-time sumset affine extractor, via anisotropic `(41/59, 30/41)` tree weights in McGuire–Schlesinger–Williams cubic-kernel cutwidth and an outward-rounded rational certificate. [Proof](research/proofs/anisotropic-cutwidth-46177.md) · [Ledger](docs/monograph/verification.md#anisotropic-cutwidth) | Written, computed |
| Inverse trace, the field trace of `1/x`: at least `2n + ⌊n/2⌋ - 7` gates for `n ≥ 10` under an assumed Kloosterman-sum bound, and at least 38 gates at `n = 18` unconditionally. [Scope](McspLean/README.md#inverse-trace-family) | Lean (first conditional) |
| Ascon S-box: *multiplicative complexity*, the least number of non-linear gates with XOR free, is exactly 5. [Scope](McspLean/README.md#ascon) | Lean |
| Limits on exact 3-SAT reductions of restricted shape: local, low degree or rank, uniform parameters. No running time is modelled, and the local limit assumes a size bound on one unsatisfiable image. [Scope](McspLean/README.md#mcsp-barriers) | Lean |
| An exact MCSP decider for explicit tables, and Shannon’s counting lower bound. [Modules](McspLean/README.md#module-reference-27-module-milestone) | Lean |
| Möbius ladder on 32 vertices: vertex cover 17, rectangle cost 65, between 13 and 52 gates. [Ledger](docs/monograph/verification.md#mobius-ladder) | Lean, computed |
| Eight-data multiplexer over AND, OR and free negations: exactly 21 gates, with exact sizes of all 6,561 restrictions. [Ledger](docs/monograph/verification.md#eight-data-multiplexer) | Written, computed |
| Eighteen-chapter companion monograph on `P` vs. `BPP`, quotient-rank Gauss sums, Horn and witness-gate thresholds, planar Max-Cut Pfaffians, weak-gate activity cutoff `3/2`, and routing entropy `D_2` around `ln(3/2)`. [Monograph](docs/randomness-and-circuits/README.md) · [Ledger](docs/monograph/verification.md#randomness-and-circuits) | Written, computed |

Every other result, with its label: [verification ledger](docs/monograph/verification.md#status-at-a-glance) · [circuit-library scope notes](McspLean/README.md#scope-of-each-result)

### Still open

- **Levin’s question:** unconditional NP-hardness of MCSP under deterministic many-one reductions.
- An explicit family of quadratic dispersers at the parameters the `3.05n` bound needs.
- The cutoff question at one square-root budget, for a different graph encoding. [Ledger](docs/monograph/verification.md#polynomial-hadamard)

[All open proof obligations](docs/monograph/parts/11-open-problems.md)

## Where to go

| If you want to… | Start here |
|---|---|
| Understand the question | [The question and the circuit model](docs/monograph/parts/00-introduction.md) |
| Read the monograph | [Contents](docs/monograph/README.md) |
| Read the companion monograph on `P` vs. `BPP` | [How Much Does Randomness Buy?](docs/randomness-and-circuits/README.md) |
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

The audit confirms that the proofs use no `sorry`, no custom axioms and no `native_decide`, and that every audited declaration depends only on Lean’s three standard axioms. Add `--run-replays` to the monograph check to run the twenty replay suites. [What each script checks](scripts/README.md)

## Contributing and citing

[CONTRIBUTING.md](CONTRIBUTING.md) lists the rules the checks enforce. To cite the project, use GitHub’s **Cite this repository** button, which reads [CITATION.cff](CITATION.cff).

## Repository layout

```text
McspLean/        Circuit library, with its reference in McspLean/README.md
Monograph/       Lean proofs that support the monograph
docs/
  monograph/     The monograph, its verification ledger and its sources
  randomness-and-circuits/  Companion 18-chapter monograph on P vs. BPP and noisy circuits
research/        Reports, replay programs and LRAT certificates
scripts/         Audits and documentation checks
```

## License

[Apache License 2.0](./LICENSE)
