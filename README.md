<div align="center">

# MCSP Circuit Bounds

### How small can a Boolean circuit be — and how hard is it to find out?

Machine-checked circuit lower bounds in Lean 4, a research monograph on Levin’s question,<br>
and an 18-chapter companion monograph on `P` versus `BPP`.

[![Lean 4 Build & Axiom Audit](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](./lean-toolchain)
[![Dependencies](https://img.shields.io/badge/dependencies-zero%20(no%20Mathlib)-brightgreen)](./lakefile.toml)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey)](./LICENSE)

**[📖 MCSP Monograph](docs/monograph/README.md)** &nbsp;·&nbsp;
**[📘 `P` vs. `BPP` Monograph](docs/randomness-and-circuits/README.md)** &nbsp;·&nbsp;
**[✅ Verification Ledger](docs/monograph/verification.md)** &nbsp;·&nbsp;
**[🧮 Lean Library](McspLean/README.md)** &nbsp;·&nbsp;
**[🔁 20 Replay Suites](research/README.md)**

| 73 | 1,854 | 456 | 0 |
|:---:|:---:|:---:|:---:|
| Lean modules | theorems | axiom-audited declarations | external dependencies |

</div>

---

## Overview

The **Minimum Circuit Size Problem (MCSP)** asks: given the complete truth table of a Boolean function and an integer `s`, is there a Boolean circuit with at most `s` gates that computes it? A candidate circuit is easy to evaluate, so MCSP lies in `NP`. **Levin’s question**—open since the 1970s—asks whether MCSP is `NP`-complete. Alongside it sits **`P` versus `BPP`**: whether every fast bounded-error randomized algorithm admits a fast deterministic simulation.

| Pillar | Scope | Entry Point |
|---|---|---|
| **1. Zero-Dependency Lean 4 Library** | Kernel-checked unrestricted $`B_2`$ circuit lower bounds (`3.05n`, `3n - 4d + 1`, `2n + t - 2`, `n = 18` inverse trace), Ascon S-box `MC = 5`, rectangle-cover dualities, and reduction barriers—with no Mathlib and no custom axioms. | [`McspLean/`](McspLean/README.md) · [`Monograph/`](Monograph/README.md) |
| **2. MCSP Research Monograph & Explicit Bounds** | Conditional 1-query SAT-to-MCSP reduction, all-budget and single-budget (`K(N) = N/2 + ⌊√N⌋`) cubic graph cutoff equivalences (`P = NP`), six-input `R_0` exclusion (`n* = 7`), and an explicit `C(f) > 4.6177n` cutwidth bound on Xin Li’s affine extractor. | [`docs/monograph/`](docs/monograph/README.md) · [`research/proofs/`](research/README.md#written-proofs) |
| **3. Companion Monograph (*How Much Does Randomness Buy?*)** | Eighteen-chapter course and research monograph mapping sharp deterministic-vs.-`PromiseBPP` / `#P` / `#W[1]` thresholds across algebraic slice rank, Horn marginals, planar Max-Cut Pfaffians, shared weak gates, gate activity, and routing entropy. | [`docs/randomness-and-circuits/`](docs/randomness-and-circuits/README.md) |

> [!IMPORTANT]
> **Both Levin’s question and `P` versus `BPP` remain open, and nothing here claims to settle either.** Every claim is explicitly labeled **Lean** (checked by the Lean kernel), **written** (proved on paper; complexity classes and polynomial time are not formalized in Lean), **computed** (reproducible finite replay), or **open**.

---

## Headline Contributions

Circuits are unrestricted unless noted otherwise: all sixteen two-input operations (the full binary basis $`B_2`$), free negations, and unbounded fan-out. `C(f)` denotes the minimum gate count of `f`.

### 1. Machine-checked `3.05n` quadratic-disperser lower bound · `Lean`
If `f` on `n` inputs is non-constant on every common zero set of at most `K` quadratic polynomials (`ab + c = 0` with affine `a, b, c` suffices) containing at least `s` points, with `102n + 50 ≤ 50K`, `s ≥ 1`, and `4s ≤ 2^t`, then **`C(f) ≥ 3.05n - 5.1t`**. Lean also proves existence by counting for `K(n² + n + 1) + 1 < s ≤ 2^n`, allowing `t = O(log n)` (non-explicit). Formalizes Golovnev–Kulikov weighted gate elimination from first principles.  
→ [Scope](McspLean/README.md#quadratic-dispersers) · [Lean module](McspLean/WeightedQuadElim.lean) · [Context](docs/monograph/parts/00-introduction.md#model-difficulty)

### 2. Explicit `C(f) > 4.6177n` bound via anisotropic cutwidth & the `4n` local-elimination barrier · `Written, computed`
Replacing top-down local gate elimination (which provably saturates at coefficient `4` on product-masked and `r = n/4` self-masked spines without global minimality) with McGuire–Schlesinger–Williams cubic-kernel cutwidth and anisotropic universal-cover tree weights `(41/59, 30/41)` certifies $`1 + 1/M \in [4.617790, 4.617814]`$ via `16,384` outward-rounded rational subintervals—proving **`C(f) > 4.6177n`** eventually for Xin Li’s polynomial-time sumset affine extractor.  
→ [Anisotropic cutwidth proof](research/proofs/anisotropic-cutwidth-46177.md) · [Rational replay](research/replays/anisotropic-cutwidth/check_cutwidth_bound.py) · [`4n` pincer & spine barrier](research/proofs/minimal-circuit-4n-analysis.md) · [Ledger](docs/monograph/verification.md#anisotropic-cutwidth)

### 3. Exact tagged-graph costs and single-budget cubic cutoff `⟺ P = NP` · `Lean + Written + Computed`
On any triangle-free graph `G` with `m` edges and minimum vertex cover `τ(G)`, Lean proves the tagged incidence table `T_G` has exact rectangle partition cost **`m + τ(G)`**—whereas on a 32-edge matching, exact rectangle cost is `64` and exact circuit size is `11` gates. On paper (with Lean-checked interval-pruning and cubic-cell lemmas), a polynomial-time rule outputting a cutoff `s` with `τ(G) ≤ k ⟺ C(T_G) ≤ s` exists **if and only if `P = NP`**, even on connected simple cubic graphs and even at the **single** square-root-shifted budget `K(N) = N/2 + ⌊√N⌋` via cross-wire parity transposition `e_0 ↔ f_0`. *(Applies to this fixed writer, not unconditional NP-hardness of MCSP.)*  
→ [Single-budget cubic proof](research/proofs/single-budget-cubic-cutoff.md) · [Connected cubic proof](research/replays/connected-edge-grids/connected-cubic.md) · [General proof](research/replays/hard-restrictions/edge-numbered-writer.md) · [Lean](McspLean/TaggedRectangles.lean) · [Ledger](docs/monograph/verification.md#all-budgets-cutoff)

### 4. Conditional SAT-to-MCSP gap reduction · `Written`
Under four explicit hardness and proof-system assumptions (locally accessible hard key, independent hitting word, nondeterministically secure one-bit-stretch generator, and compact NIWI proof), a deterministic polynomial-time reduction maps each SAT formula to a single explicit truth table `T` and cutoff `s` separating `C(T) ≤ s` from `C(T) > hs` for any fixed `h ≥ 1`.  
→ [Part 2 of the monograph](docs/monograph/parts/02-conditional-reduction/page-1.md#records-conditional-reduction) · [Unified roadmap](research/proofs/unified-mcsp-bpp-monograph-and-roadmap.md)

---

## Circuit Lower Bounds, Exact Synthesis & Barrier Results

| Result | Key Statement | Status |
|---|---|---|
| **Demenkov–Kulikov affine pair test `R_t`** | `C(f) ≥ 2n + t - 2` whenever `t + 2 ≤ n` and `f` passes `R_t` on codimension-`≤ t` flats. [Scope](McspLean/README.md#affine-pair-test) | `Lean` |
| **Six-input `R_0` exclusion & `3n - 9` ceiling** | Every `f : F_2^6 → F_2` fails `R_0` on parity squares alone (`3,011` orbits, `4,590,592` lifts), fixing exact onset `n* = 7` and `t + 7 ≤ n` (`2n + t - 2 ≤ 3n - 9`) via `seven_remaining_of_no_six`. [Proof](research/proofs/six-input-r0-impossibility.md) · [Ledger](docs/monograph/verification.md#six-input-r0) | `Written, computed` *(Lean bridge)* |
| **Affine & period-free dispersers** | `C(f) ≥ 3n - 4d + 1` for dimension-`d` affine dispersers (existence by counting in Lean). [Scope](McspLean/README.md#affine-dispersers) | `Lean` |
| **Finite-field inverse trace `Tr(1/x)`** | Unconditional `C(f) ≥ 38` at `n = 18`; conditional `2n + ⌊n/2⌋ - 7` for `n ≥ 10` under Kloosterman bound. [Scope](McspLean/README.md#inverse-trace-family) | `Lean` *(general case conditional)* |
| **NIST SP 800-232 Ascon 5-bit S-box** | Multiplicative complexity (`AND` count with free `XOR`/`NOT`) is **exact: `5`**. [Scope](McspLean/README.md#ascon) | `Lean` |
| **32-vertex Möbius ladder** | Vertex cover `17`, rectangle cost `65`, ordinary circuit size `13 ≤ C(T_G) ≤ 52`. [Ledger](docs/monograph/verification.md#mobius-ladder) | `Lean, computed` |
| **Eight-data De Morgan multiplexer** | Exact size **`21` gates** over `AND`/`OR` with free negations (`19` with one fixed datum), plus exact minima across all `3^8 = 6,561` restrictions. [Ledger](docs/monograph/verification.md#eight-data-multiplexer) | `Written, computed` |
| **Polynomial–Hadamard frontier laws** | Band-2 linear closure, `0.75×` entropy deficit, `N = 2^k` Lucas invariant, `N = 16, 24` `c = 1` collision exclusion, and `s*(H)` drift barrier. [Proof](research/proofs/polynomial-hadamard-obstructions-and-frontier.md) | `Written, computed` |
| **MCSP decider, Shannon & local barriers** | Kernel-verified exact MCSP decider, Shannon counting bound, and structural limits on local / low-degree / uniform 3-SAT reductions. [Scope](McspLean/README.md#mcsp-barriers) | `Lean` |

Full claim-by-claim breakdown: [Verification ledger](docs/monograph/verification.md#status-at-a-glance) · [`McspLean` scope notes](McspLean/README.md#scope-of-each-result)

---

## Companion Monograph: *How Much Does Randomness Buy?* (`P` vs. `BPP`)

The [18-chapter companion monograph](docs/randomness-and-circuits/README.md) ([7-suite replay](research/replays/randomness-and-circuits/check_randomness_monograph.py)) maps exact algorithmic-to-hardness boundaries across randomized circuit models:

| Chapters | Model & Parameter | Deterministic `P` Regime | Matching Hardness / Information Barrier |
|---|---|---|---|
| **[Ch. 1–6](docs/randomness-and-circuits/02-descriptions-and-quadratic-slices.md)** | Grammar words, quotient rank `K`, SoS & gate-error filters | Exact count in `2^K poly` (`K = rank[A B] - rank A`); density-`1/2` filter keeps bias `2^{1-g}μ` | Cycle words invert grammar cutoffs; 4-vertex path encodes cubics; SoS admits `[0,1]` for `6(d+1)Δ < hN` |
| **[Ch. 7–11](docs/randomness-and-circuits/03-horn-marginals-and-gate-strength.md)** | Horn degree `Δ`, witness strength `k`, weak bias `H = ∑ t_v²` | `Δ ≤ 6` FPTAS; `k = 2` (`u = 4`) gap in `P`; bounded `H ≤ B` spin truncation in `P` | `Δ = 7` tree bistability & `Δ ≤ 672` `PromiseBPP`-hard; `k = 1` exact count `#P`-hard; `t ≤ G^{-1/2+ε}` `PromiseBPP`-hard |
| **[Ch. 12](docs/randomness-and-circuits/04-planar-counting-and-shared-wires.md#planar-counting)** | Planar + 1-reference subcubic Max-Cut (`f` faces) | Single Walsh coeff in `P`; `f`-face conditioning in `2^{O(f)} poly` | `8k+1`-gate pair agrees through degree `2k`; sharp common-filter density `3/(2·64^k)` & `≥ (64/13)^k / (3(8k+1))` queries |
| **[Ch. 13–14](docs/randomness-and-circuits/04-planar-counting-and-shared-wires.md#formula-ancestry)** | Weak-gate formulas vs. shared wires & input exploration | `E[K] ≤ 1 + 3q + 50H` primary bits (`O(q + H + log(1/η) + log log m)` seed) | 1-`NAND` formula error `Θ(N^{log_2(1-t)})`; **one** `H = k - 1` prob or `H = 0` Walsh coeff is `#W[1]`-hard (`k`-matchings) |
| **[Ch. 15–18](docs/randomness-and-circuits/05-activity-entropy-and-priorities.md)** | Private activity `V = ∑ t_v² I_v` & two-gate routing `D_2` | Rate `a ≥ 1/2` (`P`), fixed `E_0[e^{V/4}] ≤ M < 3/2` (`P`), and `D_2 ≤ ln(3/2) + 2^{-CN}` (`P`) | `PromiseBPP`-hard **at `E_0[e^{V/4}] ≤ 3/2`**, at `0 < D_2 - ln(3/2) ≤ 2^{-N^η}` (`∀ η < 1`), and `2^{-κ√N}` under `P_0` |

---

## Still Open

- **Levin’s question:** Unconditional `NP`-hardness of MCSP under deterministic many-one reductions.
- **`P` versus `BPP` & intermediate weak-gate regimes:** Closing weak-gate `n`-bit parity (`Ω(n log n)` vs. `O(n log² n)` at `t = 1/⌈√(log_2 n)⌉`) and shared-wire gap decision at `t ≤ (log_2 G)/√G` (which would imply a `2^{O(√(S log S))}` deterministic simulation for size-`S` `BPP` circuits).
- **Explicit `3.05n` quadratic dispersers** at the full rank-two equation budget `K ≈ 2.04n`.
- **Single-budget Polynomial–Hadamard cutoff** at `K(N) = N/2 + ⌊√N⌋` for unrestricted label-dependent rules. [Ledger](docs/monograph/verification.md#polynomial-hadamard)

Full list of open obligations: [MCSP open problems](docs/monograph/parts/11-open-problems.md) · [Randomness & Circuits priorities](docs/randomness-and-circuits/05-activity-entropy-and-priorities.md#research-directions)

---

## Build and Verify

Requires [elan](https://github.com/leanprover/elan) (installs pinned Lean `4.36.0`) and Python `3.10+` (`pip install -r requirements.txt` adds NumPy for the multiplexer three-gate census; use `python` on Windows).

```bash
lake build                                            # compile both zero-dependency Lean libraries
python3 scripts/check_trust_base.py --check-axioms    # static token scan + kernel axiom audit
python3 scripts/check_monograph.py                    # links, formulas, navigation & SHA-256 manifests
python3 scripts/check_monograph.py --run-replays      # run all 20 portable research replay suites
python3 -B research/lrat/replay.py                    # verify all 10 LRAT certificates
```

The trust audit confirms zero `sorry`, zero custom axioms, and zero `native_decide`: every audited declaration depends only on Lean’s standard axioms (`propext`, `Classical.choice`, `Quot.sound`). See [scripts/README.md](scripts/README.md) and [CONTRIBUTING.md](CONTRIBUTING.md).

---

## Where to Go & Repository Layout

| Goal | Start Here |
|---|---|
| Gentle introduction to MCSP & circuit models | [Part 0: The question and the circuit model](docs/monograph/parts/00-introduction.md) |
| First-principles course & 18-chapter `P` vs. `BPP` monograph | [How Much Does Randomness Buy?](docs/randomness-and-circuits/README.md) |
| Latest graph-cutoff, `R_0`, and cutwidth results | [Part 9: Current results](docs/monograph/parts/09-current-results.md) · [Unified roadmap](research/proofs/unified-mcsp-bpp-monograph-and-roadmap.md) |
| Claim-by-claim verification status | [Verification ledger](docs/monograph/verification.md) |
| Browse Lean modules & theorem inventories | [`McspLean` reference](McspLean/README.md) · [`Monograph` proofs](Monograph/README.md) |
| Run standalone reports & finite replays | [Research reports and 20 replay suites](research/README.md) |

```text
McspLean/                       Core Boolean circuit lower-bound & MCSP library (Lean 4)
Monograph/                      Lean 4 modules formalizing monograph gadgets and lemmas
docs/
  monograph/                    13-part MCSP monograph, verification ledger & embedded sources
  randomness-and-circuits/      18-chapter companion monograph on P vs. BPP and noisy circuits
research/
  proofs/                       Standalone written proofs (>4.6177n cutwidth, n=6 R_0, cubic K(N), 4n)
  replays/                      20 SHA-256-pinned portable verification suites
  reports/                      16 research reports (Part 10 of the MCSP monograph)
  lrat/                         10 DIMACS generators and Lean-verified LRAT refutations
scripts/                        Trust-base, axiom, Markdown/LaTeX, and monograph auditors
```

## Citing & License

Use GitHub’s **Cite this repository** button ([CITATION.cff](CITATION.cff)) · Licensed under [Apache License 2.0](./LICENSE).
