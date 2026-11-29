# Verification ledger

The repository builds two zero-external-dependency libraries with Lean 4.36.0. The table specifies the part of each result that a reader can check. The claims about polynomial-time reductions quantify over algorithms and their running times. Their proofs appear in the manuscript and research notes. [Current results](parts/09-current-results.md) · [Reproducible research](../../research/README.md)

## Status at a glance

| Claim | Status |
|---|---|
| [Minimum rectangle cost $m+\tau(G)$ for the tagged edge table](#tagged-rectangle-cost) | Lean theorem |
| [Matching of $2^r$ edges](#matching) | Lean theorem |
| [32-vertex Möbius ladder](#mobius-ladder) | Lean theorems and exhaustive replay |
| [Polynomial-time exact cutoff for the fixed tagged writer at every cover budget iff $\mathrm P=\mathrm{NP}$](#all-budgets-cutoff) | Written theorem · Lean components · Finite replay |
| [The same cutoff equivalence on connected triangle-free cubic graphs](#cubic-graphs) | Written theorem · Lean components · Finite replay |
| [Polynomial–Hadamard graph encoding](#polynomial-hadamard) | Earlier written theorem · Open |
| [Pascal support and translation distance](#pascal-support) | Lean theorem |
| [Distinct grammar factors and order reversal](#grammar-factors) | Lean theorem · Written proofs |
| [A verified cover from a public forward evaluator](#forward-evaluator-cover) | Lean theorem · Written proofs |
| [Conditional generators of original hard NO outputs](#hard-no-generators) | Conditional written theorems · Lean components |
| [Exact eight-data multiplexer and cofactor spectrum](#eight-data-multiplexer) | Written proof and finite exhaustive computation |
| [Earlier formal development and quadratic-variety certificates](#earlier-development) | Lean theorems · Ten LRAT checks |
| [One ordinary explicit table and cutoff for SAT](#one-table-for-sat) | Open unconditionally |

The circuit-library results have their own scope notes in the [`McspLean` reference](../../McspLean/README.md#scope-of-each-result).

| Circuit-library result | Status |
|---|---|
| [$`3.05n`$ (`61/20 n`) lower bound for quadratic dispersers & fixed-potential ceiling](../../McspLean/README.md#quadratic-dispersers) | Unconditionally proved |
| [Existential $3.05n - O(\log n)$ hardness & Hamming-ball robustness](../../McspLean/README.md#existential-hardness) | Unconditionally proved *(existence by counting; non-explicit)* |
| [$`3n - 4d + 1`$ & $3n - 2d - 1$ lower bounds for affine / period-free dispersers](../../McspLean/README.md#affine-dispersers) | Unconditionally proved |
| [Reed–Muller rank certificates for $`R_t`$ and affine dispersion](../../McspLean/README.md#reed-muller-certificates) | Certificate soundness |
| [18-bit inverse trace over the full binary basis](../../McspLean/README.md#inverse-trace-18) | Unconditionally proved |
| [Inverse-trace family bound $`2n + \lfloor n/2 \rfloor - 7`$](../../McspLean/README.md#inverse-trace-family) | Conditional on the ordinary Kloosterman bound |
| [Demenkov–Kulikov $2n+t-2$ bound and the finite $`R_0`$ boundary](../../McspLean/README.md#affine-pair-test) | Lean theorems, with the six-input exclusion open |
| [NIST SP 800-232 Ascon 5-bit S-box multiplicative complexity = 5](../../McspLean/README.md#ascon) | Unconditionally proved |
| [Partial multi-output $`B_2`$-MCSP & structural barriers for reductions to Explicit Total $`B_2`$-MCSP](../../McspLean/README.md#mcsp-barriers) | Proved as stated; no complexity classes formalized |

## The claims in detail

<a id="tagged-rectangle-cost"></a>

### Minimum rectangle cost $m+\tau(G)$ for the tagged edge table

**Lean theorem.** The forward and reverse conversions, the exact minimum, and zero padding are proved by `Graph.rectangleCover_iff`, `Graph.minimum_rectangleCover`, and `Graph.padded_cover_iff` in the `McspLean.TaggedRectangles` namespace.

Sources: [TaggedRectangles](../../McspLean/TaggedRectangles.lean)

<a id="matching"></a>

### Matching of $2^r$ edges

**Lean theorem.** `matching_rectangles_exact` and `matching_circuit_exact` cover every natural $r$, including zero. `matching_32` gives 64 rectangles and 11 ordinary gates. `Circuit.essential_inputs_le_gates_add_one` proves the lower-bound principle for arbitrary gate lists.

Sources: [TaggedMatching](../../McspLean/TaggedMatching.lean)

<a id="mobius-ladder"></a>

### 32-vertex Möbius ladder

**Lean theorems and exhaustive replay.** `vertex_cover_exact` and `rectangle_cover_exact` give 17 vertices and 65 rectangles. `size_ge_13` and `size_le_52` give $13\le C(T)\le52$ for the padded tagged table. `cutoff_checkpoint` proves that at $k=16$ the gate cutoff 64 accepts, while cutoff 12 rejects. The independent program evaluates all 16,384 rows.

Sources: [Lean circuit](../../Monograph/MobiusLadder.lean) · [Lean cover certificate](../../Monograph/MobiusCover.lean) · [Gate replay](../../research/replays/mobius-ladder/verify.py)

<a id="all-budgets-cutoff"></a>

### Polynomial-time exact cutoff for the fixed tagged writer at every cover budget iff $\mathrm P=\mathrm{NP}$

- **Written theorem.** Guarded SAT, two grids, one shared subfunction and deletion of one excluded candidate prove the implication.
- **Lean components.** `true_cost_mem`, `compatible_count`, `compatible_count_classes` and `sequential_deletion_invariant` verify the interval arithmetic, class generalization and preservation of a satisfying candidate.
- **Finite replay.** Tests cover the actual graph and table constructors and include unsafe simultaneous-deletion controls.

Sources: [Proof](../../research/replays/hard-restrictions/edge-numbered-writer.md) · [Lean](../../Monograph/IntervalPruning.lean)

<a id="cubic-graphs"></a>

### The same cutoff equivalence on connected triangle-free cubic graphs

- **Written theorem** with invalid addresses set to zero.
- **Lean components** verify the degree-filling gadget, the two edge replacements and local cost inequalities.
- **Finite replay** computes exact graph optima and compares the emitted wrapper with directly computed entries.

Sources: [Proof](../../research/replays/connected-edge-grids/connected-cubic.md) · [Lean](../../Monograph/EdgeCellKernels.lean) · [Transcript](../../research/replays/connected-edge-grids/verification.md)

<a id="polynomial-hadamard"></a>

### Polynomial–Hadamard graph encoding

- **Earlier written theorem.** Revision 5, Chapter 5 proves the all-budgets equivalence for this different writer. For the single square-root budget, query lower bounds, translation distance, and signed-equivalence tests limit particular strategies.
- **Open** for a general polynomial-time label-dependent cutoff at that single budget.

Sources: [Original theorem](parts/01-foundations/page-2.md#rev5--one-table-and-two-different-cutoff-questions) · [Later graph proofs](../../research/replays/global-queries/README.md)

<a id="pascal-support"></a>

### Pascal support and translation distance

**Lean theorem.** In a three-slot row encoding at even order with nonzero first and second entries, and $6N ≤ Q \lt 12N$, the actual number $d$ of changed coefficient words under any nonzero field translation satisfies $d² ≥ Q/8$. The proof verifies polynomial substitution and the support argument. First-order signed rigidity and the asymptotic labeling construction have separate proofs.

Sources: [Lean field translation](../../Monograph/PascalSupport.lean) · [Finite census](../../research/replays/hard-restrictions/first-order-signed-rigidity.md) · [Labeling proof](../../research/proofs/signed-isolation.md)

<a id="grammar-factors"></a>

### Distinct grammar factors and order reversal

**Lean theorem** `distinct_factors_le` proves the catalog bound for actual expansions of earlier-indexed acyclic rules. `factor_certificate_reverses_cutoff` checks the reversal given its witnesses. The equal-length word families, circuit estimates and counting existence of a hard prefix have **written proofs**. The anchored hardness image remains open.

Sources: [Lean](../../Monograph/GrammarFactors.lean) · [Proof](../../research/replays/hard-restrictions/grammar-overlap.md)

<a id="forward-evaluator-cover"></a>

### A verified cover from a public forward evaluator

**Lean theorem** `forward_cover_guarantee` uses a bounded-alternation fitting decoder and proves the computed cover has at most the number of nonignored vertices. The public dictionary and search are implemented. The sharper queue query bound and the separate low-layer symmetry algorithm have **written proofs** and finite replays.

Sources: [Lean](../../Monograph/CoverDescent.lean) · [Alternation](../../research/replays/hard-restrictions/alternating-recovery.md) · [Symmetry](../../research/replays/hard-restrictions/symmetric-recovery.md)

<a id="hard-no-generators"></a>

### Conditional generators of original hard NO outputs

- **Conditional written theorems.** The hardness-of-inversion premise, quantifier order and variable-count strengthening appear in the notes.
- **Lean components** prove an honest public triple is accepted, a flipped one is rejected under injectivity, mass concentration yields a large bin, and a finite union bound produces a seed passing all retained tests.

Sources: [Lean](../../Monograph/HardOutputCounting.lean) · [Assumption and generator](../../research/replays/hard-restrictions/hard-no-generators.md) · [Universal sequence](../../research/replays/hard-restrictions/universal-sequence.md)

<a id="eight-data-multiplexer"></a>

### Exact eight-data multiplexer and cofactor spectrum

**Written proof and finite exhaustive computation** over binary AND/OR with free inversions. The portable catalogue checks and native rebuilding commands are included. The basis, finite lower-bound enumerations and constructive upper bounds are specified separately.

Sources: [Census and proof](../../research/replays/masked-keys/README.md)

<a id="earlier-development"></a>

### Earlier formal development and quadratic-variety certificates

- **Lean theorems.** The inventory records the file, original source, integrated digest and names of the public theorems from the earlier manuscripts and patches.
- **Ten LRAT checks** regenerate DIMACS instances and verify the supplied refutations using Lean’s standard-library checker. The mathematical bridge from these finite encodings to each variety condition is described in the certificate documentation.

Sources: [Formal inventory](../../Monograph/LegacySources.md) · [LRAT evidence](../../research/lrat/README.md)

<a id="one-table-for-sat"></a>

### One ordinary explicit table and cutoff for SAT

**Open unconditionally.** Part 2’s conditional construction retains the quantitative record and proof-system premises. Results for restricted representations, implicit tables, and specific writers have their own hypotheses.

Sources: [Construction](parts/02-conditional-reduction/page-1.md#records) · [Open obligations](parts/11-open-problems.md#open)

## Running the checks

For this edition, all 14 portable replay groups, all 45 finite programs embedded in the original master, and all ten regenerated LRAT instances passed. Independent native runs rebuilt the eight-data multiplexer cofactor census, checked the endpoint with both solvers, and reproduced all 2,286 field-shift rows. The 76 embedded source files match the supplied master's SHA-256 manifest. [Replay programs](../../research/README.md) · [Historical driver](parts/12-replay-and-sources.md#verification) · [LRAT instances](../../research/lrat/README.md)

~~~sh
lake build
python scripts/check_trust_base.py --check-axioms
python scripts/check_monograph.py
python -B research/lrat/replay.py
~~~

Run `python scripts/check_monograph.py --run-replays` to execute every portable replay on a temporary copy. Some reports also give independent native enumerations. [Programs and requirements](../../research/README.md)

The publication check scans every Markdown page for broken local links, missing anchors and malformed equations. The rendering audit also compared formulas with GitHub’s Markdown output and tested each distinct formula in GitHub’s math renderer. Page paths and section anchors stay fixed when an equation changes. The 76 original source files are published on four source pages. [Contents and source pages](README.md)

The trust audit scanned 73 Lean modules for proof escapes and checked the axiom dependencies of 456 distinct named declarations. The core list contributed 100, the archival list 290, and the continuation list 66. Every dependency was among Lean’s standard axioms `propext`, `Classical.choice`, and `Quot.sound`. To replay the compiled declarations independently, run `lake env leanchecker --fresh Monograph` and `lake env leanchecker --fresh McspLean` after building. [Core audit](../../scripts/AuditAxioms.lean) · [Archival audit](../../scripts/AuditMonographLegacy.lean) · [Continuation audit](../../scripts/AuditMonograph.lean)

The pages under `parts/` are the monograph text and are edited directly. The four source pages carry the 76 source payloads from the supplied eight-part edition, and Part 10 lists the sixteen Markdown reports, which are edited as standalone files. Run `python scripts/check_monograph.py --write-reader` to refresh the navigation of every page, the Part 10 table and the contents page. Use `--extract-to PATH` on a fresh directory to materialize the historical source tree with verified file hashes, or `--write-single-file PATH` to build the whole monograph as one file. [Source pages](README.md#embedded-sources-and-certificates) · [Source manifest](../../research/embedded-sources.sha256)
