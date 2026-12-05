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
| [Single-budget connected cubic cutoff at $`K(N)=N/2+\lfloor\sqrt N\rfloor`$ and sublinear-wrapper meta-theorem](#single-budget-cubic-cutoff) | Written theorems · Lean components · Finite replay |
| [Polynomial–Hadamard graph encoding](#polynomial-hadamard) | Earlier written theorem · Open |
| [Polynomial–Hadamard Band-2 collision, $0.75\times$ entropy deficit, $`N=2^k`$ Lucas invariant, and tight-adversary drift barrier](#polynomial-hadamard-frontier) | Written theorems · Finite replay |
| [Six-input $`R_0`$ impossibility, exact onset $`n^*=7`$, and universal $`3n-9`$ ceiling](#six-input-r0) | Written proof · Exhaustive replay · Lean bridge |
| [Product-masked disperser barrier, multi-step domino/spine laws, and 4-way pincer on $`4n`$ circuits](#product-masked-barrier) | Written theorems · Finite replay |
| [Anisotropic `(41/59, 30/41)` cubic-kernel cutwidth bound $`s_n \gt 4.6177n`$ on Li's extractor](#anisotropic-cutwidth) | Written theorem · Rational interval replay |
| [Eighteen-chapter companion monograph on `P` vs. `BPP`, planar Max-Cut, weak gates, activity & routing entropy](#randomness-and-circuits) | Written theorems · Finite replay |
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
| [Demenkov–Kulikov $2n+t-2$ bound and the finite $`R_0`$ boundary](../../McspLean/README.md#affine-pair-test) | Lean theorems up to five inputs and conditional $`3n-9`$ bridge; [six-input exclusion proved by written quotient argument and exhaustive replay](#six-input-r0) |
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

<a id="single-budget-cubic-cutoff"></a>

### Single-budget connected cubic cutoff at $`K(N)=N/2+\lfloor\sqrt N\rfloor`$ and sublinear-wrapper meta-theorem

- **Written theorems.** Cross-wire swap $`e_0\leftrightarrow f_0`$ breaks Whitney's line-graph invariance across connected simple cubic pairs while preserving all variable-symmetric circuit measures; matched $`Q_3-(000,001)`$ zero-excess splices lift interval pruning to a single connected simple triangle-free cubic budget $`K(N)`$ across `FP`, `FP/poly`, and two-sided `BPP`, and extend to $`O(\log^2|V|)`$ windows, polynomial promise slack, lexicographic sorting, and local-neighborhood canonization.
- **Lean components.** Interval pruning (`IntervalPruning.lean`) and local cubic cell kernels (`EdgeCellKernels.lean`).
- **Finite replay.** Bit-sliced verification across $274.8\text{B}$ table entries, connected cubic invariants, and exact witness costs.

Sources: [Proof](../../research/proofs/single-budget-cubic-cutoff.md) · [Replay](../../research/replays/single-budget-cubic/check_single_budget_cubic.py)

<a id="polynomial-hadamard-frontier"></a>

### Polynomial–Hadamard Band-2 collision, $0.75\times$ entropy deficit, $`N=2^k`$ Lucas invariant, and tight-adversary drift barrier

- **Written theorems and finite replay.** Proves exact self-closure of Band 2 (`512..575`) under row-512 translation, strict sorting survival rate $`2{,}790/39{,}711`$, two-term asymptotic count $`\log_2|\mathcal P_N|=\frac98 N\log_2 N-1.924912\,N+O(\log N)`$ for twice-subdivided simple cubic graphs, the degree-$`(D-2)`$ switch barrier, the exact MSB bit-slice Lucas and modulo-$`4`$ top-row invariant at all $`N=2^k`$ alongside exhaustive $`c=1`$ collision exclusion at $`N=16`$ and $`N=24`$, the tight-adversary single-budget drift barrier ($`s^*(H)=C_{B_2}(T_H)-\mathbf 1_{[\tau(H)\gt K(N)]}`$), and the writer-injectivity barrier on short negative exact-size certificates.

Sources: [Proof](../../research/proofs/polynomial-hadamard-obstructions-and-frontier.md) · [Replay](../../research/replays/polynomial-hadamard-frontier/check_ph_obstructions.py)

<a id="six-input-r0"></a>

### Six-input $`R_0`$ impossibility, exact onset $`n^*=7`$, and universal $`3n-9`$ ceiling

- **Written proof, exhaustive replay, and Lean conditional bridge.** Proves across all $`2^{64}`$ six-input Boolean functions that every $`f:\mathbb F_2^6\to\mathbb F_2`$ misses at least one unordered direction pair on parity squares alone ($`\mathrm{parDef}(f)\ge1`$, hence $`\neg R_0(f)`$), analytically eliminating minimum monochromatic chord counts $`b_0\le2`$ (forcing $`k\ge20`$) and $`(b_0=3,k\in\{21,22\})`$ and exhausting all $`12`$ shift-free $`\mathrm{AGL}(5,2)`$ quotient orbits, $`3{,}011`$ canonical hitting-set pairs, and $`4{,}590{,}592`$ shear-reduced lifts. Combined with Lean's `witness7_R0` and `seven_remaining_of_no_six` (`McspLean/FiniteWitness.lean`), this fixes the exact onset dimension of $`R_0`$ to $`n^*=7`$ and sharpens $`t+7\le n`$ ($`2n+t-2\le 3n-9`$) for all $`n\ge2`$.

Sources: [Proof](../../research/proofs/six-input-r0-impossibility.md) · [Replay](../../research/replays/six-input-r0/check_no_six_r0.py) · [Lean conditional bridge](../../McspLean/FiniteWitness.lean)

<a id="product-masked-barrier"></a>

### Product-masked disperser barrier, multi-step domino/spine laws, and 4-way pincer on $`4n`$ circuits

- **Written theorems and finite replay.** Proves the universal $t\ge2$ bridge restriction lemma, canalizing-$`H`$ pincer law, $`\mathrm{AGL}(I_t,2)`$-orbit minimality collapses (including the canonical $`\le 9`$-gate witness census across all $206$ $`\mathrm{AGL}(5,2)\times\mathbb Z_2`$ orbits), the 2-step reparameterization–D4 domino cascade and pure-`AND` cycle collapse, the seed-free $>4n$ self-masked balanced spine ($`r=n/4`$), and the product-masked disperser barrier where every 1-step constructive pincer move plus promise-semantic wire deduplication retains $\sigma_t=0$ across $`(n-O(\log n))/2`$ steps while $`\mathbb F_2`$-bilinear factoring collapses size from $4n-1$ to $`2.5n+O(1)`$.

Sources: [Proof](../../research/proofs/minimal-circuit-4n-analysis.md) · [Nine-part replay](../../research/replays/minimal-circuit-4n/probe_4n_minimal_cycles.py) · [Orbit census](../../research/replays/minimal-circuit-4n/agl5_206_check.py)

<a id="anisotropic-cutwidth"></a>

### Anisotropic `(41/59, 30/41)` cubic-kernel cutwidth bound $`s_n \gt 4.6177n`$ on Li's extractor

- **Written theorem and outward-rounded rational replay.** Optimizes anisotropic universal-cover tree weights $`(\alpha,\beta)=(41/59,30/41)`$ ($`(\mu,\nu)=(3319/3481,3000/3481)`$) inside the McGuire–Schlesinger–Williams cubic-kernel cutwidth inequality, proving via covering-fiber Cauchy–Schwarz and a $`16{,}384`$-subinterval outward-rounded rational certificate that $`M \in [0.2764100204, 0.2764118240]`$ and $`1 + 1/M \in [4.6177902436, 4.6178138491] \gt 4.6177`$, so Xin Li's polynomial-time sumset affine extractor requires $`s_n \gt 4.6177n`$ unrestricted $`B_2`$ gates for all sufficiently large $`n`$ (improving on the isotropic $`p=q=1/\sqrt 2`$ point $`4.61554n`$).

Sources: [Proof](../../research/proofs/anisotropic-cutwidth-46177.md) · [Rational interval replay](../../research/replays/anisotropic-cutwidth/check_cutwidth_bound.py)

<a id="randomness-and-circuits"></a>

### Eighteen-chapter companion monograph on `P` vs. `BPP`, planar Max-Cut, weak gates, activity & routing entropy

- **Written theorems and seven-suite finite replay.** Covers anchored grammar cutoff reversals (`73,728` bit windows), $`6`$-query cycle decoding, quotient-rank $`K=\mathrm{rank}[A\;B]-\mathrm{rank}\,A`$ Gauss-sum simulation vs. 4-vertex path cubics, expander SoS collapses, $`2^{1-g}`$ gate-error filters, bipartite $`[1/3,2/3]`$ dispersal, degree-$`6`$ vs. degree-$`7`$ Horn marginals, strength-$`1/2/3`$ witness channels & `#P` virtual NAND interpolation, $`W/200`$ local privacy, weak-bias $`H=\sum t_v^2`$ expansion vs. torus amplification, planar-plus-one-reference Max-Cut Pfaffians & $`\frac{3}{2\cdot 64^k}`$ filter optimality, weak-gate formula vs. shared-wire compilers, $`O(1+H)`$ input exploration vs. `#W[1]` $`k`$-matching recovery, critical activity rate $`a=1/2`$, exact moment cutoff $`\mathbb E_0[e^{V/4}]=3/2`$, reverse-entropy endpoint $`D_{\mathrm{KL}}(P_0\Vert P_t)\le\ln(3/2)`$, and optimized two-gate routing $`D_2`$ around $`\ln(3/2)`$.

Sources: [Companion monograph](../randomness-and-circuits/README.md) · [Unified roadmap](../../research/proofs/unified-mcsp-bpp-monograph-and-roadmap.md) · [Seven-suite replay](../../research/replays/randomness-and-circuits/check_randomness_monograph.py)

## Running the checks

For this edition, all 20 portable replay groups, all 45 finite programs embedded in the original master, and all ten regenerated LRAT instances passed. Independent native runs rebuilt the eight-data multiplexer cofactor census, checked the endpoint with both solvers, and reproduced all 2,286 field-shift rows. The 76 embedded source files match the supplied master's SHA-256 manifest. [Replay programs](../../research/README.md) · [Historical driver](parts/12-replay-and-sources.md#verification) · [LRAT instances](../../research/lrat/README.md)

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
