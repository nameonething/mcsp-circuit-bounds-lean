# Research reports and replays

[Repository overview](../README.md) · [Monograph](../docs/monograph/README.md) · [Verification ledger](../docs/monograph/verification.md)

This folder holds the studies behind the monograph and the programs that reproduce their finite checks.

| Folder | Contents |
|---|---|
| [`reports/`](#reports-and-replays) | Sixteen standalone reports with 231 numbered sections. Together they form [Part 10 of the monograph](../docs/monograph/parts/10-research-reports.md#supplements). |
| [`replays/`](#reproduction) | Seventeen groups of programs, inputs and logs. Every file is pinned by SHA-256. |
| [`lrat/`](lrat/README.md) | Ten LRAT certificates and the generators that rebuild their formulas. |
| [`proofs/`](proofs/signed-isolation.md) | Written proofs on isolated signed labelings, single-budget cubic cutoffs, Polynomial–Hadamard collision obstructions, and the $4n$ product-mask barrier. |

**Requirements.** Python 3.10 or later with assertions enabled. Running all the portable groups also needs NumPy, for the exact-multiplexer three-gate equation scan: `pip install -r requirements.txt`. All commands below run from a repository checkout.

## Reports and replays

Each row pairs the reports on one question with the program that replays its finite checks. The 6,561-case report includes its eight-section appendix on the one-fixed-datum proof.

| Research question | Written reports | Replay entry point |
|---|---|---|
| Additive seeds, quadratic sources, and completion | [Additive generation and the open questions](reports/Additive-generation-and-the-MCSP-open-questions.md) | [Records and quadratics](replays/records-and-quadratics/replay_all.py) |
| Code membership at and just above the distance-three floor | [Minimum circuits for code membership](reports/Minimum-circuits-for-code-membership.md) | [Structural tests and gate reconstruction](replays/code-membership/code_membership.py) |
| Affine decoding and the one-table writer | [Affine decoder costs](reports/Affine-decoder-costs-and-one-table-MCSP.md) | [Affine completion and record replay](replays/affine-records/replay.py) |
| Earlier multiplexer lower bounds, polynomial masks, and row evidence | [Multiplexers, graph masks and evidence](reports/Multiplexers-graph-masks-and-MCSP-evidence.md) | [Circuit evidence](replays/circuit-evidence/verify.py) |
| Exact unrestricted-sharing De Morgan multiplexer | [Eight free data](reports/Exact-size-of-the-eight-data-multiplexer.md) · [One datum fixed](reports/Exact-size-with-one-multiplexer-datum-fixed.md) · [All 6,561 restrictions](reports/Exact-gate-counts-for-all-6561-multiplexer-restrictions.md) | [Exact synthesis](replays/exact-multiplexer/verify.py) · [Cofactor catalogue](replays/masked-keys/verify.py) |
| Parity specifications and interactive or static evidence | [Linear specifications and circuit evidence](reports/Linear-specifications-and-circuit-evidence.md) | [Compilation and measurement checks](replays/exact-multiplexer/README.md) |
| Nonlinear masked observations and low-dependency parity clauses | [Masked keys](reports/Recovering-completions-from-masked-key-observations.md) · [Parity clauses and affine extraction](reports/Parity-clauses-and-affine-extraction.md) | [Masked-key and parity-clause checks](replays/masked-keys/README.md) |
| Recovering a cover or the essential inputs of a hidden circuit | [Hidden support](reports/Finding-the-inputs-of-a-hidden-circuit.md) · [Compressed circuit inputs](reports/Recovering-covers-from-compressed-circuit-inputs.md) · [Nonlinear addresses](reports/Extracting-covers-from-nonlinear-addresses.md) | [Support](replays/hidden-support/run_checks.py) · [Bilinear and XOR measurements](replays/cover-recovery/run_checks.py) · [Nonlinear encoders](replays/graph-cutoffs/run_checks.py) |
| Fixed square-root budget on the polynomial–Hadamard writer | [Graph access](reports/Graph-access-lower-bounds-for-one-MCSP-table.md) · [Global queries and polynomial masks](reports/Global-graph-queries-and-polynomial-mask-bounds.md) | [Local queries](replays/graph-cutoffs/run_checks.py) · [Global queries](replays/global-queries/run_checks.py) |
| Original hard NO outputs, substring equality, graph rigidity, and the tagged table | [Hard restrictions for ordinary MCSP](reports/Hard-restrictions-for-ordinary-MCSP.md) · [Isolated signed labelings](proofs/signed-isolation.md) | [Hard restrictions](replays/hard-restrictions/run_checks.py) · [Möbius gate lists](replays/mobius-ladder/verify.py) |
| Connected triangle-free cubic graphs at all budgets | [Exact cover prices, numbering, and pruning proof](replays/connected-edge-grids/connected-cubic.md) | [Build grids, compute covers, and evaluate the gates](replays/connected-edge-grids/check_connected.py) |
| Single-budget $`K(N)=N/2+\lfloor\sqrt N\rfloor`$ connected cubic cutoffs and sublinear wrappers | [Cross-wire transposition and sublinear-wrapper meta-theorem](proofs/single-budget-cubic-cutoff.md) | [Bit-sliced paired cubic selector and SAT tournament](replays/single-budget-cubic/check_single_budget_cubic.py) |
| Polynomial–Hadamard collision obstructions and Levin frontier laws | [Band-2 closure, entropy deficit, and structural reduction laws](proofs/polynomial-hadamard-obstructions-and-frontier.md) | [Exact Band-2, Stirling, and switch checks](replays/polynomial-hadamard-frontier/check_ph_obstructions.py) |
| Minimum-circuit, $\mathrm{AGL}(n,2)$-orbit, and product-mask analysis of $4n-10d$ | [4-way pincer, `206`-orbit census, and product-mask barrier](proofs/minimal-circuit-4n-analysis.md) | [Eight-part self-contained synthesis and pincer replay](replays/minimal-circuit-4n/probe_4n_minimal_cycles.py) |

## Written proofs

The proofs that Lean does not check are Markdown files, most of them kept beside the programs that test them.

| Result | Proof |
|---|---|
| Exact cutoff for the tagged table at every cover budget iff P = NP | [Edge-numbered writer](replays/hard-restrictions/edge-numbered-writer.md) · [Independent proof](replays/hard-restrictions/independent-proof.md) |
| The same equivalence on connected triangle-free cubic graphs | [Connected cubic graphs](replays/connected-edge-grids/connected-cubic.md) |
| Isolated signed labelings | [Signed isolation](proofs/signed-isolation.md) · [First-order signed rigidity](replays/hard-restrictions/first-order-signed-rigidity.md) |
| Grammar factors and order reversal | [Grammar overlap](replays/hard-restrictions/grammar-overlap.md) |
| A verified cover from a public forward evaluator | [Alternating recovery](replays/hard-restrictions/alternating-recovery.md) · [Symmetric recovery](replays/hard-restrictions/symmetric-recovery.md) |
| Conditional generators of hard NO outputs | [Assumption and generator](replays/hard-restrictions/hard-no-generators.md) · [Universal sequence](replays/hard-restrictions/universal-sequence.md) |
| Exact eight-data multiplexer | [Census and proof](replays/masked-keys/README.md) |
| Single-budget connected cubic cutoff iff P = NP | [Single-budget cubic cutoff](proofs/single-budget-cubic-cutoff.md) |
| Polynomial–Hadamard collision obstructions & reduction laws | [Polynomial–Hadamard obstructions and frontier](proofs/polynomial-hadamard-obstructions-and-frontier.md) |
| Product-masked disperser barrier & $\mathrm{AGL}(n,2)$ pincer for $4n-10d$ | [Minimum-circuit $4n$ analysis](proofs/minimal-circuit-4n-analysis.md) |

The [verification ledger](../docs/monograph/verification.md) states, claim by claim, which parts are Lean theorems, which are written proofs and which are finite checks.

## Hashes and provenance

The statements, tables, diagrams and citations of the sixteen reports come from the original authoring text and layout data. [Edition inventory and source hashes](reports/index.json)

The replay catalog records each filename and SHA-256 digest. For archive-derived groups it also records the original ZIP's hash and the original paths and digests of guides and manifests changed for this Markdown edition. The program inputs and finite witness data retain their native formats. The report manifest covers all sixteen Markdown research reports. The embedded-source manifest covers the 76 files cited by the first eight parts of the monograph. [Replay catalog](replays/index.json) · [Report hashes](reports/SHA256SUMS) · [Embedded-source hashes](embedded-sources.sha256)

## Reproduction

Run the following at repository root. The first command checks the monograph pages and the manifests. The next two show the connected graph and the independent 52-gate example. The LRAT command reconstructs each DIMACS formula and checks the corresponding certificate with the pinned Lean standard library. [LRAT families, provenance and action counts](lrat/README.md)

~~~sh
python scripts/check_monograph.py
python -B research/replays/connected-edge-grids/check_connected.py
python -B research/replays/mobius-ladder/verify.py
python -B research/lrat/replay.py
~~~

Run `python scripts/check_monograph.py --run-replays` to execute the portable suites together. The runner verifies the source hashes and uses a temporary directory per suite.

The [degree-32 isolation check](replays/signed-isolation/check_signed_isolation.py) verifies coefficient selection in two polynomial bases using binary matrices and field arithmetic. The [output](replays/signed-isolation/checked-degree32.md) gives the exact number of eligible codes in each basis.

Each archive-derived runner should be invoked in its own directory, for example with `python -B verify.py` in `research/replays/masked-keys`. The following longer replays rebuild the native multiplexer census, independently verify the endpoint lower bound or enumerate all first-order field shifts. They use a C# compiler on Windows or the runtimes specified in the respective READMEs. The endpoint checker accepts explicit compiler and runner paths. [Cofactor requirements](replays/masked-keys/README.md) · [Endpoint instructions](replays/graph-cutoffs/README.md) · [Field-shift instructions](replays/hard-restrictions/first-order-signed-rigidity.md)

~~~sh
python -B research/replays/masked-keys/verify_native.py
python -B research/replays/graph-cutoffs/endpoint-exact/run_both.py
python -B research/replays/hard-restrictions/replay_first_order.py --native
~~~
