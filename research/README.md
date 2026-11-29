# Research reports and executable evidence

The master cites the proofs and programs by result. All commands below run from a repository checkout. Python 3.10 or later suffices for the standard-library runs. The exact-multiplexer replay also uses NumPy for its three-gate equation scan. Run Python with assertions enabled. [Master monograph](../docs/Levin-MCSP-Master-Monograph.md) · [Verification ledger](../docs/monograph/verification.md)

## Reports and replays

The sixteen Markdown editions contain 231 numbered source sections. Their statements, tables, diagrams and citations come from the original authoring text and layout data. The 6,561-case report includes its eight-section appendix on the one-fixed-datum proof. Part 10 of the master includes the full text of every report. [Complete supplements](../docs/Levin-MCSP-Master-Monograph.md#supplements) · [Edition inventory and source hashes](reports/index.json)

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

The replay catalog records each filename and SHA-256 digest. For archive-derived groups it also records the original ZIP's hash and the original paths and digests of guides and manifests changed for this Markdown edition. The program inputs and finite witness data retain their native formats. The report manifest covers all sixteen Markdown research reports. The embedded-source manifest covers the 76 files in the first eight parts of the master. [Replay catalog](replays/index.json) · [Report hashes](reports/SHA256SUMS) · [Embedded-source hashes](embedded-sources.sha256)

## Reproduction

Run the following at repository root. The first command checks the manuscript, chapter edition and manifests. The next two show the connected graph and the independent 52-gate example. The LRAT command reconstructs each DIMACS formula and checks the corresponding certificate with the pinned Lean standard library. [LRAT families, provenance and action counts](lrat/README.md)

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
