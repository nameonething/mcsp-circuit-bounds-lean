# Affine completions and the record writer

 Extract the archive and run python replay.py from its root using Python 3.10 or later. The replay uses only the standard library, no network and no external solver. It writes its results to the terminal. Each subdirectory can also be checked independently.

affine/affine_writer.py provides minimum_affine_decoder, interpolate, write_instance and transitive_on_fiber. Integer masks index binary vectors from bit zero. Address x has row index x. The writer uses separate training and validation examples and accepts an exact Fraction as its error cutoff. The executable examples check acceptance, rejection and orbit tests.

affine/check_measurements.py compares the mathematical formulas with direct enumerations of affine cosets, ordinary three-input gate counts, party costs, hypergraphs and matching instances. Read the complete [Markdown report](../../reports/Affine-decoder-costs-and-one-table-MCSP.md) for the arguments.

original-writer/original-writer.md proves the trace labeling and the sharp near-threshold and residue tests for the original polynomial-Hadamard graph writer. Its program builds and checks the graphs and the field identity.

record-selection/record-selection.md gives the complete expander parameters, rounding proof, source encodings and low-degree hitting condition. The local checker imports check_planar.py. edge-placements.md proves the separate fixed-program product estimate and specifies two further proposed questions.

The one-gate NP-completeness result uses a matrix describing an affine partial table. The decoder-selection, single-query and SAT consequences use the assumptions explicitly stated in their respective theorems. The general deterministic many-one hardness of ordinary MCSP remains open.

SHA256SUMS lists the SHA-256 digests of all other archive entries.
