# Exact synthesis of the eight-data multiplexer

Run from this directory with Python 3.10 or later and assertions enabled. The default `verify.py` command requires NumPy 2.0 or later for its three-gate equation scan. The other Python programs use the standard library.

```sh
python -B verify.py
```

The command runs both affine circuit compilers and checks their generated gates, then checks Fourier and hash moments, local ranks, adaptive parity trees, interactive challenges, static fingerprints, graph reconstruction identities, tensor and quadratic source lemmas, dependent-AND certificates and the full three-gate local equation census. It also verifies the restored-wire obstruction against every entry in the supplied 32,400-byte multiplexer catalogue, runs its positive control and checks explicit tight five- and six-free circuits. If NumPy is unavailable the other checkers can be run individually.

To rebuild the multiplexer proof from gate lists, including prerequisites:

```sh
python -B multiplexer/verify_exact.py
```

This longer calculation needs Microsoft's .NET Framework csc on Windows or mcs and mono on Unix. Each stage uses a temporary directory and compares its counts with the expected census. The final stage compares the regenerated 27-byte records byte for byte with multiplexer/cofactors.bin. The separate Windows and Mono compiler paths are included. The delivered build was run with .NET Framework on Windows.

The optional command below excludes zero and one paired-reader cases for a hypothetical 18-gate seven-free cofactor. This stage left 18 or 19 gates possible. The later proof gives exactly 19 gates for each of the sixteen ways to fix one datum. [One-fixed-datum proof](../../reports/Exact-size-with-one-multiplexer-datum-fixed.md#section-1)

```sh
python -B multiplexer/verify_seven_partial.py
```

```sh
python -B multiplexer/mux-restore-singletons.py multiplexer/cofactors.bin
```

This short standalone command needs only Python. It performs the independent 512-row restoration check. The catalogue's SHA-256 is 788f16d775fa3e5e8e3b03d4a18568245da79674acf3af4fe38fe8b262c31764.

Proofs and conventions

parities/affine-specifications.md gives the linear right inverse, circuit count, table-specific certificates and one-field-point fingerprint. parities/deterministic-dense.md and deterministic_dense_packing.py give the deterministic compression used for polynomial compilation at dense ranks. In parities/dense_compiler.py, prepare(n, rows) constructs the right inverse. Pass the resulting object's gate_list method a sequence of syndrome bits to obtain a Circuit and an output wire. Each integer in rows encodes one mask with bit x selecting the truth-table entry at binary address x. The independent check_dense_gates.py evaluates every gate one input address at a time. parities/random-parities.md gives the randomized nonadaptive lower bound. parities/adaptive-parities.md proves the matching lower bound for fully adaptive randomized queries with two-sided error. parities/interactive-parities.md gives the optimal two-parity interactive proof for ordinary hard tables. parities/static-parities.md determines the proof length at fixed query count and its corresponding fingerprint error. parities/parity_completion.py constructs a completion; parities/parity_gates.py emits a signed binary gate list. The small checkers exercise exact identities, independently of asymptotic limits.

encoders/wide-nonlinear.md proves the unrestricted randomized extraction theorem. encoders/wide-structured.md gives deterministic extraction for the stated structured classes. quadratic_sets/ contains the full tensor proof, the degree-two refinement and the dependent-product certificates.

multiplexer/mux-exact-proof.md is the main finite proof. Read mux-twenty-proof.md, mux-seven-free-proof.md and mux-six-free-proof.md in the same folder for earlier branches of the proof. The scripts generate the five-input leaf census and all required absorbing profiles locally. Only AND/OR gates with signed edges count for the multiplexer theorem. The parity specification results use the full binary Boolean basis.
