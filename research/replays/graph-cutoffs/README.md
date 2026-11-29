# Graph access, circuit sizes and hidden covers

Read [the ordinary-circuit report](graph-access.md) for the square-root cutoff, sparse polynomial compilation, exact endpoint minimum and conditional hard-negative generator. Read [the cover-recovery report](nonlinear-addresses.md) for the nonlinear and additive theorems. The [research questions](research-questions.md) give three concrete follow-ups and the obstruction each would need to overcome.

## Reproduce the checks

Extract the full archive and run `python -B run_checks.py` from its top directory. Python 3.10 or later and the standard library suffice. The runner executes eleven programs. The 1,539-cycle example uses the very same graph, order and address evaluator in both algorithms. The two subgroup programs also replay the mathematical ingredients reused from the preceding continuation. The stored [run transcript](verification.md) omits variable timing data. The list in `SHA256SUMS.txt` covers every archived payload other than the manifest itself.

The gate-count proof has an optional second implementation. From `endpoint-exact`, run `python -B run_both.py` on Windows with the .NET Framework C# compiler. Elsewhere the same runner accepts `--csc` and `--runner`. It compiles source into a temporary directory, checks the unrestricted ten-gate search and validates the eleven-gate witness on the full truth table. The archive contains the original independent [dual-verifier log](endpoint-exact/verified.md). No precompiled program is required.

## Proofs and provenance

- [Odd-prism family and deterministic and randomized probe arguments](ordinary-forward/adjacency-probe-cutoffs.md). The opposite one-sided consequence and the sparse compiler proof are in the main ordinary-circuit report.
- [Endpoint-index finite certification](endpoint-exact/endpoint-exact.md) and [the preceding interval](bilinear-next/index-table-proof.md).
- [Static dictionary obstruction](nonlinear-phase2/static-sampling-obstruction.md) and [adaptive transcript lemma](nonlinear-phase2/adaptive-query-barrier.md).
- [Two-coordinate prime-field theorem](nonlinear-phase2/sparse-prime-exact.md), [subgroup search](nonlinear-next/nonbinary-signed-spans.md) and [aperiodic exception bound](nonlinear-next/aperiodic-stabilizer-followup.md). The dense repeated-column theorem is in the cover-recovery report.
- [Universal Fourier dictionary and common linear-map compiler](nonlinear-phase2/physical-parities.md). The [earlier structured completions](directions/wide-structured.md) include the prior bounded-parity-width and monotone cases.
- The normalized-to-disjunction conversion and its sharp exponent-order obstruction on connected double subdivisions are proved in [the cover report](nonlinear-addresses.md). The cubic examples have minimum supports and use exactly the minimum permissible number of gates.

The supplied master monograph is the source of the graph writer and cover budget. The finite programs certify the stated finite calculations. The asymptotic bounds use the proofs and the specific external mathematical results cited beside them.
