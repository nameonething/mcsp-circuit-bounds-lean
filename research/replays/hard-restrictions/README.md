# Hard restrictions for ordinary MCSP

This archive accompanies the 17-page research supplement. The new ordinary-reduction theorems are conditional, the grammar and graph-table obstructions are unconditional, and the cover algorithms have explicit promises on the hidden function. The fixed edge-incidence theorem verifies the argument supplied from a side conversation and extends its interval proof to some budget-dependent numberings.

The source was the supplied *Levin–MCSP Master Monograph*, SHA-256 `63a81f0f924c95331462697eb29ea97c01134e8e8424246a9b4f942079c295f3`. Chapter 6 and §5.8 concern original hard NO outputs. Section 4.3 supplies the affine-mask subspace and leading-degree facts for the polynomial–Hadamard graph writer. The exact read-once support case and fixed gate surplus were already treated in earlier project supplements. The present cover theorems allow arbitrary gate count under different structural hypotheses.

## Proofs

- [Hard-NO generator](hard-no-generators.md), [restriction-tree multiplicity and listing](restriction-frontier.md), and [one sequence for every fixed reduction](universal-sequence.md). The public permutation at two lengths supplies the hard bit and the search generator. A linear-size forward constructor is needed for the linear rate in the exact variable count. The report and notes distinguish the full tree from a solver's pruned traversal.
- [Grammar and substring-equality separation](grammar-overlap.md). The hard positive prefix is selected by a counting argument. The proof separates the full language. Its application to an anchor-restricted hardness image is open.
- [Pascal support bound](pascal-rigidity.md) and [complete signed-coordinate rigidity at sixteen vertices](first-order-signed-rigidity.md). The finite result covers every allowed degree-seven field basis and preserves the distinction between orbit inequivalence and unequal minimum gate counts.
- [Low-layer symmetric recovery](symmetric-recovery.md) and [bounded-alternation recovery](alternating-recovery.md). These are algorithms on the forward evaluator and the original graph.
- [Edge-numbered writer and budget-dependent extension](edge-numbered-writer.md) and [independent verification of the base argument](independent-proof.md). The result concerns the stated two-tag writer on edge-numbered triangle-free graphs of maximum degree three, including disjoint unions.

## Reproducing the checks

Run `python -B run_checks.py` in the extracted directory using Python 3.10 or later. It uses the standard library and verifies the included file hashes before executing the checks. The deterministic output is recorded in `verification.md`. The binary test graphs, toy permutations and simulated cutoffs illustrate or check the stated finite steps. They do not assume an efficient SAT-to-MCSP reduction or cryptographic security of a toy permutation.

The signed-rigidity replay also has an independent native pass. Run `python -B replay_first_order.py --native` to compile `SearchShifts.cs` in a new temporary directory and reproduce every row of `all-shifts.csv`. Use a .NET Framework compiler on Windows, or Mono with `mcs` on other platforms. `Search16.cs` supplies a separate unit-shift implementation. No compiled binaries are included.

The main finite checks cover the public CNF spelling, exact interval comparisons, small stretch hybrids, grammar factors, the coefficient Pascal transform, graph suffix completions, finite-field derivatives, forward-only cover recovery, guarded SAT-to-cover instances and the two cutoff grids. Plain Python and native verification were both run from a fresh extraction. `SHA256SUMS.txt` covers the mathematical notes, sources, census and default transcript. The pre-existing external papers are linked from the notes.
