# Research documentation

The current master records the ordinary circuit model, the all-budgets graph theorems, and the remaining single-budget and general hardness questions.

- [Read the current chapters](monograph/README.md) or [open the complete master](Levin-MCSP-Master-Monograph.md).
- [Compare Lean theorems, written arguments, finite evidence and open problems](monograph/verification.md).
- [Open the research reports and replays](../research/README.md).

## Historical Version 17 notes

The documents in this directory preserve the earlier **Version 17** research notes and roadmap corresponding to the original 11-module milestone of `McspLean` (`10,237` lines):

- [`LEVIN_MCSP_RESEARCH.md`](./LEVIN_MCSP_RESEARCH.md) — Self-contained monograph on Levin's Question, local-reduction impossibility via PPZ coding, uniform-parameter Karp dichotomies, and the sharp finite $R_0$ boundary.
- [`MCSP_Compressed_Fourier_Dictionary_Lifting_Roadmap_v17_Master.md`](./MCSP_Compressed_Fourier_Dictionary_Lifting_Roadmap_v17_Master.md) — Version 17 master roadmap overview, canonical benchmarks, Master Result Ledger (`#1–#57`), and global landscape diagram, with full proofs split into chapter files under [`v17/`](./v17/) so every page renders cleanly within GitHub's MathJax budget:
  - [`v17/Part_Ia_Algorithmic_and_Affine_Bounds.md`](./v17/Part_Ia_Algorithmic_and_Affine_Bounds.md) (§3.1–§3.6)
  - [`v17/Part_Ib_Shannon_SharpR0_and_Counting.md`](./v17/Part_Ib_Shannon_SharpR0_and_Counting.md) (§3.7–§3.9)
  - [`v17/Parts_II_to_III_Lifting_and_Embeddings.md`](./v17/Parts_II_to_III_Lifting_and_Embeddings.md) (§4–§5)
  - [`v17/Parts_IV_to_V_Levin_Barriers_and_Appendix.md`](./v17/Parts_IV_to_V_Levin_Barriers_and_Appendix.md) (§6–§7 & Appendix A)

For the **subsequent 27-module circuit-library milestone** (`40,884` lines, `1,135` theorems — adding finite fields $`\mathbb{F}_{2^n}`$ / $`\mathbb{F}_{2^{18}}`$, inverse-trace $2.5n$ & single-spectrum reciprocal reductions, the unconditional 18-bit 38-gate bound and its codimension-7 pair-test obstruction, non-local degree/rank and set-disjointness MCSP barriers, parameter-space $3n$ bounds, grouped Reed–Muller rank & Griesmer blocking, weighted quadratic-variety **`3.05n` (`61/20 n`)** lower bounds & Kraft ceiling, partial multi-output MCSP, 6-input deficit checks, and certified Ascon S-box multiplicative complexity), see the root [`README.md`](../README.md).

## Scope & Errata

The following qualifications apply to the archived Version 17 notes. The current verification ledger covers both Lean libraries and links later results to their proofs. [Current verification ledger](monograph/verification.md)

1. **What is machine-checked.** For Version 17, the named Lean declaration gives the exact hypotheses and conclusion checked by the kernel. Most of the Master Result Ledger `#1–#57`, the synthesis, smoothed-analysis, lifting and embedding results of Parts I–III, and the hardness-transfer results of Part IV are manuscript claims. Consequences stated in prose have the verification status specified for each claim. [Core Lean sources](../McspLean/) · [Scope of the original circuit proofs](../README.md)

2. **No complexity classes are formalized.** The Lean library has no notion of polynomial time, of $\mathsf{P}$, $\mathsf{NP}$, $\mathsf{coNP}$, $\mathsf{NP/poly}$ or $\mathsf{E}$, or of uniformity. Every sentence in these notes that mentions one of them is an informal interpretation, including where the surrounding theorem is marked "LEAN 4 VERIFIED".

3. **Theorem 6.7C / Theorem 4.3 (the "$\mathsf{P} = \mathsf{NP}$ converse").** The Lean theorem `decidable_3sat_implies_mcsp_karp_complete` takes an *arbitrary* function deciding 3-SAT and returns a constant-parameter reduction. Since `UniformParamKarpReduction` has no efficiency field, such a reduction exists classically with no assumption at all (`uniformParamKarpReduction_exists`). The statement therefore has no complexity content. That $\mathsf{P} = \mathsf{NP}$ would make MCSP $\mathsf{NP}$-complete under polynomial-time reductions is a standard informal remark; Lean does not verify it.

4. **Theorem 6.7B (the two-sided Karp dichotomy).** Case A is a direct unfolding of soundness on one unsatisfiable formula. The substantive verified content is Case B's counting and linear-hashing bound. The reading "Karp $\mathsf{NP}$-completeness forces explicit circuit lower bounds or collapses $\mathsf{coNP} \subseteq \mathsf{NP/poly}$", and the derived $\mathsf{E} \not\subseteq \mathrm{i.o.SIZE}$ consequence, rely on Dell–van Melkebeek and are not formalized.

5. **Theorem 6.6C (local-reduction impossibility).** The Lean theorem `local_reduction_3sat_impossible` assumes a bound $U$ on the circuit size of the image of one fixed unsatisfiable formula and excludes exactly the regime $L + d + d(2q+4)U < n$. Statements here that it rules out "all" $\mathrm{NC}^0$ or $O(n^{1/2 - \varepsilon})$-time local reductions additionally use the Murray–Williams observation that such reductions force a small $U$; that step is not formalized.

6. **The six-input function `0xa714e2e24dd48822`.** Lean verifies only that its parity deficit is `12 / 1,953` and its odd-weight deficit is `0`. That `12` is the minimum over all six-input functions, and hence that no six-input function satisfies $R_0$, is an external search result. It appears in Lean only as a hypothesis (`seven_remaining_of_no_six`).

7. **Novelty and emphasis.** Phrases such as "breakthrough", "world-first" or "unconditionally resolves" are the notes' own emphasis at the time of writing. They are not claims that the Lean development or an independent review supports.
