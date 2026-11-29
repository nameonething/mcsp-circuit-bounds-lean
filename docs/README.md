# Research documentation

The current master records the ordinary circuit model, the all-budgets graph theorems, and the remaining single-budget and general hardness questions.

- [Read the current chapters](monograph/README.md) or [browse the embedded sources](monograph/README.md#embedded-sources-and-certificates). GitHub offers the [complete master file](Levin-MCSP-Master-Monograph.md) through **Raw**.
- [Compare Lean theorems, written arguments, finite evidence and open problems](monograph/verification.md).
- [Open the research reports and replays](../research/README.md).

## Historical Version 17 notes

The documents in this directory preserve the earlier **Version 17** research notes and roadmap corresponding to the original 11-module milestone of `McspLean` (`10,237` lines):

- [`LEVIN_MCSP_RESEARCH.md`](./LEVIN_MCSP_RESEARCH.md) — Self-contained monograph on Levin's Question, local-reduction impossibility via PPZ coding, uniform-parameter Karp dichotomies, and the sharp finite $`R_0`$ boundary.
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

3. **Theorem 6.7C / Theorem 4.3 (the "$`\mathsf{P} = \mathsf{NP}`$ converse").** The Lean theorem `decidable_3sat_implies_mcsp_karp_complete` takes an *arbitrary* function deciding 3-SAT and returns a constant-parameter reduction. Since `UniformParamKarpReduction` has no efficiency field, such a reduction exists classically with no assumption at all (`uniformParamKarpReduction_exists`). The statement therefore has no complexity content. That $\mathsf{P} = \mathsf{NP}$ would make MCSP $`\mathsf{NP}`$-complete under polynomial-time reductions is a standard informal remark; Lean does not verify it.

4. **Theorem 6.7B (the two-sided Karp dichotomy).** Lean proves a lower bound on the image of a fixed unsatisfiable formula when $s\ge T$, and a count and hash-collision bound when $s\lt T$. For a polynomial-time uniform-parameter reduction, the separately proved compression argument and $\mathsf{coNP}\not\subseteq\mathsf{NP/poly}$ give infinitely many hard parameter pairs. Encoding the two source parameters and a truth-table address gives one language in $\mathsf E$ requiring at least $2^{\delta\ell}$ gates at infinitely many lengths $\ell$, for some $\delta\gt 0$. This establishes $\mathsf E\not\subseteq\mathrm{SIZE}(2^{\delta'\ell})$ for some $\delta'\gt 0$. [Quantifiers, encoding and hash cost](v17/Parts_IV_to_V_Levin_Barriers_and_Appendix.md) · [Dell and van Melkebeek, Theorem 1](https://pages.cs.wisc.edu/~dieter/Papers/sparsification-jacm.pdf)

5. **Theorem 6.6C (local-reduction impossibility).** The Lean theorem `local_reduction_3sat_impossible` uses a fixed set of at most $d$ clauses for each table bit, a fixed budget support of size $L$, and a bound $U$ on the circuit size of one specified unsatisfiable image. Under its arity and count hypotheses it excludes $L+d+d(2q+4)U\lt n$. Per-bit adaptive running time and polynomial-time uniformity alone do not give these fixed supports and this $U$. Murray and Williams prove a separate time-local result in their reduction model. [Lean theorem](../McspLean/LocalReductionBarrier.lean) · [Murray and Williams, Theorem 1.3](https://www.theoryofcomputing.org/articles/v013a004/v013a004.pdf)

6. **The six-input function `0xa714e2e24dd48822`.** Lean verifies weight 27, parity deficit 12 among 1,953 unordered direction pairs, and odd-weight deficit zero. The table gives an upper bound of 12 on the minimum parity deficit. The minimum and the existence of a six-input $`R_0`$ function remain open. The hypothesis of `seven_remaining_of_no_six` is the exclusion of all such functions. [Witness and conditional implication](../McspLean/FiniteWitness.lean)

7. **Novelty and emphasis.** Phrases such as "breakthrough", "world-first" or "unconditionally resolves" are the notes' own emphasis at the time of writing. They are not claims that the Lean development or an independent review supports.
