# McspLean

[![Lean 4 Build & Axiom Audit](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](./lean-toolchain)
[![Dependencies](https://img.shields.io/badge/dependencies-zero%20(no%20Mathlib)-brightgreen)](./lakefile.toml)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey)](./LICENSE)

**Zero-Dependency Lean 4 Formalization of Unrestricted $B_2$ Circuit Lower Bounds (`2n` to `3.05n`) and Unconditional Barriers for Explicit Total MCSP**

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](./lean-toolchain))
- **External Dependencies:** **None** (zero Mathlib, zero external Lake packages)
- **Scale:** 19 modules · 38,466 lines · 1,017 theorems (782 public, 235 private)
- **Trust Base:** Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, and zero compiler warnings. Every headline theorem depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (or zero axioms for constructive proofs).

---

## Overview

`McspLean` formalizes unrestricted single-output fan-in-2 Boolean circuits over the **full binary basis $B_2$** (all 16 binary operations `Op2`, free constants, free input/output negations, unbounded fan-out) together with two interconnected bodies of theorems:

1. **Unrestricted $B_2$ Circuit Lower Bounds (`2n` $\to$ `2.5n` $\to$ `3n` $\to$ `3.05n`)** via gate elimination, affine/quadratic variety dispersion, Reed–Muller rank certificates, and finite-field Fourier analysis.
2. **Unconditional Barriers & Complexity Results on Explicit Total $B_2$-MCSP (Levin's Question):** exact circuit enumeration, Shannon exponential lower bounds, a verified exact MCSP decider, local-reduction impossibility via PPZ coding, uniform-parameter Karp dichotomies, and non-local degree/rank/set-disjointness reduction barriers.

---

## Mathematical Scope & Honesty Boundaries

To keep the exact mathematical boundary completely transparent:

| Result | Formalized Status | Scope / Caveat |
|---|---|---|
| **$3.05n$ (`61/20 n`) lower bound for quadratic dispersers** (`theorem_quad_disperser_305n_sizeGe`) | **Unconditionally proved** | Applies to any `QuadDisperser K s f` with $102n + 50 \le 50K$ and $4s \le 2^t$, giving $C_{B_2}(f) \ge \lceil (61n - 102t)/20 \rceil$ (Golovnev–Kulikov ITCS 2016 paradigm). Constructing an **explicit** polynomial-time family of quadratic dispersers at these parameters remains open. |
| **Existential $3.05n - O(\log n)$ hardness & Hamming-ball robustness** (`quad_disperser_exists`, `exists_305n_hard_via_quad_disperser`, `quad_extractor_hamming_ball_305n`) | **Unconditionally proved** | Exact finite counting proves existence of quadratic dispersers for $K(n^2+n+1)+1 < s \le 2^n$; every function within Hamming distance $< b$ of a balanced `QuadExtractor K s b h` inherits the $3.05n$ bound. |
| **$3n - 4d + 1$ & $3n - 2d - 1$ lower bounds for affine / period-free dispersers** (`theorem_affine_disperser_3n_sizeGe`, `theorem_periodFree_disperser_3n_minus_2d_sizeGe`) | **Unconditionally proved** | Includes existential $3n - O(\log n)$ hardness (`affine_disperser_exists`) and a constructive symplectic sharpness proof that inner product $I_m$ satisfies `AffineDisperser (m + 1)` with size $\le 2m - 1$ (`innerProduct_affineDisperser`, `innerProduct_sizeLe`). |
| **$2n + \lfloor n/2 \rfloor - 7$ inverse-trace bound & concrete $`C_{B_2}(\mathrm{Tr}_{\mathbb{F}_{2^{18}}}(x^{-1})) \ge 38`$** (`theorem_v17_invTrace_lower_bound`, `invTrace_18_sizeGe_38`) | **Proved modulo explicit `Prop` hypothesis** | `InvTraceBound.lean` packages the Bombieri exponential-sum bound on Kloosterman/trace sums over $`\mathbb{F}_{2^n}`$ as an explicit `Prop` hypothesis (no global `axiom`); the field $`\mathbb{F}_{2^{18}}`$, balance, and sharpness (`invTrace_18_fails_R9`) are verified directly in `GF2_18.lean`. |
| **Demenkov–Kulikov $2n + t - 2$ & sharp finite $R_0$ boundary** (`theorem_I_v8A`, `no_R0_le_five`, `witness7_sizeGe_12`) | **Unconditionally proved** | Full affine $R_0$ is empty for $n \le 5$, forcing $t + 6 \le n$ (ceiling $3n - 8$), and realized at $n = 7$ by an explicit 128-bit kernel-verified witness (`witness7`, $C_{B_2} \ge 12$). |
| **Barriers to $\mathsf{NP}$-completeness of Explicit Total $B_2$-MCSP** (`local_reduction_3sat_impossible`, `uniform_karp_exact_dichotomy`, `decidable_3sat_implies_mcsp_karp_complete`, `theorem_4_fixed_count_degree_rank`, `theorem_v22_5_formula_dependent_bound`) | **Unconditionally proved** | Levin's Question (unrestricted poly-time $\mathsf{NP}$-completeness of Explicit Total $B_2$-MCSP) remains open; these theorems establish exact unconditional obstructions against local, low-degree, affine, and low-interaction reductions, plus the two-sided Karp dichotomy and $\mathsf{P}=\mathsf{NP}$ converse. |

---

## Module Architecture (19 Modules)

| Module | Lines | Theorems | Key Headline Results |
|---|---:|---:|---|
| [`McspLean/B2Circuit.lean`](./McspLean/B2Circuit.lean) | 642 | 17 | Full $B_2$ basis `Op2`, acyclic `Circuit n g`, `SizeLe` / `SizeGe`, gate deletion `elimGate`, `evalWire_elimGate`, `sum_fanout`. |
| [`McspLean/AndPadding.lean`](./McspLean/AndPadding.lean) | 406 | 11 | Exact AND-padding identity $C_{B_2}(f \wedge z) = C_{B_2}(f) + 1$ (`andPad_sizeLe`, `andPad_sizeGe`). |
| [`McspLean/AffineMaps.lean`](./McspLean/AffineMaps.lean) | 1,040 | 48 | Affine embeddings `AffineEmb`, hyperplane restriction, primary parity inlining, and $R_t(f)$. |
| [`McspLean/AffinePairTest.lean`](./McspLean/AffinePairTest.lean) | 1,130 | 29 | Coordinate-axis affine pair test & starting bound $C_{B_2}(f) \ge 2m - 2$ (`starting_bound`). |
| [`McspLean/AffineGateElim.lean`](./McspLean/AffineGateElim.lean) | 1,536 | 36 | Demenkov–Kulikov 3-gate affine elimination: $R_t(f) \implies C_{B_2}(f) \ge 2n + t - 2$ (`theorem_I_v8A`, `slope_two_necessity`). |
| [`McspLean/FiniteR0Impossibility.lean`](./McspLean/FiniteR0Impossibility.lean) | 1,036 | 23 | Unconditional emptiness of full affine $R_0$ on 4 and 5 variables (`no_four_input_R0`, `no_five_input_R0`). |
| [`McspLean/SharpR0Boundary.lean`](./McspLean/SharpR0Boundary.lean) | 615 | 26 | Complete $n \le 5$ impossibility (`no_R0_le_five`), ceiling $t + 6 \le n$ (`R_t_requires_six_remaining`), and kernel-verified 7-input witness (`witness7_R0`, `witness7_sizeGe_12`). |
| [`McspLean/GF2Field.lean`](./McspLean/GF2Field.lean) | 862 | 55 | Finite field $`\mathbb{F}_{2^n}`$ axioms, trace duality, exact balance, and affine-flat Fourier inversion (`flat_sum_eq_annihilator_sum`). |
| [`McspLean/GF2_18.lean`](./McspLean/GF2_18.lean) | 1,306 | 75 | Explicit polynomial-basis $`\mathbb{F}_{2^{18}} = \mathbb{F}_2[X]/(X^{18}+X^5+X^2+X+1)`$, Frobenius trace (`gf2_18_frobTrace`), balance (`invTrace_18_balanced`), and subfield obstruction (`invTrace_18_fails_R9`). |
| [`McspLean/InvTraceBound.lean`](./McspLean/InvTraceBound.lean) | 625 | 18 | Inverse-trace $B_2$ lower bound $`C_{B_2}(\mathrm{Tr}(x^{-1})) \ge 2n + \lfloor n/2 \rfloor - 7`$ (`theorem_v17_invTrace_lower_bound`, `invTrace_18_sizeGe_38`) parameterized by an explicit Bombieri `Prop`. |
| [`McspLean/CircuitCounting.lean`](./McspLean/CircuitCounting.lean) | 556 | 36 | Computable enumeration of all $B_2$ circuits, `circuitCountBound`, Shannon exponential lower bound (`shannon_exponential_lb`), and verified exact decider `decideMCSP` (`decideMCSP_eq_true_iff`). |
| [`McspLean/LevinHardness.lean`](./McspLean/LevinHardness.lean) | 866 | 24 | Hamming-Lipschitz bound (`circuit_lipschitz_gap`), size-1 UNSAT clause-table refutation (`clause_table_soundness_refuted`), one-clause sensitivity (`constant_gap_one_clause_sensitivity`), and explicit lower-bound forcing. |
| [`McspLean/LocalReductionBarrier.lean`](./McspLean/LocalReductionBarrier.lean) | 1,942 | 48 | Self-contained PPZ satisfiability coding lemma and unconditional impossibility of $d$-local exact 3-SAT reductions to Total $B_2$-MCSP whenever $L + d + d(2q+4)U < n$ (`local_reduction_3sat_impossible`). |
| [`McspLean/KarpDichotomy.lean`](./McspLean/KarpDichotomy.lean) | 468 | 13 | Exact two-sided uniform-parameter Karp dichotomy (`uniform_karp_exact_dichotomy`) and $\mathsf{P}=\mathsf{NP}$ converse (`decidable_3sat_implies_mcsp_karp_complete`). |
| [`McspLean/NonLocalDegreeBarrier.lean`](./McspLean/NonLocalDegreeBarrier.lean) | 2,061 | 96 | Unconditional algebraic degree/rank obstructions and affine-encoding circuit-budget bounds for reductions reading the full clause mask (`theorem_4_mcsp_degree_rank`, `theorem_4_fixed_count_degree_rank`, `theorem_4_fixed_count_affine_circuit_count`). |
| [`McspLean/DisjointnessBarrier.lean`](./McspLean/DisjointnessBarrier.lean) | 2,304 | 52 | Fixed-count 3-SAT embedding of $\Theta(v^3)$-coordinate set disjointness yielding rank/degree/formula-dependent tradeoffs (`theorem_v22_4_uniform_rank`, `theorem_v22_5_separated_linear_log`, `theorem_v22_5_formula_dependent_bound`). |
| [`McspLean/ParamSpaceElim.lean`](./McspLean/ParamSpaceElim.lean) | 2,332 | 54 | Parameter-space gate elimination: $C_{B_2}(f) \ge 3n - 4d + 1$ for affine dispersers (`theorem_affine_disperser_3n_sizeGe`), $3n - 2d - 1$ for period-free dispersers, existential proof (`affine_disperser_exists`), and symplectic inner-product sharpness (`innerProduct_affineDisperser`). |
| [`McspLean/GroupedRMRank.lean`](./McspLean/GroupedRMRank.lean) | 2,783 | 54 | Reed–Muller full-rank certificates, soundness of grouped-square RM tests for $R_t$ (`groupedRMRank_implies_Rt`, `groupedRMRank_implies_sizeGe`), and binary Griesmer blocking bound (`theorem_v18_griesmer_blocking`, `no_R3_le_ten`). |
| [`McspLean/WeightedQuadElim.lean`](./McspLean/WeightedQuadElim.lean) | 15,956 | 302 | Weighted quadratic-variety gate elimination: 8 kernel-`decide` integer Kraft certificates, `minimalSC_goodBranch`, `weighted_quad_elim_bound`, `3.05n` lower bound (`theorem_quad_disperser_305n`, `_log`, `_sizeGe`), finite counting existence (`quad_disperser_exists`, `exists_305n_hard_via_quad_disperser`), and Hamming-ball robustness (`quad_extractor_hamming_ball_305n`). |

---

## Quickstart & Independent Verification

### Prerequisites
- [elan](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain `leanprover/lean4:v4.36.0` from [`lean-toolchain`](./lean-toolchain))
- Python 3 (only needed for the optional automated audit script)

### Build & Audit

```bash
# 1. Build all 19 modules from scratch (zero external dependencies)
lake build

# 2. Print exact kernel axiom dependencies for all 57 headline theorems
lake env lean scripts/AuditAxioms.lean

# 3. Run the automated comment-stripped static scan + axiom check
python3 scripts/check_trust_base.py --check-axioms
```

---

## Repository Structure

```text
mcsp-circuit-bounds-lean/
├── .github/workflows/ci.yml   # GitHub Actions: full build, zero-warning check, axiom & token audit
├── McspLean.lean              # Root library entrypoint re-exporting all 19 modules
├── McspLean/                  # 19 zero-dependency Lean 4 modules (38,466 lines)
├── scripts/
│   ├── AuditAxioms.lean       # #print axioms audit over 57 headline theorems across all 19 modules
│   └── check_trust_base.py    # Comment-stripped forbidden-token scan + automated axiom verification
├── docs/                      # Archived Version 17 research notes (historical 11-module milestone)
├── lakefile.toml              # Lake package manifest (zero dependencies)
├── lake-manifest.json
├── lean-toolchain             # Pinned Lean 4.36.0 toolchain
├── LICENSE                    # Apache License 2.0
└── README.md
```

---

## License

Licensed under the [Apache License, Version 2.0](./LICENSE).
