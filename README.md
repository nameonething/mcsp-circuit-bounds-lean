# McspLean

[![Lean 4 Build & Axiom Audit](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](./lean-toolchain)
[![Dependencies](https://img.shields.io/badge/dependencies-zero%20(no%20Mathlib)-brightgreen)](./lakefile.toml)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey)](./LICENSE)

**Zero-Dependency Lean 4 Formalization of Unrestricted $B_2$ Circuit Lower Bounds (`2n` to `3.05n`), Certified Multiplicative Complexity, and Unconditional Barriers for Explicit Total & Partial MCSP**

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](./lean-toolchain))
- **External Dependencies:** **None** (zero Mathlib, zero external Lake packages)
- **Scale:** 27 modules · 40,552 lines · 1,120 theorems (845 public, 275 private)
- **Trust Base:** Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, and zero compiler warnings. All 84 audited headline theorems depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (or zero axioms for constructive proofs).

---

## Overview

`McspLean` formalizes unrestricted single-output and shared-DAG multi-output fan-in-2 Boolean circuits over the **full binary basis $B_2$** (all 16 binary operations `Op2`, free constants, free input/output negations, unbounded fan-out) together with three interconnected bodies of theorems:

1. **Unrestricted $B_2$ Circuit Lower Bounds (`2n` $\to$ `2.5n` $\to$ `3n` $\to$ `3.05n`)** via affine gate elimination, single-spectrum finite-field reciprocal reductions, parameter-space elimination, Reed–Muller rank certificates, and weighted quadratic-variety gate elimination (plus the fixed-potential Kraft ceiling).
2. **Unconditional Barriers & Multi-Output / Partial Extensions for $B_2$-MCSP (Levin's Question):** exact circuit enumeration, Shannon exponential lower bounds, a verified exact MCSP decider, partial multi-output feasibility equivalence, local-reduction impossibility via PPZ coding, uniform-parameter Karp dichotomies, and non-local degree/rank/set-disjointness reduction barriers.
3. **Kernel-Certified Concrete Circuit & Finite-Boundary Benchmarks:** exact multiplicative complexity `5` for the NIST SP 800-232 5-bit Ascon S-box, the 18-input inverse-trace lower bound of 38 gates, the kernel-verified 7-input $R_0$ witness (`C ≥ 12`), and the kernel-checked weight-27 6-input parity-deficit minimizer (`0xa714e2e24dd48822`, deficit `12 / 1,953`).

---

## Mathematical Scope & Honesty Boundaries

To keep the exact mathematical boundary completely transparent:

| Result | Formalized Status | Scope / Caveat |
|---|---|---|
| **$3.05n$ (`61/20 n`) lower bound for quadratic dispersers & fixed-potential ceiling** (`theorem_quad_disperser_305n_sizeGe`, `Kraft.fixed_drops_cannot_reach_103`) | **Unconditionally proved** | Applies to any `QuadDisperser K s f` with $102n + 50 \le 50K$ and $4s \le 2^t$, giving $`C_{B_2}(f) \ge \lceil (61n - 102t)/20 \rceil`$ (Golovnev–Kulikov ITCS 2016 paradigm); `KraftLimit.lean` proves the symmetric `(102, 102)` drop caps retuned branch splits at $C < 103$. Constructing an **explicit** polynomial-time family of quadratic dispersers at these parameters remains open. |
| **Existential $3.05n - O(\log n)$ hardness & Hamming-ball robustness** (`quad_disperser_exists`, `exists_305n_hard_via_quad_disperser`, `quad_extractor_hamming_ball_305n`) | **Unconditionally proved** | Exact finite counting proves existence of quadratic dispersers for $K(n^2+n+1)+1 < s \le 2^n$; every function within Hamming distance $< b$ of a balanced `QuadExtractor K s b h` inherits the $3.05n$ bound. |
| **$3n - 4d + 1$ & $3n - 2d - 1$ lower bounds for affine / period-free dispersers** (`theorem_affine_disperser_3n_sizeGe`, `theorem_periodFree_disperser_3n_minus_2d_sizeGe`) | **Unconditionally proved** | Includes existential $3n - O(\log n)$ hardness (`affine_disperser_exists`) and a constructive symplectic sharpness proof that inner product $`I_m`$ satisfies `AffineDisperser (m + 1)` with size $\le 2m - 1$ (`innerProduct_affineDisperser`, `innerProduct_sizeLe`). |
| **18-bit inverse trace over the full binary basis** (`InverseTraceCertificate.invTrace_18_sizeGe_38`, `InverseTraceFlat.invTrace_18_fails_R7`) | **Unconditionally proved** | Its ordinary Walsh coefficients range from $-1020$ to $1024$, with both extrema attained. The single-spectrum theorem gives $R_4$ and a lower bound of 38 gates. On an explicit 11-dimensional flat, all 512 squares in two chosen directions miss XOR and XNOR, so $R_7$ fails. The exact pair-test threshold is one of $4,5,6$. |
| **Inverse-trace family bound $2n + \lfloor n/2 \rfloor - 7$** (`Reciprocal.theorem_v26_invTrace_kloosterman_bound`) | **Conditional on the ordinary Kloosterman bound** | For general $n \ge 10$, `ReciprocalShifts.lean` reduces the family result to a genus-one bound of $2\sqrt{2^n}+1$. Its parameterized single-spectrum theorem gives $`R_j`$ and $`C_{B_2} \ge 2n+j-2`$ whenever $16\cdot 2^j(B+2)<2^n+7B$ and its ordinary Walsh hypothesis holds. |
| **Demenkov–Kulikov $2n + t - 2$ & sharp finite $`R_0`$ boundary** (`theorem_I_v8A`, `no_R0_le_five`, `witness7_sizeGe_12`, `FiniteWitness.witness_parity_deficit`, `FiniteWitness.seven_remaining_of_no_six`) | **Unconditionally proved** *(6-input exclusion external)* | Full affine $`R_0`$ is proved empty for $n \le 5$ (forcing $t + 6 \le n$, ceiling $3n - 8$), Griesmer blocking gives $n - t \ge 8$ for $t \ge 2$, and $n = 7$ is realized by the kernel-verified 128-bit `witness7` ($`C_{B_2} \ge 12`$). `FiniteWitness.lean` kernel-verifies the weight-27 6-input minimizer `0xa714e2e24dd48822` (parity deficit `12`, odd deficit `0`) and lifts any 6-input exclusion to $t + 7 \le n$. |
| **NIST SP 800-232 Ascon 5-bit S-box multiplicative complexity = 5** (`Ascon.lower_bound`, `Ascon.five_gates`, `Ascon.upper_correct`) | **Unconditionally proved** | Exact nonlinear gate count (`5`) over unrestricted $B_2$ circuits with arbitrary XOR/affine gates free (attained by an explicit 16-gate circuit with 5 nonlinear gates, kernel-checked on all 32 inputs). |
| **Partial multi-output $B_2$-MCSP & barriers to $\mathsf{NP}$-completeness of Explicit Total $B_2$-MCSP** (`Partial.feasible_iff_completion`, `local_reduction_3sat_impossible`, `uniform_karp_exact_dichotomy`, `decidable_3sat_implies_mcsp_karp_complete`, `theorem_4_fixed_count_degree_rank`, `theorem_v22_5_formula_dependent_bound`) | **Unconditionally proved** | Levin's Question (unrestricted poly-time $\mathsf{NP}$-completeness of Explicit Total $B_2$-MCSP) remains open; these theorems establish exact unconditional obstructions against local, low-degree, affine (when paired with a sub-cubic budget bound), and low-interaction reductions, the two-sided Karp dichotomy, the $\mathsf{P}=\mathsf{NP}$ converse, and the shared-DAG partial multi-output feasibility model. |

---

## Module Architecture (27 Modules)

| Module | Lines | Theorems | Key Headline Results |
|---|---:|---:|---|
| [`McspLean/B2Circuit.lean`](./McspLean/B2Circuit.lean) | 642 | 17 | Full $B_2$ basis `Op2`, acyclic `Circuit n g`, `SizeLe` / `SizeGe`, gate deletion `elimGate`, `evalWire_elimGate`, `sum_fanout`. |
| [`McspLean/AndPadding.lean`](./McspLean/AndPadding.lean) | 406 | 11 | Exact AND-padding identity $`C_{B_2}(f \wedge z) = C_{B_2}(f) + 1`$ (`andPad_sizeLe`, `andPad_sizeGe`). |
| [`McspLean/AffineMaps.lean`](./McspLean/AffineMaps.lean) | 1,040 | 48 | Affine embeddings `AffineEmb`, hyperplane restriction, primary parity inlining, and $`R_t(f)`$. |
| [`McspLean/AffinePairTest.lean`](./McspLean/AffinePairTest.lean) | 1,130 | 29 | Coordinate-axis affine pair test & starting bound $`C_{B_2}(f) \ge 2m - 2`$ (`starting_bound`). |
| [`McspLean/AffineGateElim.lean`](./McspLean/AffineGateElim.lean) | 1,536 | 36 | Demenkov–Kulikov 3-gate affine elimination: $`R_t(f) \implies C_{B_2}(f) \ge 2n + t - 2`$ (`theorem_I_v8A`, `slope_two_necessity`). |
| [`McspLean/FiniteR0Impossibility.lean`](./McspLean/FiniteR0Impossibility.lean) | 1,036 | 23 | Unconditional emptiness of full affine $`R_0`$ on 4 and 5 variables (`no_four_input_R0`, `no_five_input_R0`). |
| [`McspLean/SharpR0Boundary.lean`](./McspLean/SharpR0Boundary.lean) | 615 | 26 | Complete $n \le 5$ impossibility (`no_R0_le_five`), ceiling $t + 6 \le n$ (`R_t_requires_six_remaining`), and kernel-verified 7-input witness (`witness7_R0`, `witness7_sizeGe_12`). |
| [`McspLean/FiniteWitness.lean`](./McspLean/FiniteWitness.lean) | 49 | 4 | Kernel-verified weight-27 6-input extremizer `0xa714e2e24dd48822` (`witness_parity_deficit = 12`, `witness_odd_deficit = 0`) and `seven_remaining_of_no_six` ($t + 7 \le n$). |
| [`McspLean/GF2Field.lean`](./McspLean/GF2Field.lean) | 862 | 55 | Finite field $`\mathbb{F}_{2^n}`$ axioms, trace duality, exact balance, and affine-flat Fourier inversion (`flat_sum_eq_annihilator_sum`). |
| [`McspLean/GF2_18.lean`](./McspLean/GF2_18.lean) | 1,306 | 75 | Explicit polynomial-basis $`\mathbb{F}_{2^{18}} = \mathbb{F}_2[X]/(X^{18}+X^5+X^2+X+1)`$, Frobenius trace (`gf2_18_frobTrace`), balance (`invTrace_18_balanced`), and subfield obstruction (`invTrace_18_fails_R9`). |
| [`McspLean/InvTraceBound.lean`](./McspLean/InvTraceBound.lean) | 625 | 18 | Inverse-trace $B_2$ lower bound $`C_{B_2}(\mathrm{Tr}(x^{-1})) \ge 2n + \lfloor n/2 \rfloor - 7`$ (`theorem_v17_invTrace_lower_bound`, `invTrace_18_sizeGe_38`) parameterized by an explicit Bombieri `Prop`. |
| [`McspLean/ReciprocalShifts.lean`](./McspLean/ReciprocalShifts.lean) | 1,010 | 31 | Reciprocal subspace identities (`T_add`, `T_kernel`, `two_all_points`, `four_off_poles`) and complete single-spectrum reduction (`single_spectrum_implies_Rt`, `single_spectrum_implies_sizeGe`, `invTrace_18_sizeGe_38_of_walsh`, `theorem_v26_invTrace_kloosterman_bound`). |
| [`McspLean/PackedWalsh.lean`](./McspLean/PackedWalsh.lean) | 350 | 22 | Bit-sliced Walsh transform and proof that each lane computes the ordinary field Walsh coefficient (`ordinary_walsh`). |
| [`McspLean/InverseTraceCertificate.lean`](./McspLean/InverseTraceCertificate.lean) | 204 | 14 | Field-verified inverse table, sharp signed Walsh extrema and unconditional 38-gate lower bound (`invTrace_18_sizeGe_38`). |
| [`McspLean/InverseTraceFlat.lean`](./McspLean/InverseTraceFlat.lean) | 90 | 5 | Explicit 11-dimensional chart with 512 squares missing XOR and XNOR in the first two directions (`no_parity_square`, `invTrace_18_fails_R7`). |
| [`McspLean/CircuitCounting.lean`](./McspLean/CircuitCounting.lean) | 556 | 36 | Computable enumeration of all $B_2$ circuits, `circuitCountBound`, Shannon exponential lower bound (`shannon_exponential_lb`), and verified exact decider `decideMCSP` (`decideMCSP_eq_true_iff`). |
| [`McspLean/LevinHardness.lean`](./McspLean/LevinHardness.lean) | 866 | 24 | Hamming-Lipschitz bound (`circuit_lipschitz_gap`), size-1 UNSAT clause-table refutation (`clause_table_soundness_refuted`), one-clause sensitivity (`constant_gap_one_clause_sensitivity`), and explicit lower-bound forcing. |
| [`McspLean/LocalReductionBarrier.lean`](./McspLean/LocalReductionBarrier.lean) | 1,942 | 48 | Self-contained PPZ satisfiability coding lemma and unconditional impossibility of $d$-local exact 3-SAT reductions to Total $B_2$-MCSP whenever $L + d + d(2q+4)U < n$ (`local_reduction_3sat_impossible`). |
| [`McspLean/KarpDichotomy.lean`](./McspLean/KarpDichotomy.lean) | 468 | 13 | Exact two-sided uniform-parameter Karp dichotomy (`uniform_karp_exact_dichotomy`) and $\mathsf{P}=\mathsf{NP}$ converse (`decidable_3sat_implies_mcsp_karp_complete`). |
| [`McspLean/NonLocalDegreeBarrier.lean`](./McspLean/NonLocalDegreeBarrier.lean) | 2,061 | 96 | Unconditional algebraic degree/rank obstructions and affine-encoding circuit-budget bounds for reductions reading the full clause mask (`theorem_4_mcsp_degree_rank`, `theorem_4_fixed_count_degree_rank`, `theorem_4_fixed_count_affine_circuit_count`). |
| [`McspLean/DisjointnessBarrier.lean`](./McspLean/DisjointnessBarrier.lean) | 2,304 | 52 | Fixed-count 3-SAT embedding of $\Theta(v^3)$-coordinate set disjointness yielding rank/degree/formula-dependent tradeoffs (`theorem_v22_4_uniform_rank`, `theorem_v22_5_separated_linear_log`, `theorem_v22_5_formula_dependent_bound`). |
| [`McspLean/ParamSpaceElim.lean`](./McspLean/ParamSpaceElim.lean) | 2,332 | 54 | Parameter-space gate elimination: $`C_{B_2}(f) \ge 3n - 4d + 1`$ for affine dispersers (`theorem_affine_disperser_3n_sizeGe`), $3n - 2d - 1$ for period-free dispersers, existential proof (`affine_disperser_exists`), and symplectic inner-product sharpness (`innerProduct_affineDisperser`). |
| [`McspLean/GroupedRMRank.lean`](./McspLean/GroupedRMRank.lean) | 2,783 | 54 | Reed–Muller full-rank certificates, soundness of grouped-square RM tests for $`R_t`$ (`groupedRMRank_implies_Rt`, `groupedRMRank_implies_sizeGe`), and binary Griesmer blocking bound (`theorem_v18_griesmer_blocking`, `no_R3_le_ten`). |
| [`McspLean/WeightedQuadElim.lean`](./McspLean/WeightedQuadElim.lean) | 15,956 | 302 | Weighted quadratic-variety gate elimination: 8 kernel-`decide` integer Kraft certificates, `minimalSC_goodBranch`, `weighted_quad_elim_bound`, `3.05n` lower bound (`theorem_quad_disperser_305n`, `_log`, `_sizeGe`), finite counting existence (`quad_disperser_exists`, `exists_305n_hard_via_quad_disperser`), and Hamming-ball robustness (`quad_extractor_hamming_ball_305n`). |
| [`McspLean/KraftLimit.lean`](./McspLean/KraftLimit.lean) | 34 | 3 | Symmetric integer Kraft-branch ceiling (`symmetric_ceiling`, `fixed_drops_cannot_reach_103`: the `(102, 102)` drop caps retuned branch splits at $C < 103$). |
| [`McspLean/PartialMultioutput.lean`](./McspLean/PartialMultioutput.lean) | 72 | 4 | Shared-gate-list multi-output `MultiCircuit` and 3-valued `PartialTable` MCSP model (`weaken`, `feasible_iff_completion`, `one_output_iff`, `component_bound`). |
| [`McspLean/AsconMultiplicative.lean`](./McspLean/AsconMultiplicative.lean) | 277 | 20 | Kernel-certified exact multiplicative complexity `5` for the NIST SP 800-232 5-bit Ascon S-box (`Ascon.lower_bound`, `Ascon.five_gates`, `Ascon.upper_correct`). |

---

## Quickstart & Independent Verification

### Prerequisites
- [elan](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain `leanprover/lean4:v4.36.0` from [`lean-toolchain`](./lean-toolchain))
- Python 3 (only needed for the optional automated audit script)

### Build & Audit

```bash
# 1. Build all 27 modules from scratch (zero external dependencies)
lake build

# 2. Print exact kernel axiom dependencies for all 84 headline theorems
lake env lean scripts/AuditAxioms.lean

# 3. Run the automated comment-stripped static scan + axiom check
python3 scripts/check_trust_base.py --check-axioms
```

---

## Repository Structure

```text
mcsp-circuit-bounds-lean/
├── .github/workflows/ci.yml   # GitHub Actions: full build, zero-warning check, axiom & token audit
├── McspLean.lean              # Root library entrypoint re-exporting all 27 modules
├── McspLean/                  # 27 zero-dependency Lean 4 modules (40,552 lines)
├── scripts/
│   ├── AuditAxioms.lean       # #print axioms audit over 84 headline theorems across all 27 modules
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
