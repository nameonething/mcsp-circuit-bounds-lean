# Minimum Circuit Size Problem (MCSP): Lean 4 Formalization of Boolean Circuit Complexity

[![Lean 4 Build & Axiom Audit](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/nameonething/mcsp-circuit-bounds-lean/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](./lean-toolchain)
[![Dependencies](https://img.shields.io/badge/dependencies-zero%20(no%20Mathlib)-brightgreen)](./lakefile.toml)
[![License](https://img.shields.io/badge/license-Apache%202.0-lightgrey)](./LICENSE)

## Current research edition

The repository includes the full master monograph, the later research reports and their evidence alongside the Lean proofs. On a triangle-free graph with `m` edges and minimum vertex-cover size `τ`, the tagged incidence table has exact rectangle cost `m + τ`. On a matching of `2^r` edges, the exact ordinary circuit cost is `2r + 1` gates and the exact rectangle cost is `2^(r+1)`. Lean proves all three statements.

For the 32-vertex Möbius ladder, Lean certifies a minimum vertex cover of 17, a minimum rectangle cover of 65, and ordinary circuit bounds of 13 to 52 gates. At cover budget 16 the rectangle-derived cutoff 64 accepts the table. A cutoff of 12 rejects it. [Circuit and essential inputs](Monograph/MobiusLadder.lean) · [Exact covers and cutoff proof](Monograph/MobiusCover.lean)

The written all-budgets theorem for this tagged table allows the cutoff to inspect the entire labeled graph. With edge numbering fixed across trials, such a polynomial-time cutoff exists if and only if P = NP, even on connected triangle-free cubic graphs with zero padding. Revision 5 already proves an all-budgets theorem for a separate polynomial–Hadamard encoding. Its single square-root budget remains open for an unrestricted cutoff, as does unconditional deterministic many-one NP-hardness of ordinary explicit MCSP.

- [Read the 46 chapters](docs/monograph/README.md) or [browse the 76 embedded sources](docs/monograph/README.md#embedded-sources-and-certificates). Use **Raw** on the [complete Markdown master](docs/Levin-MCSP-Master-Monograph.md) to download the single-file edition.
- [See exactly which statements Lean verifies](docs/monograph/verification.md) and [inspect the archival declarations](Monograph/LegacySources.md).
- [Reproduce the finite checks or read the sixteen research reports](research/README.md).

**Zero-Dependency Lean 4 Formalization of Unrestricted $`B_2`$ Circuit Lower-Bound Theorems (`2n + t - 2` under the affine pair test; `3n` and `3.05n` for affine and quadratic dispersers), Certified Multiplicative Complexity, and Structural Barriers for Reductions to Explicit Total & Partial MCSP**

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](./lean-toolchain))
- **External Dependencies:** **None** (zero Mathlib, zero external Lake packages)
- **Earlier circuit-library milestone:** 27 modules · 40,884 lines · 1,135 theorems (858 public, 277 private)
- **Trust base.** Both libraries are scanned for proof escapes. The three explicit axiom audits accept only subsets of Lean’s standard axioms. The build and audit report the current module and declaration counts. [Audit and reproduction](docs/monograph/verification.md)
- **Explicit functions in the earlier circuit-library milestone.** The seven-input `witness7` needs at least 12 gates, the 18-bit inverse trace needs at least 38, and inner product on $n=2m$ inputs has exact size $n-1$ for $m\ge1$. The Ascon S-box has multiplicative complexity five. For every $n\ge18$, AND the 18-bit inverse trace with $n-18$ fresh inputs. Each step preserves nonconstancy and adds exactly one gate, giving an explicit family with lower bound $38+(n-18)=n+20$. The $2n+\lfloor n/2\rfloor-7$ bound for the inverse-trace family itself assumes the stated Kloosterman estimate. The asymptotic disperser bounds require the corresponding disperser hypotheses. [Finite inverse-trace bound](McspLean/InverseTraceCertificate.lean) · [AND padding](McspLean/AndPadding.lean)

---

## Overview

`McspLean` formalizes unrestricted single-output and shared-DAG multi-output fan-in-2 Boolean circuits over the **full binary basis $`B_2`$** (all 16 binary operations `Op2`, free constants, free input/output negations, unbounded fan-out) together with three interconnected bodies of theorems:

1. **Unrestricted $`B_2`$ Circuit Lower-Bound Theorems (`2n` $\to$ `2.5n` $\to$ `3n` $\to$ `3.05n`)** via affine gate elimination, single-spectrum finite-field reciprocal reductions, parameter-space elimination, Reed–Muller rank certificates, and weighted quadratic-variety gate elimination (plus the fixed-potential Kraft ceiling). Each rung is a theorem about a *property class*, not about one explicit family: `2n + t - 2` for functions with $t+2\le n$ passing the affine pair test $`R_t`$; `2.5n` for the inverse-trace family **conditional on an assumed Kloosterman/Weil bound**; `3n - 4d + 1` and `3.05n` for affine and quadratic dispersers, whose existence is proved by counting only.
2. **Structural Barriers & Multi-Output / Partial Extensions for $`B_2`$-MCSP (Levin's Question):** exact circuit enumeration, Shannon exponential lower bounds, a verified exact MCSP decider, partial multi-output feasibility equivalence, a local-reduction impossibility theorem via PPZ coding (in an explicit parameter regime, under a baseline-complexity hypothesis), a uniform-parameter Karp dichotomy, and non-local degree/rank/set-disjointness reduction barriers. These are statements about *all* exact reductions of a given structural shape; the library has **no formal notion of polynomial time**, so none of them is a complexity-class statement.
3. **Kernel-Certified Concrete Circuit & Finite-Boundary Benchmarks:** exact multiplicative complexity `5` for the NIST SP 800-232 5-bit Ascon S-box, the 18-input inverse-trace lower bound of 38 gates, the kernel-verified 7-input $`R_0`$ witness (`C ≥ 12`), the exact complexity $`C_{B_2}(I_m) = 2m - 1`$ of inner product, and the kernel-evaluated parity deficit `12 / 1,953` of the weight-27 6-input function `0xa714e2e24dd48822`. The latter is an upper bound on the smallest six-input parity deficit. Existence of a six-input $`R_0`$ function remains open.

---

## Mathematical Scope & Honesty Boundaries

To keep the exact mathematical boundary completely transparent:

| Result | Formalized Status | Scope / Caveat |
|---|---|---|
| **$`3.05n`$ (`61/20 n`) lower bound for quadratic dispersers & fixed-potential ceiling** (`theorem_quad_disperser_305n_sizeGe`, `Kraft.fixed_drops_cannot_reach_103`) | **Unconditionally proved** | Applies to any `QuadDisperser K s f` with $102n + 50 \le 50K$ and $4s \le 2^t$, giving $`C_{B_2}(f) \ge \lceil (61n - 102t)/20 \rceil`$ (Golovnev–Kulikov ITCS 2016 paradigm); `KraftLimit.lean` proves the symmetric `(102, 102)` drop caps retuned branch splits at $C \lt 103$. Constructing an **explicit** polynomial-time family of quadratic dispersers at these parameters remains open. |
| **Existential $3.05n - O(\log n)$ hardness & Hamming-ball robustness** (`quad_disperser_exists`, `exists_305n_hard_via_quad_disperser`, `quad_extractor_hamming_ball_305n`, `quad_extractor_exists`, `exists_305n_hard_hamming_ball`) | **Unconditionally proved** *(existence by counting; non-explicit)* | Exact finite counting proves existence of quadratic dispersers for $K(n^2+n+1)+1 \lt s \le 2^n$; every function within Hamming distance $\lt b$ of a balanced `QuadExtractor K s b h` inherits the $3.05n$ bound. Extractors exist at every radius: a $`(K+j, s)`$-disperser is a balanced $`(K, s_j, j+1)`$-extractor with $`s_j \le (n+2)^j s`$ (`quadExtractor_succ`, `extractorThreshold_le`), so some $h$ has **every** function within Hamming distance $\le j$ requiring $3.05n - O(\log n)$ gates for constant $j$. These existence results show that the $3.05n$ hypotheses are satisfiable; as bare existence statements they are weaker than Shannon's bound (`shannon_exponential_lb`). |
| **$`3n - 4d + 1`$ & $3n - 2d - 1$ lower bounds for affine / period-free dispersers** (`theorem_affine_disperser_3n_sizeGe`, `theorem_periodFree_disperser_3n_minus_2d_sizeGe`) | **Unconditionally proved** | Includes existential $3n - O(\log n)$ hardness (`affine_disperser_exists`) and a constructive symplectic sharpness proof that inner product $`I_m`$ satisfies `AffineDisperser (m + 1)` with size $\le 2m - 1$ (`innerProduct_affineDisperser`, `innerProduct_sizeLe`). The period-free bound is shown non-vacuous and tight only at full dimension $d = n$: $`I_m`$ is a `PeriodFreeDisperser (2m)` and $`C_{B_2}(I_m) = 2m - 1`$ exactly (`innerProduct_periodFreeDisperser`, `innerProduct_sizeGe`), which coincides with the elementary $n - 1$ bound. No period-free disperser with $d \lt n$ is exhibited. |
| **Reed–Muller rank certificates for $`R_t`$ and affine dispersion** (`groupedRMRank_implies_Rt`, `groupedRMRank_implies_sizeGe`, `fullRMRank_implies_sizeGe`) | **Certificate soundness** | If $t+k+2\le n$, a `GroupedRMRankCert k t f` implies $`R_t(f)`$ and $`C_{B_2}(f)\ge 2n+t-2`$. If $D\le n$, `FullRMRank n D` for both $f$ and its complement implies $`C_{B_2}(f)\ge 4D+1-n`$. The cited theorems take the certificates as hypotheses. |
| **18-bit inverse trace over the full binary basis** (`InverseTraceCertificate.invTrace_18_sizeGe_38`, `InverseTraceFlat.invTrace_18_fails_R7`) | **Unconditionally proved** | Its ordinary Walsh coefficients range from $-1020$ to $1024$, with both extrema attained. The single-spectrum theorem gives $`R_4`$ and a lower bound of 38 gates. On an explicit 11-dimensional flat, all 512 squares in two chosen directions miss XOR and XNOR, so $`R_7`$ fails. The exact pair-test threshold is one of $4,5,6$. |
| **Inverse-trace family bound $`2n + \lfloor n/2 \rfloor - 7`$** (`Reciprocal.theorem_v26_invTrace_kloosterman_bound`) | **Conditional on the ordinary Kloosterman bound** | For general $n \ge 10$, `ReciprocalShifts.lean` reduces the family result to a genus-one bound of $2\sqrt{2^n}+1$. Its parameterized single-spectrum theorem gives $`R_j`$ and $`C_{B_2} \ge 2n+j-2`$ whenever $16\cdot 2^j(B+2)\lt 2^n+7B$ and its ordinary Walsh hypothesis holds. |
| **Demenkov–Kulikov $2n+t-2$ bound and the finite $`R_0`$ boundary** (`theorem_I_v8A`, `no_R0_le_five`, `witness7_sizeGe_12`, `FiniteWitness.witness_parity_deficit`, `FiniteWitness.seven_remaining_of_no_six`) | **Lean theorems, with the six-input exclusion open** | Full affine $`R_0`$ is impossible for $2\le n\le5$ and is witnessed at $n=7$. For $n\ge2$, $`R_t`$ requires $t+6\le n$, capping the $2n+t-2$ lower bound at $3n-8$. For $t\ge2$ and $t+2\le n$, Griesmer blocking gives $n-t\ge8$. The weight-27 six-input witness has parity deficit 12 and odd deficit zero. If every six-input function fails $`R_0`$, `seven_remaining_of_no_six` gives $t+7\le n$ for $n\ge2$. |
| **NIST SP 800-232 Ascon 5-bit S-box multiplicative complexity = 5** (`Ascon.lower_bound`, `Ascon.five_gates`, `Ascon.upper_correct`) | **Unconditionally proved** | Exact nonlinear gate count (`5`) over unrestricted $`B_2`$ circuits with arbitrary XOR/affine gates free (attained by an explicit 16-gate circuit with 5 nonlinear gates, kernel-checked on all 32 inputs). |
| **Partial multi-output $`B_2`$-MCSP & structural barriers for reductions to Explicit Total $`B_2`$-MCSP** (`Partial.feasible_iff_completion`, `local_reduction_3sat_impossible`, `uniform_karp_exact_dichotomy`, `decidable_3sat_implies_mcsp_karp_complete`, `uniformParamKarpReduction_exists`, `theorem_4_fixed_count_degree_rank`, `theorem_v22_5_formula_dependent_bound`) | **Proved as stated; no complexity classes formalized** | Levin's Question (unrestricted poly-time $`\mathsf{NP}`$-completeness of Explicit Total $`B_2`$-MCSP) remains open. These theorems are exact parameter inequalities for *all* reductions of a given structural shape (local, low-degree, affine when paired with a sub-cubic budget bound, low-rank / low-interaction), plus the shared-DAG partial multi-output feasibility model. Scope limits: **(i)** the library has no notion of polynomial time, and `UniformParamKarpReduction` has no efficiency field; it is classically inhabited by a trivial constant-parameter reduction (`uniformParamKarpReduction_exists`), so `decidable_3sat_implies_mcsp_karp_complete` has no complexity content and the "$`\mathsf{P}=\mathsf{NP}`$ converse" is only an informal reading of it. **(ii)** Case A of `uniform_karp_exact_dichotomy` is a direct unfolding of soundness on one UNSAT formula; the substantive part is Case B's counting and hashing bound, whose Dell–van Melkebeek interpretation is not formalized. **(iii)** `local_reduction_3sat_impossible` assumes a bound $U$ on the circuit size of the image of one fixed UNSAT formula and fixed clause supports for each output and the budget. Under $d\ge1$ and $q+U\le2^q$, it excludes $L+d+d(2q+4)U\lt n$. Murray and Williams prove a separate adaptive-time lower bound. |

---

## Circuit-library milestone (27 modules)

The line counts and theorem descriptions below describe base commit `1c384431ff03f7da04b871dcadd7f33128e42f59`. The expanded build also includes the tagged tables, the rank-two extension and both libraries’ subsequent proofs. [Current verification ledger](docs/monograph/verification.md)

| Module | Lines | Theorems | Key Headline Results |
|---|---:|---:|---|
| [`McspLean/B2Circuit.lean`](./McspLean/B2Circuit.lean) | 642 | 17 | Full $`B_2`$ basis `Op2`, acyclic `Circuit n g`, `SizeLe` / `SizeGe`, gate deletion `elimGate`, `evalWire_elimGate`, `sum_fanout`. |
| [`McspLean/AndPadding.lean`](./McspLean/AndPadding.lean) | 406 | 11 | Exact AND-padding identity for nonconstant functions $`C_{B_2}(f \wedge z) = C_{B_2}(f) + 1`$ (`andPad_sizeLe`, `andPad_sizeGe`). |
| [`McspLean/AffineMaps.lean`](./McspLean/AffineMaps.lean) | 1,040 | 48 | Affine embeddings `AffineEmb`, hyperplane restriction, primary parity inlining, and $`R_t(f)`$. |
| [`McspLean/AffinePairTest.lean`](./McspLean/AffinePairTest.lean) | 1,130 | 29 | Coordinate-axis affine pair test & starting bound $`C_{B_2}(f) \ge 2m - 2`$ (`starting_bound`). |
| [`McspLean/AffineGateElim.lean`](./McspLean/AffineGateElim.lean) | 1,536 | 36 | Demenkov–Kulikov 3-gate affine elimination for $t+2\le n$ giving $`R_t(f) \implies C_{B_2}(f) \ge 2n + t - 2`$ (`theorem_I_v8A`, `slope_two_necessity`). |
| [`McspLean/FiniteR0Impossibility.lean`](./McspLean/FiniteR0Impossibility.lean) | 1,036 | 23 | Unconditional emptiness of full affine $`R_0`$ on 4 and 5 variables (`no_four_input_R0`, `no_five_input_R0`). |
| [`McspLean/SharpR0Boundary.lean`](./McspLean/SharpR0Boundary.lean) | 573 | 25 | Impossibility at $2\le n\le5$ (`no_R0_le_five`), ceiling $t+6\le n$ for $n\ge2$ (`R_t_requires_six_remaining`), and kernel-verified 7-input witness (`witness7_R0`, `witness7_sizeGe_12`). |
| [`McspLean/FiniteWitness.lean`](./McspLean/FiniteWitness.lean) | 53 | 4 | Kernel-evaluated deficits of the weight-27 6-input function `0xa714e2e24dd48822` (`witness_parity_deficit = 12`, `witness_odd_deficit = 0`; minimality of `12` is not verified) and the conditional ceiling `seven_remaining_of_no_six` ($t + 7 \le n$, given the 6-input exclusion as a hypothesis). |
| [`McspLean/GF2Field.lean`](./McspLean/GF2Field.lean) | 862 | 55 | Finite field $`\mathbb{F}_{2^n}`$ axioms, trace duality, exact balance, and affine-flat Fourier inversion (`flat_sum_eq_annihilator_sum`). |
| [`McspLean/GF2_18.lean`](./McspLean/GF2_18.lean) | 1,306 | 75 | Explicit polynomial-basis $`\mathbb{F}_{2^{18}} = \mathbb{F}_2[X]/(X^{18}+X^5+X^2+X+1)`$, Frobenius trace (`gf2_18_frobTrace`), balance (`invTrace_18_balanced`), and subfield obstruction (`invTrace_18_fails_R9`). |
| [`McspLean/InvTraceBound.lean`](./McspLean/InvTraceBound.lean) | 625 | 18 | Inverse-trace $`B_2`$ lower bound $`C_{B_2}(\mathrm{Tr}(x^{-1})) \ge 2n + \lfloor n/2 \rfloor - 7`$ (`theorem_v17_invTrace_lower_bound`, `invTrace_18_sizeGe_38`) parameterized by an explicit Bombieri `Prop`. |
| [`McspLean/ReciprocalShifts.lean`](./McspLean/ReciprocalShifts.lean) | 1,010 | 31 | Reciprocal subspace identities (`T_add`, `T_kernel`, `two_all_points`, `four_off_poles`) and complete single-spectrum reduction (`single_spectrum_implies_Rt`, `single_spectrum_implies_sizeGe`, `invTrace_18_sizeGe_38_of_walsh`, `theorem_v26_invTrace_kloosterman_bound`). |
| [`McspLean/PackedWalsh.lean`](./McspLean/PackedWalsh.lean) | 350 | 22 | Bit-sliced Walsh transform and proof that each lane computes the ordinary field Walsh coefficient (`ordinary_walsh`). |
| [`McspLean/InverseTraceCertificate.lean`](./McspLean/InverseTraceCertificate.lean) | 204 | 14 | Field-verified inverse table, sharp signed Walsh extrema and unconditional 38-gate lower bound (`invTrace_18_sizeGe_38`). |
| [`McspLean/InverseTraceFlat.lean`](./McspLean/InverseTraceFlat.lean) | 90 | 5 | Explicit 11-dimensional chart with 512 squares missing XOR and XNOR in the first two directions (`no_parity_square`, `invTrace_18_fails_R7`). |
| [`McspLean/CircuitCounting.lean`](./McspLean/CircuitCounting.lean) | 600 | 37 | Computable enumeration of all $`B_2`$ circuits, `circuitCountBound`, Shannon exponential lower bound (`shannon_exponential_lb`), verified exact decider `decideMCSP` (`decideMCSP_eq_true_iff`), and affine pigeonhole surjectivity (`affineEmb_surj_of_ge`). |
| [`McspLean/LevinHardness.lean`](./McspLean/LevinHardness.lean) | 874 | 24 | Hamming-Lipschitz bound (`circuit_lipschitz_gap`), size-1 UNSAT clause-table refutation (`clause_table_soundness_refuted`), one-clause sensitivity (`constant_gap_one_clause_sensitivity`), and the soundness-unfolding bound on the trivial UNSAT image (`uniform_param_karp_forces_explicit_lower_bound`). |
| [`McspLean/LocalReductionBarrier.lean`](./McspLean/LocalReductionBarrier.lean) | 1,948 | 48 | Self-contained PPZ satisfiability coding lemma and impossibility of $`d`$-local exact 3-SAT reductions to Total $`B_2`$-MCSP with baseline UNSAT complexity $\le U$ whenever $L + d + d(2q+4)U \lt n$ (`local_reduction_3sat_impossible`; $U$ is a hypothesis). |
| [`McspLean/KarpDichotomy.lean`](./McspLean/KarpDichotomy.lean) | 498 | 14 | Exact two-sided uniform-parameter Karp dichotomy (`uniform_karp_exact_dichotomy`), the trivial reduction from any decider (`decidable_3sat_implies_mcsp_karp_complete`), and unconditional inhabitedness of the efficiency-free reduction structure (`uniformParamKarpReduction_exists`). |
| [`McspLean/NonLocalDegreeBarrier.lean`](./McspLean/NonLocalDegreeBarrier.lean) | 2,061 | 96 | Unconditional algebraic degree/rank obstructions and affine-encoding circuit-budget bounds for reductions reading the full clause mask (`theorem_4_mcsp_degree_rank`, `theorem_4_fixed_count_degree_rank`, `theorem_4_fixed_count_affine_circuit_count`). |
| [`McspLean/DisjointnessBarrier.lean`](./McspLean/DisjointnessBarrier.lean) | 2,304 | 52 | Fixed-count 3-SAT embedding of $`\Theta(v^3)`$-coordinate set disjointness yielding rank/degree/formula-dependent tradeoffs (`theorem_v22_4_uniform_rank`, `theorem_v22_5_separated_linear_log`, `theorem_v22_5_formula_dependent_bound`). |
| [`McspLean/ParamSpaceElim.lean`](./McspLean/ParamSpaceElim.lean) | 2,395 | 58 | Parameter-space gate elimination: $`C_{B_2}(f) \ge 3n - 4d + 1`$ for affine dispersers (`theorem_affine_disperser_3n_sizeGe`), $3n - 2d - 1$ for period-free dispersers, existential proof (`affine_disperser_exists`), symplectic inner-product sharpness (`innerProduct_affineDisperser`), and exact inner-product complexity $`C_{B_2}(I_m) = 2m - 1`$ via full-dimension period-freeness (`innerProduct_periodFreeDisperser`, `innerProduct_sizeGe`). |
| [`McspLean/GroupedRMRank.lean`](./McspLean/GroupedRMRank.lean) | 2,790 | 54 | Reed–Muller full-rank certificates, soundness of grouped-square RM tests for $`R_t`$ (`groupedRMRank_implies_Rt`, `groupedRMRank_implies_sizeGe`; soundness only, no certified instance), and binary Griesmer blocking bound (`theorem_v18_griesmer_blocking`, `no_R3_le_ten`). |
| [`McspLean/WeightedQuadElim.lean`](./McspLean/WeightedQuadElim.lean) | 16,168 | 312 | Weighted quadratic-variety gate elimination: 8 kernel-`decide` integer Kraft certificates, `minimalSC_goodBranch`, `weighted_quad_elim_bound`, `3.05n` lower bound (`theorem_quad_disperser_305n`, `_log`, `_sizeGe`), finite counting existence (`quad_disperser_exists`, `exists_305n_hard_via_quad_disperser`), Hamming-ball robustness (`quad_extractor_hamming_ball_305n`), and extractor existence at every radius (`quadExtractor_succ`, `quad_extractor_exists`, `exists_305n_hard_hamming_ball`). |
| [`McspLean/KraftLimit.lean`](./McspLean/KraftLimit.lean) | 34 | 3 | Symmetric integer Kraft-branch ceiling (`symmetric_ceiling`, `fixed_drops_cannot_reach_103`: the `(102, 102)` drop caps retuned branch splits at $C \lt 103$). |
| [`McspLean/PartialMultioutput.lean`](./McspLean/PartialMultioutput.lean) | 72 | 4 | Shared-gate-list multi-output `MultiCircuit` and 3-valued `PartialTable` MCSP model (`weaken`, `feasible_iff_completion`, `one_output_iff`, `component_bound`). |
| [`McspLean/AsconMultiplicative.lean`](./McspLean/AsconMultiplicative.lean) | 277 | 20 | Kernel-certified exact multiplicative complexity `5` for the NIST SP 800-232 5-bit Ascon S-box (`Ascon.lower_bound`, `Ascon.five_gates`, `Ascon.upper_correct`). |

---

## Quickstart & Independent Verification

### Prerequisites
- [elan](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain `leanprover/lean4:v4.36.0` from [`lean-toolchain`](./lean-toolchain))
- Python 3.10 or later for the audits, manifests and replay runners. The complete portable research run also requires NumPy 2.0 or later for the three-gate equation census.

### Build & Audit

```bash
lake build
python3 scripts/check_trust_base.py --check-axioms
python3 scripts/check_monograph.py
python3 -B research/lrat/replay.py
```

---

## Repository Structure

```text
mcsp-circuit-bounds-lean/
├── .github/workflows/ci.yml   # GitHub Actions: full build, zero-warning check, axiom & token audit
├── McspLean.lean              # Circuit-model library and tagged rectangle/matching proofs
├── McspLean/                  # Circuit bounds, rank-two specialization and graph encodings
├── Monograph.lean             # Combined monograph library
├── Monograph/                 # Archived and continuation proofs plus declaration inventory
├── scripts/
│   ├── AuditAxioms.lean       # Circuit-library axiom audit
│   ├── AuditMonograph*.lean   # Named archival and continuation declarations
│   ├── check_monograph.py     # Verify source digests and check or regenerate the reader
│   └── check_trust_base.py    # Comment-stripped forbidden-token scan + automated axiom verification
├── docs/                      # Current master, browsable chapters, verification ledger and Version 17 archive
├── research/                  # Reports, replay source, and ten LRAT certificates
├── lakefile.toml              # Lake package manifest (zero dependencies)
├── lake-manifest.json
├── lean-toolchain             # Pinned Lean 4.36.0 toolchain
├── LICENSE                    # Apache License 2.0
└── README.md
```

---

## License

Licensed under the [Apache License, Version 2.0](./LICENSE).
