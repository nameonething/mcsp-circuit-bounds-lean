# The `McspLean` circuit library

[Repository overview](../README.md) · [Documentation](../docs/README.md) · [Verification ledger](../docs/monograph/verification.md)

This page is the reference for the original circuit-bounds library: what it formalizes, the exact scope of each headline theorem, and a module-by-module index. The modules added later are listed at the end, and the `Monograph` library is covered by the [verification ledger](../docs/monograph/verification.md).

- [What the library formalizes](#what-the-library-formalizes)
- [Scope of each result](#scope-of-each-result)
- [Module reference](#module-reference-27-module-milestone)
- [Modules added after the milestone](#modules-added-after-the-milestone)

## What the library formalizes

`McspLean` formalizes unrestricted single-output and shared-DAG multi-output fan-in-2 Boolean circuits over the **full binary basis $`B_2`$** (all 16 binary operations `Op2`, free constants, free input/output negations, unbounded fan-out) together with three interconnected bodies of theorems:

1. **Unrestricted $`B_2`$ Circuit Lower-Bound Theorems (`2n` $\to$ `2.5n` $\to$ `3n` $\to$ `3.05n`)** via affine gate elimination, single-spectrum finite-field reciprocal reductions, parameter-space elimination, Reed–Muller rank certificates, and weighted quadratic-variety gate elimination (plus the fixed-potential Kraft ceiling). Each rung is a theorem about a *property class*, not about one explicit family: `2n + t - 2` for functions with $t+2\le n$ passing the affine pair test $`R_t`$; `2.5n` for the inverse-trace family **conditional on an assumed Kloosterman/Weil bound**; `3n - 4d + 1` and `3.05n` for affine and quadratic dispersers, whose existence is proved by counting only.
2. **Structural Barriers & Multi-Output / Partial Extensions for $`B_2`$-MCSP (Levin's Question):** exact circuit enumeration, Shannon exponential lower bounds, a verified exact MCSP decider, partial multi-output feasibility equivalence, a local-reduction impossibility theorem via PPZ coding (in an explicit parameter regime, under a baseline-complexity hypothesis), a uniform-parameter Karp dichotomy, and non-local degree/rank/set-disjointness reduction barriers. These are statements about *all* exact reductions of a given structural shape; the library has **no formal notion of polynomial time**, so none of them is a complexity-class statement.
3. **Kernel-Certified Concrete Circuit & Finite-Boundary Benchmarks:** exact multiplicative complexity `5` for the NIST SP 800-232 5-bit Ascon S-box, the 18-input inverse-trace lower bound of 38 gates, the kernel-verified 7-input $`R_0`$ witness (`C ≥ 12`), the exact complexity $`C_{B_2}(I_m) = 2m - 1`$ of inner product, and the kernel-evaluated parity deficit `12 / 1,953` of the weight-27 6-input function `0xa714e2e24dd48822`. The latter is an upper bound on the smallest six-input parity deficit. Existence of a six-input $`R_0`$ function remains open.

---

## Scope of each result

Each headline result is listed with its status, the Lean declarations that state it, and the exact scope of what is proved.

| Result | Status |
|---|---|
| [$`3.05n`$ (`61/20 n`) lower bound for quadratic dispersers & fixed-potential ceiling](#quadratic-dispersers) | Unconditionally proved |
| [Existential $3.05n - O(\log n)$ hardness & Hamming-ball robustness](#existential-hardness) | Unconditionally proved *(existence by counting; non-explicit)* |
| [$`3n - 4d + 1`$ & $3n - 2d - 1$ lower bounds for affine / period-free dispersers](#affine-dispersers) | Unconditionally proved |
| [Reed–Muller rank certificates for $`R_t`$ and affine dispersion](#reed-muller-certificates) | Certificate soundness |
| [18-bit inverse trace over the full binary basis](#inverse-trace-18) | Unconditionally proved |
| [Inverse-trace family bound $`2n + \lfloor n/2 \rfloor - 7`$](#inverse-trace-family) | Conditional on the ordinary Kloosterman bound |
| [Demenkov–Kulikov $2n+t-2$ bound and the finite $`R_0`$ boundary](#affine-pair-test) | Lean theorems, with the six-input exclusion open |
| [NIST SP 800-232 Ascon 5-bit S-box multiplicative complexity = 5](#ascon) | Unconditionally proved |
| [Partial multi-output $`B_2`$-MCSP & structural barriers for reductions to Explicit Total $`B_2`$-MCSP](#mcsp-barriers) | Proved as stated; no complexity classes formalized |

<a id="quadratic-dispersers"></a>

### $`3.05n`$ (`61/20 n`) lower bound for quadratic dispersers & fixed-potential ceiling

**Status.** Unconditionally proved

**Lean declarations.** `theorem_quad_disperser_305n_sizeGe`, `Kraft.fixed_drops_cannot_reach_103`

Applies to any `QuadDisperser K s f` with $102n + 50 \le 50K$ and $4s \le 2^t$, giving $`C_{B_2}(f) \ge \lceil (61n - 102t)/20 \rceil`$ (Golovnev–Kulikov ITCS 2016 paradigm); `KraftLimit.lean` proves the symmetric `(102, 102)` drop caps retuned branch splits at $C \lt 103$. Constructing an **explicit** polynomial-time family of quadratic dispersers at these parameters remains open.

<a id="existential-hardness"></a>

### Existential $3.05n - O(\log n)$ hardness & Hamming-ball robustness

**Status.** Unconditionally proved *(existence by counting; non-explicit)*

**Lean declarations.** `quad_disperser_exists`, `exists_305n_hard_via_quad_disperser`, `quad_extractor_hamming_ball_305n`, `quad_extractor_exists`, `exists_305n_hard_hamming_ball`

Exact finite counting proves existence of quadratic dispersers for $K(n^2+n+1)+1 \lt s \le 2^n$; every function within Hamming distance $\lt b$ of a balanced `QuadExtractor K s b h` inherits the $3.05n$ bound. Extractors exist at every radius: a $`(K+j, s)`$-disperser is a balanced $`(K, s_j, j+1)`$-extractor with $`s_j \le (n+2)^j s`$ (`quadExtractor_succ`, `extractorThreshold_le`), so some $h$ has **every** function within Hamming distance $\le j$ requiring $3.05n - O(\log n)$ gates for constant $j$. These existence results show that the $3.05n$ hypotheses are satisfiable; as bare existence statements they are weaker than Shannon's bound (`shannon_exponential_lb`).

<a id="affine-dispersers"></a>

### $`3n - 4d + 1`$ & $3n - 2d - 1$ lower bounds for affine / period-free dispersers

**Status.** Unconditionally proved

**Lean declarations.** `theorem_affine_disperser_3n_sizeGe`, `theorem_periodFree_disperser_3n_minus_2d_sizeGe`

Includes existential $3n - O(\log n)$ hardness (`affine_disperser_exists`) and a constructive symplectic sharpness proof that inner product $`I_m`$ satisfies `AffineDisperser (m + 1)` with size $\le 2m - 1$ (`innerProduct_affineDisperser`, `innerProduct_sizeLe`). The period-free bound is shown non-vacuous and tight only at full dimension $d = n$: $`I_m`$ is a `PeriodFreeDisperser (2m)` and $`C_{B_2}(I_m) = 2m - 1`$ exactly (`innerProduct_periodFreeDisperser`, `innerProduct_sizeGe`), which coincides with the elementary $n - 1$ bound. No period-free disperser with $d \lt n$ is exhibited.

<a id="reed-muller-certificates"></a>

### Reed–Muller rank certificates for $`R_t`$ and affine dispersion

**Status.** Certificate soundness

**Lean declarations.** `groupedRMRank_implies_Rt`, `groupedRMRank_implies_sizeGe`, `fullRMRank_implies_sizeGe`

If $t+k+2\le n$, a `GroupedRMRankCert k t f` implies $`R_t(f)`$ and $`C_{B_2}(f)\ge 2n+t-2`$. If $D\le n$, `FullRMRank n D` for both $f$ and its complement implies $`C_{B_2}(f)\ge 4D+1-n`$. The cited theorems take the certificates as hypotheses.

<a id="inverse-trace-18"></a>

### 18-bit inverse trace over the full binary basis

**Status.** Unconditionally proved

**Lean declarations.** `InverseTraceCertificate.invTrace_18_sizeGe_38`, `InverseTraceFlat.invTrace_18_fails_R7`

Its ordinary Walsh coefficients range from $-1020$ to $1024$, with both extrema attained. The single-spectrum theorem gives $`R_4`$ and a lower bound of 38 gates. On an explicit 11-dimensional flat, all 512 squares in two chosen directions miss XOR and XNOR, so $`R_7`$ fails. The exact pair-test threshold is one of $4,5,6$.

<a id="inverse-trace-family"></a>

### Inverse-trace family bound $`2n + \lfloor n/2 \rfloor - 7`$

**Status.** Conditional on the ordinary Kloosterman bound

**Lean declarations.** `Reciprocal.theorem_v26_invTrace_kloosterman_bound`

For general $n \ge 10$, `ReciprocalShifts.lean` reduces the family result to a genus-one bound of $2\sqrt{2^n}+1$. Its parameterized single-spectrum theorem gives $`R_j`$ and $`C_{B_2} \ge 2n+j-2`$ whenever $16\cdot 2^j(B+2)\lt 2^n+7B$ and its ordinary Walsh hypothesis holds.

<a id="affine-pair-test"></a>

### Demenkov–Kulikov $2n+t-2$ bound and the finite $`R_0`$ boundary

**Status.** Lean theorems, with the six-input exclusion open

**Lean declarations.** `theorem_I_v8A`, `no_R0_le_five`, `witness7_sizeGe_12`, `FiniteWitness.witness_parity_deficit`, `FiniteWitness.seven_remaining_of_no_six`

Full affine $`R_0`$ is impossible for $2\le n\le5$ and is witnessed at $n=7$. For $n\ge2$, $`R_t`$ requires $t+6\le n$, capping the $2n+t-2$ lower bound at $3n-8$. For $t\ge2$ and $t+2\le n$, Griesmer blocking gives $n-t\ge8$. The weight-27 six-input witness has parity deficit 12 and odd deficit zero. If every six-input function fails $`R_0`$, `seven_remaining_of_no_six` gives $t+7\le n$ for $n\ge2$.

<a id="ascon"></a>

### NIST SP 800-232 Ascon 5-bit S-box multiplicative complexity = 5

**Status.** Unconditionally proved

**Lean declarations.** `Ascon.lower_bound`, `Ascon.five_gates`, `Ascon.upper_correct`

Exact nonlinear gate count (`5`) over unrestricted $`B_2`$ circuits with arbitrary XOR/affine gates free (attained by an explicit 16-gate circuit with 5 nonlinear gates, kernel-checked on all 32 inputs).

<a id="mcsp-barriers"></a>

### Partial multi-output $`B_2`$-MCSP & structural barriers for reductions to Explicit Total $`B_2`$-MCSP

**Status.** Proved as stated; no complexity classes formalized

**Lean declarations.** `Partial.feasible_iff_completion`, `local_reduction_3sat_impossible`, `uniform_karp_exact_dichotomy`, `decidable_3sat_implies_mcsp_karp_complete`, `uniformParamKarpReduction_exists`, `theorem_4_fixed_count_degree_rank`, `theorem_v22_5_formula_dependent_bound`

Levin's Question (unrestricted poly-time $`\mathsf{NP}`$-completeness of Explicit Total $`B_2`$-MCSP) remains open. These theorems are exact parameter inequalities for *all* reductions of a given structural shape (local, low-degree, affine when paired with a sub-cubic budget bound, low-rank / low-interaction), plus the shared-DAG partial multi-output feasibility model. Scope limits: **(i)** the library has no notion of polynomial time, and `UniformParamKarpReduction` has no efficiency field; it is classically inhabited by a trivial constant-parameter reduction (`uniformParamKarpReduction_exists`), so `decidable_3sat_implies_mcsp_karp_complete` has no complexity content and the "$`\mathsf{P}=\mathsf{NP}`$ converse" is only an informal reading of it. **(ii)** Case A of `uniform_karp_exact_dichotomy` is a direct unfolding of soundness on one UNSAT formula; the substantive part is Case B's counting and hashing bound, whose Dell–van Melkebeek interpretation is not formalized. **(iii)** `local_reduction_3sat_impossible` assumes a bound $U$ on the circuit size of the image of one fixed UNSAT formula and fixed clause supports for each output and the budget. Under $d\ge1$ and $q+U\le2^q$, it excludes $L+d+d(2q+4)U\lt n$. Murray and Williams prove a separate adaptive-time lower bound.

---

## Module reference (27-module milestone)

The line counts and theorem descriptions below describe base commit `1c384431ff03f7da04b871dcadd7f33128e42f59`. After the history rewrite, the same file tree is published on `main` as [`394c54ac`](https://github.com/nameonething/mcsp-circuit-bounds-lean/tree/394c54ac464d51823a5c2a801081b895d94c9444). The expanded build also includes the tagged tables, the rank-two extension and both libraries’ subsequent proofs. [Current verification ledger](../docs/monograph/verification.md)

| Module | Lines | Theorems | Key Headline Results |
|---|---:|---:|---|
| [`McspLean/B2Circuit.lean`](B2Circuit.lean) | 642 | 29 | Full $`B_2`$ basis `Op2`, acyclic `Circuit n g`, `SizeLe` / `SizeGe`, gate deletion `elimGate`, `evalWire_elimGate`, `sum_fanout`. |
| [`McspLean/AndPadding.lean`](AndPadding.lean) | 406 | 11 | Exact AND-padding identity for nonconstant functions $`C_{B_2}(f \wedge z) = C_{B_2}(f) + 1`$ (`andPad_sizeLe`, `andPad_sizeGe`). |
| [`McspLean/AffineMaps.lean`](AffineMaps.lean) | 1,040 | 48 | Affine embeddings `AffineEmb`, hyperplane restriction, primary parity inlining, and $`R_t(f)`$. |
| [`McspLean/AffinePairTest.lean`](AffinePairTest.lean) | 1,130 | 29 | Coordinate-axis affine pair test & starting bound $`C_{B_2}(f) \ge 2m - 2`$ (`starting_bound`). |
| [`McspLean/AffineGateElim.lean`](AffineGateElim.lean) | 1,536 | 36 | Demenkov–Kulikov 3-gate affine elimination for $t+2\le n$ giving $`R_t(f) \implies C_{B_2}(f) \ge 2n + t - 2`$ (`theorem_I_v8A`, `slope_two_necessity`). |
| [`McspLean/FiniteR0Impossibility.lean`](FiniteR0Impossibility.lean) | 1,036 | 23 | Unconditional emptiness of full affine $`R_0`$ on 4 and 5 variables (`no_four_input_R0`, `no_five_input_R0`). |
| [`McspLean/SharpR0Boundary.lean`](SharpR0Boundary.lean) | 573 | 25 | Impossibility at $2\le n\le5$ (`no_R0_le_five`), ceiling $t+6\le n$ for $n\ge2$ (`R_t_requires_six_remaining`), and kernel-verified 7-input witness (`witness7_R0`, `witness7_sizeGe_12`). |
| [`McspLean/FiniteWitness.lean`](FiniteWitness.lean) | 53 | 4 | Kernel-evaluated deficits of the weight-27 6-input function `0xa714e2e24dd48822` (`witness_parity_deficit = 12`, `witness_odd_deficit = 0`; minimality of `12` is not verified) and the conditional ceiling `seven_remaining_of_no_six` ($t + 7 \le n$, given the 6-input exclusion as a hypothesis). |
| [`McspLean/GF2Field.lean`](GF2Field.lean) | 862 | 55 | Finite field $`\mathbb{F}_{2^n}`$ axioms, trace duality, exact balance, and affine-flat Fourier inversion (`flat_sum_eq_annihilator_sum`). |
| [`McspLean/GF2_18.lean`](GF2_18.lean) | 1,306 | 75 | Explicit polynomial-basis $`\mathbb{F}_{2^{18}} = \mathbb{F}_2[X]/(X^{18}+X^5+X^2+X+1)`$, Frobenius trace (`gf2_18_frobTrace`), balance (`invTrace_18_balanced`), and subfield obstruction (`invTrace_18_fails_R9`). |
| [`McspLean/InvTraceBound.lean`](InvTraceBound.lean) | 625 | 18 | Inverse-trace $`B_2`$ lower bound $`C_{B_2}(\mathrm{Tr}(x^{-1})) \ge 2n + \lfloor n/2 \rfloor - 7`$ (`theorem_v17_invTrace_lower_bound`, `invTrace_18_sizeGe_38`) parameterized by an explicit Bombieri `Prop`. |
| [`McspLean/ReciprocalShifts.lean`](ReciprocalShifts.lean) | 1,010 | 31 | Reciprocal subspace identities (`T_add`, `T_kernel`, `two_all_points`, `four_off_poles`) and complete single-spectrum reduction (`single_spectrum_implies_Rt`, `single_spectrum_implies_sizeGe`, `invTrace_18_sizeGe_38_of_walsh`, `theorem_v26_invTrace_kloosterman_bound`). |
| [`McspLean/PackedWalsh.lean`](PackedWalsh.lean) | 350 | 22 | Bit-sliced Walsh transform and proof that each lane computes the ordinary field Walsh coefficient (`ordinary_walsh`). |
| [`McspLean/InverseTraceCertificate.lean`](InverseTraceCertificate.lean) | 204 | 14 | Field-verified inverse table, sharp signed Walsh extrema and unconditional 38-gate lower bound (`invTrace_18_sizeGe_38`). |
| [`McspLean/InverseTraceFlat.lean`](InverseTraceFlat.lean) | 90 | 5 | Explicit 11-dimensional chart with 512 squares missing XOR and XNOR in the first two directions (`no_parity_square`, `invTrace_18_fails_R7`). |
| [`McspLean/CircuitCounting.lean`](CircuitCounting.lean) | 600 | 37 | Computable enumeration of all $`B_2`$ circuits, `circuitCountBound`, Shannon exponential lower bound (`shannon_exponential_lb`), verified exact decider `decideMCSP` (`decideMCSP_eq_true_iff`), and affine pigeonhole surjectivity (`affineEmb_surj_of_ge`). |
| [`McspLean/LevinHardness.lean`](LevinHardness.lean) | 874 | 24 | Hamming-Lipschitz bound (`circuit_lipschitz_gap`), size-1 UNSAT clause-table refutation (`clause_table_soundness_refuted`), one-clause sensitivity (`constant_gap_one_clause_sensitivity`), and the soundness-unfolding bound on the trivial UNSAT image (`uniform_param_karp_forces_explicit_lower_bound`). |
| [`McspLean/LocalReductionBarrier.lean`](LocalReductionBarrier.lean) | 1,948 | 48 | Self-contained PPZ satisfiability coding lemma and impossibility of $`d`$-local exact 3-SAT reductions to Total $`B_2`$-MCSP with baseline UNSAT complexity $\le U$ whenever $L + d + d(2q+4)U \lt n$ (`local_reduction_3sat_impossible`; $U$ is a hypothesis). |
| [`McspLean/KarpDichotomy.lean`](KarpDichotomy.lean) | 498 | 14 | Exact two-sided uniform-parameter Karp dichotomy (`uniform_karp_exact_dichotomy`), the trivial reduction from any decider (`decidable_3sat_implies_mcsp_karp_complete`), and unconditional inhabitedness of the efficiency-free reduction structure (`uniformParamKarpReduction_exists`). |
| [`McspLean/NonLocalDegreeBarrier.lean`](NonLocalDegreeBarrier.lean) | 2,061 | 100 | Unconditional algebraic degree/rank obstructions and affine-encoding circuit-budget bounds for reductions reading the full clause mask (`theorem_4_mcsp_degree_rank`, `theorem_4_fixed_count_degree_rank`, `theorem_4_fixed_count_affine_circuit_count`). |
| [`McspLean/DisjointnessBarrier.lean`](DisjointnessBarrier.lean) | 2,304 | 54 | Fixed-count 3-SAT embedding of $`\Theta(v^3)`$-coordinate set disjointness yielding rank/degree/formula-dependent tradeoffs (`theorem_v22_4_uniform_rank`, `theorem_v22_5_separated_linear_log`, `theorem_v22_5_formula_dependent_bound`). |
| [`McspLean/ParamSpaceElim.lean`](ParamSpaceElim.lean) | 2,395 | 60 | Parameter-space gate elimination: $`C_{B_2}(f) \ge 3n - 4d + 1`$ for affine dispersers (`theorem_affine_disperser_3n_sizeGe`), $3n - 2d - 1$ for period-free dispersers, existential proof (`affine_disperser_exists`), symplectic inner-product sharpness (`innerProduct_affineDisperser`), and exact inner-product complexity $`C_{B_2}(I_m) = 2m - 1`$ via full-dimension period-freeness (`innerProduct_periodFreeDisperser`, `innerProduct_sizeGe`). |
| [`McspLean/GroupedRMRank.lean`](GroupedRMRank.lean) | 2,790 | 54 | Reed–Muller full-rank certificates, soundness of grouped-square RM tests for $`R_t`$ (`groupedRMRank_implies_Rt`, `groupedRMRank_implies_sizeGe`; soundness only, no certified instance), and binary Griesmer blocking bound (`theorem_v18_griesmer_blocking`, `no_R3_le_ten`). |
| [`McspLean/WeightedQuadElim.lean`](WeightedQuadElim.lean) | 16,168 | 312 | Weighted quadratic-variety gate elimination: 8 kernel-`decide` integer Kraft certificates, `minimalSC_goodBranch`, `weighted_quad_elim_bound`, `3.05n` lower bound (`theorem_quad_disperser_305n`, `_log`, `_sizeGe`), finite counting existence (`quad_disperser_exists`, `exists_305n_hard_via_quad_disperser`), Hamming-ball robustness (`quad_extractor_hamming_ball_305n`), and extractor existence at every radius (`quadExtractor_succ`, `quad_extractor_exists`, `exists_305n_hard_hamming_ball`). |
| [`McspLean/KraftLimit.lean`](KraftLimit.lean) | 34 | 3 | Symmetric integer Kraft-branch ceiling (`symmetric_ceiling`, `fixed_drops_cannot_reach_103`: the `(102, 102)` drop caps retuned branch splits at $C \lt 103$). |
| [`McspLean/PartialMultioutput.lean`](PartialMultioutput.lean) | 72 | 4 | Shared-gate-list multi-output `MultiCircuit` and 3-valued `PartialTable` MCSP model (`weaken`, `feasible_iff_completion`, `one_output_iff`, `component_bound`). |
| [`McspLean/AsconMultiplicative.lean`](AsconMultiplicative.lean) | 277 | 20 | Kernel-certified exact multiplicative complexity `5` for the NIST SP 800-232 5-bit Ascon S-box (`Ascon.lower_bound`, `Ascon.five_gates`, `Ascon.upper_correct`). |

## Modules added after the milestone

Eleven modules joined the library after the 27-module milestone. The descriptions are the modules’ own headings, and the counts describe the current files. `TaggedRectangles` and `TaggedMatching` hold the exact graph-encoding results listed in the [verification ledger](../docs/monograph/verification.md). The other nine are the extension modules recorded, with their public theorems, in the [archived source inventory](../Monograph/LegacySources.md). `import McspLean` does not load those nine. They are imported by `Monograph/Legacy.lean`, so use `import Monograph` or import the module by name.

| Module | Lines | Theorems | Subject |
|---|---:|---:|---|
| [`McspLean/TaggedRectangles.lean`](TaggedRectangles.lean) | 294 | 14 | Rectangle covers of a tagged edge-incidence table. |
| [`McspLean/TaggedMatching.lean`](TaggedMatching.lean) | 336 | 18 | Exact rectangle and ordinary circuit costs for the same matching table. |
| [`McspLean/LiteralRepair.lean`](LiteralRepair.lean) | 398 | 20 | Repairing an explicitly given partial truth table. |
| [`McspLean/OrthogonalCompletion.lean`](OrthogonalCompletion.lean) | 417 | 21 | Atom bounds from orthogonal tests of a random truth table. |
| [`McspLean/PartialCompletionBounds.lean`](PartialCompletionBounds.lean) | 527 | 28 | Completing a partial single-output table with a circuit-size gap. |
| [`McspLean/ResidualInterfaces.lean`](ResidualInterfaces.lean) | 163 | 9 | Semantic lemmas for decomposing a complete table through Boolean signals. |
| [`McspLean/RowChoice.lean`](RowChoice.lean) | 169 | 11 | Counting cheap scalar tables that match many independently sampled label rows. |
| [`McspLean/ScalarIndex.lean`](ScalarIndex.lean) | 209 | 9 | The complexity of indexing a list of scalar outputs. |
| [`McspLean/SeparatedGap.lean`](SeparatedGap.lean) | 352 | 20 | Separated encoders on the set-intersection slice. |
| [`McspLean/TupleCover.lean`](TupleCover.lean) | 222 | 15 | Covering finite inputs by witnesses common to tuples. |
| [`McspLean/XorSelector.lean`](XorSelector.lean) | 198 | 9 | Exact single-output complexity of translating the data by a selector. |
