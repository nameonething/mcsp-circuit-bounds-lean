import McspLean

/-!
# McspLean Axiom Audit

Run with:
```bash
lake env lean scripts/AuditAxioms.lean
```
Every headline theorem listed here must depend exclusively on a subset
of Lean 4's three standard logical axioms: `[propext, Classical.choice, Quot.sound]`
(with pure constructive theorems reporting no axioms at all).
-/

-- 1. Core Circuit Model & Gate-Deletion Surgery
#print axioms McspLean.Circuit.evalWire_elimGate
#print axioms McspLean.Circuit.sum_fanout
#print axioms McspLean.Circuit.andPad_sizeLe
#print axioms McspLean.Circuit.andPad_sizeGe

-- 2. Demenkov-Kulikov Affine Gate Elimination (2n + t - 2) & Sharp Finite R_0 Boundary
#print axioms McspLean.Circuit.starting_bound
#print axioms McspLean.theorem_I_v8A
#print axioms McspLean.slope_two_necessity
#print axioms McspLean.no_four_input_R0
#print axioms McspLean.no_five_input_R0
#print axioms McspLean.no_R0_le_five
#print axioms McspLean.R_t_requires_six_remaining
#print axioms McspLean.witness7_R0
#print axioms McspLean.witness7_sizeGe_12
#print axioms McspLean.FiniteWitness.witness_weight
#print axioms McspLean.FiniteWitness.witness_parity_deficit
#print axioms McspLean.FiniteWitness.witness_odd_deficit
#print axioms McspLean.FiniteWitness.seven_remaining_of_no_six

-- 3. Finite Fields GF(2^n), GF(2^18), Inverse-Trace 2.5n Bound, & Single-Spectrum Certificate
#print axioms McspLean.flat_sum_eq_annihilator_sum
#print axioms McspLean.gf2_18_frobTrace
#print axioms McspLean.invTrace_18_balanced
#print axioms McspLean.invTrace_18_fails_R9
#print axioms McspLean.theorem_v17_invTrace_lower_bound
#print axioms McspLean.invTrace_18_sizeGe_38
#print axioms McspLean.Reciprocal.T_add
#print axioms McspLean.Reciprocal.T_kernel
#print axioms McspLean.Reciprocal.two_all_points
#print axioms McspLean.Reciprocal.four_off_poles
#print axioms McspLean.Reciprocal.single_spectrum_implies_Rt
#print axioms McspLean.Reciprocal.single_spectrum_implies_sizeGe
#print axioms McspLean.Reciprocal.invTrace_18_sizeGe_38_of_walsh
#print axioms McspLean.Reciprocal.theorem_v26_invTrace_kloosterman_bound
#print axioms McspLean.PackedWalsh.ordinary_walsh
#print axioms McspLean.InverseTraceCertificate.walsh_interval
#print axioms McspLean.InverseTraceCertificate.walsh_extrema
#print axioms McspLean.InverseTraceCertificate.invTrace_18_sizeGe_38
#print axioms McspLean.InverseTraceFlat.no_parity_square
#print axioms McspLean.InverseTraceFlat.invTrace_18_fails_R7

-- 4. Exact Counting, Shannon Exponential Lower Bound, & Verified MCSP Decider
#print axioms McspLean.shannon_hard_function_exists
#print axioms McspLean.shannon_exponential_lb
#print axioms McspLean.decideMCSP_eq_true_iff

-- 5. Parameter-Space 3n Lower Bound & Symplectic Sharpness
#print axioms McspLean.theorem_affine_disperser_3n
#print axioms McspLean.theorem_affine_disperser_3n_sizeGe
#print axioms McspLean.theorem_periodFree_disperser_3n_minus_2d_sizeGe
#print axioms McspLean.affine_disperser_exists
#print axioms McspLean.exists_3n_hard_via_affine_disperser
#print axioms McspLean.innerProduct_sizeLe
#print axioms McspLean.innerProduct_affineDisperser
#print axioms McspLean.innerProduct_periodFreeDisperser
#print axioms McspLean.innerProduct_sizeGe

-- 6. Grouped Reed-Muller Rank Soundness & Griesmer Blocking Bound
#print axioms McspLean.fullRMRank_implies_sizeGe
#print axioms McspLean.groupedRMRank_implies_Rt
#print axioms McspLean.groupedRMRank_implies_sizeGe
#print axioms McspLean.theorem_v18_griesmer_blocking
#print axioms McspLean.no_R3_le_ten

-- 7. Weighted Quadratic-Variety 3.05n Lower Bound, Existence, Robustness, & Symmetric Kraft Ceiling
#print axioms McspLean.minimalSC_goodBranch
#print axioms McspLean.weighted_quad_elim_bound
#print axioms McspLean.theorem_quad_disperser_305n
#print axioms McspLean.theorem_quad_disperser_305n_log
#print axioms McspLean.theorem_quad_disperser_305n_sizeGe
#print axioms McspLean.quad_disperser_exists
#print axioms McspLean.exists_305n_hard_via_quad_disperser
#print axioms McspLean.quad_extractor_hamming_ball_305n_log
#print axioms McspLean.quad_extractor_hamming_ball_305n
#print axioms McspLean.quadExtractor_succ
#print axioms McspLean.quad_extractor_exists
#print axioms McspLean.exists_305n_hard_hamming_ball
#print axioms McspLean.Kraft.symmetric_ceiling
#print axioms McspLean.Kraft.fixed_drops_cannot_reach_103

-- 8. Structural & Complexity Barriers on Explicit Total B_2-MCSP (Levin's Question)
#print axioms McspLean.circuit_lipschitz_gap
#print axioms McspLean.clause_table_soundness_refuted
#print axioms McspLean.constant_gap_one_clause_sensitivity
#print axioms McspLean.uniform_param_karp_forces_explicit_lower_bound
#print axioms McspLean.local_reduction_3sat_impossible
#print axioms McspLean.uniform_karp_exact_dichotomy
#print axioms McspLean.decidable_3sat_implies_mcsp_karp_complete
#print axioms McspLean.uniformParamKarpReduction_exists
#print axioms McspLean.theorem_4_mcsp_degree_rank
#print axioms McspLean.theorem_4_affine_budget_linear_log
#print axioms McspLean.theorem_4_fixed_count_degree_rank
#print axioms McspLean.theorem_4_fixed_count_affine_circuit_count
#print axioms McspLean.theorem_v22_4_uniform_rank
#print axioms McspLean.theorem_v22_5_separated_linear_log
#print axioms McspLean.theorem_v22_5_formula_dependent_bound

-- 9. Partial Multi-Output B_2-MCSP & Certified Ascon S-Box Multiplicative Complexity
#print axioms McspLean.Partial.weaken
#print axioms McspLean.Partial.feasible_iff_completion
#print axioms McspLean.Partial.one_output_iff
#print axioms McspLean.Partial.component_bound
#print axioms McspLean.Ascon.lower_bound
#print axioms McspLean.Ascon.five_gates
#print axioms McspLean.Ascon.upper_correct

-- Tagged edge-incidence tables and the exact full-address matching example
#print axioms McspLean.TaggedRectangles.Graph.rectangles_of_vertexCover
#print axioms McspLean.TaggedRectangles.Graph.vertexCover_of_rectangles
#print axioms McspLean.TaggedRectangles.Graph.rectangleCover_iff
#print axioms McspLean.TaggedRectangles.Graph.minimum_rectangleCover
#print axioms McspLean.TaggedRectangles.Graph.padded_cover_iff
#print axioms McspLean.Circuit.essential_inputs_le_gates_add_one
#print axioms McspLean.TaggedRectangles.matchingFunction_packed
#print axioms McspLean.TaggedRectangles.matching_rectangles_exact
#print axioms McspLean.TaggedRectangles.matching_circuit_exact
#print axioms McspLean.TaggedRectangles.matching_32
