import McspLean

/-!
# McspLean Axiom Audit

Run with:
```bash
lake env lean scripts/AuditAxioms.lean
```
Every headline theorem across all 19 modules must depend exclusively on a subset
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

-- 3. Finite Fields GF(2^n), GF(2^18), & Inverse-Trace 2.5n Lower Bound
#print axioms McspLean.flat_sum_eq_annihilator_sum
#print axioms McspLean.gf2_18_frobTrace
#print axioms McspLean.invTrace_18_balanced
#print axioms McspLean.invTrace_18_fails_R9
#print axioms McspLean.theorem_v17_invTrace_lower_bound
#print axioms McspLean.invTrace_18_sizeGe_38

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

-- 6. Grouped Reed-Muller Rank Soundness & Griesmer Blocking Bound
#print axioms McspLean.fullRMRank_implies_sizeGe
#print axioms McspLean.groupedRMRank_implies_Rt
#print axioms McspLean.groupedRMRank_implies_sizeGe
#print axioms McspLean.theorem_v18_griesmer_blocking
#print axioms McspLean.no_R3_le_ten

-- 7. Weighted Quadratic-Variety 3.05n (61/20 n) Lower Bound, Existence, & Hamming-Ball Robustness
#print axioms McspLean.minimalSC_goodBranch
#print axioms McspLean.weighted_quad_elim_bound
#print axioms McspLean.theorem_quad_disperser_305n
#print axioms McspLean.theorem_quad_disperser_305n_log
#print axioms McspLean.theorem_quad_disperser_305n_sizeGe
#print axioms McspLean.quad_disperser_exists
#print axioms McspLean.exists_305n_hard_via_quad_disperser
#print axioms McspLean.quad_extractor_hamming_ball_305n_log
#print axioms McspLean.quad_extractor_hamming_ball_305n

-- 8. Structural & Complexity Barriers on Explicit Total B_2-MCSP (Levin's Question)
#print axioms McspLean.circuit_lipschitz_gap
#print axioms McspLean.clause_table_soundness_refuted
#print axioms McspLean.constant_gap_one_clause_sensitivity
#print axioms McspLean.uniform_param_karp_forces_explicit_lower_bound
#print axioms McspLean.local_reduction_3sat_impossible
#print axioms McspLean.uniform_karp_exact_dichotomy
#print axioms McspLean.decidable_3sat_implies_mcsp_karp_complete
#print axioms McspLean.theorem_4_mcsp_degree_rank
#print axioms McspLean.theorem_4_affine_budget_linear_log
#print axioms McspLean.theorem_4_fixed_count_degree_rank
#print axioms McspLean.theorem_4_fixed_count_affine_circuit_count
#print axioms McspLean.theorem_v22_4_uniform_rank
#print axioms McspLean.theorem_v22_5_separated_linear_log
#print axioms McspLean.theorem_v22_5_formula_dependent_bound
