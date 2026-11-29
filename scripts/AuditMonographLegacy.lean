import Monograph.Legacy

/-!
# Monograph theorem axiom audit

Each explicitly declared public theorem from the imported archival modules is listed below.
For `WeightedQuadElim` the list covers the archived rank-two extension.
Run `lake env lean scripts/AuditMonographLegacy.lean`.
-/

-- McspLean.LiteralRepair
#print axioms McspLean.Repair.sizeLe_project
#print axioms McspLean.Repair.exact_section
#print axioms McspLean.Repair.sizeLe_majority
#print axioms McspLean.Repair.three_probe_section
#print axioms McspLean.Repair.sizeLe_onRepeatedTag_iff

-- McspLean.OrthogonalCompletion
#print axioms McspLean.OrthogonalCompletion.orthogonal_atom_count
#print axioms McspLean.OrthogonalCompletion.orthogonal_target_count
#print axioms McspLean.OrthogonalCompletion.orthogonal_mcsp_count
#print axioms McspLean.OrthogonalCompletion.unbiased_of_uniform
#print axioms McspLean.OrthogonalCompletion.low_weight_characters_orthogonal
#print axioms McspLean.OrthogonalCompletion.masksUpTo_length
#print axioms McspLean.OrthogonalCompletion.correlated_completion_count
#print axioms McspLean.OrthogonalCompletion.uniform_marginals_mcsp_count

-- McspLean.PartialCompletionBounds
#print axioms McspLean.Partial.feasible_iff_single_completion
#print axioms McspLean.Partial.fillWith_completes
#print axioms McspLean.Partial.complementary_distances
#print axioms McspLean.Partial.single_default_covers
#print axioms McspLean.Partial.complementary_defaults_cover
#print axioms McspLean.Partial.completion_cover_gap_iff
#print axioms McspLean.Partial.single_default_gap_iff
#print axioms McspLean.Partial.complementary_defaults_gap_iff
#print axioms McspLean.Partial.one_hole_two_queries
#print axioms McspLean.Partial.trialTables_counts
#print axioms McspLean.Partial.allFunsOn_eq_tapes
#print axioms McspLean.Partial.independent_fill_counts
#print axioms McspLean.Partial.fair_tape_gap
#print axioms McspLean.Partial.fillFromTape_injective
#print axioms McspLean.Partial.fair_tape_count_upper
#print axioms McspLean.Partial.fair_tape_sparse_acceptance
#print axioms McspLean.Partial.fixed_default_one_hole

-- McspLean.ResidualInterfaces
#print axioms McspLean.ResidualInterfaces.allows_actual
#print axioms McspLean.ResidualInterfaces.visible_row_iff
#print axioms McspLean.ResidualInterfaces.visible_allows_iff
#print axioms McspLean.ResidualInterfaces.invisible_allows_iff
#print axioms McspLean.ResidualInterfaces.gate_allows
#print axioms McspLean.ResidualInterfaces.one_bit_iff_two_rows
#print axioms McspLean.ResidualInterfaces.forget_iff_fibers
#print axioms McspLean.ResidualInterfaces.balanced_subtree

-- McspLean.RowChoice
#print axioms McspLean.RowChoice.dictionaries_length
#print axioms McspLean.RowChoice.matches_count
#print axioms McspLean.RowChoice.any_cheap_matches
#print axioms McspLean.RowChoice.legal_implies_cover_floor

-- McspLean.ScalarIndex
#print axioms McspLean.ScalarIndex.joint_reindex
#print axioms McspLean.ScalarIndex.joint_reindex_iff
#print axioms McspLean.ScalarIndex.order_injective
#print axioms McspLean.ScalarIndex.marker_lower
#print axioms McspLean.ScalarIndex.cheap_order_count
#print axioms McspLean.ScalarIndex.named_output_floor

-- McspLean.SeparatedGap
#print axioms McspLean.Circuit.sizeLe_binaryOp
#print axioms McspLean.Circuit.sizeLe_xor
#print axioms McspLean.RectangleGap.fourth_corner
#print axioms McspLean.RectangleGap.fourth_corner_of_equal_profiles
#print axioms McspLean.RectangleGap.equal_row_of_cheap_difference
#print axioms McspLean.RectangleGap.profiles_injective
#print axioms McspLean.RectangleGap.profiles_count
#print axioms McspLean.RectangleGap.profiles_feature_bound
#print axioms McspLean.RectangleGap.separated_pair_sizeLe
#print axioms McspLean.RectangleGap.fixed_count_3sat_feature_bound

-- McspLean.TupleCover
#print axioms McspLean.TupleCover.common_subfamily
#print axioms McspLean.TupleCover.tuple_power_bound
#print axioms McspLean.TupleCover.exists_half_cover
#print axioms McspLean.TupleCover.exists_strict_half_cover
#print axioms McspLean.TupleCover.advice_cover
#print axioms McspLean.TupleCover.logarithmic_advice

-- McspLean.WeightedQuadElim
#print axioms McspLean.QuadPoly.RankAtMostTwo.ofAff
#print axioms McspLean.QuadPoly.RankAtMostTwo.flip
#print axioms McspLean.QuadPoly.RankAtMostTwo.ofGate
#print axioms McspLean.QuadPoly.RankAtMostTwo.xorWireConst
#print axioms McspLean.QuadPoly.RankAtMostTwo.signed
#print axioms McspLean.RankTwo.Admissible.cons
#print axioms McspLean.RankTwo.quadDisperser_varCard_lt_of_const
#print axioms McspLean.RankTwo.quadDisperser_of_hammingDist_lt
#print axioms McspLean.RankTwo.sharedHe_z_branch
#print axioms McspLean.RankTwo.q_branch_universal
#print axioms McspLean.RankTwo.classify_top_gate_consumer
#print axioms McspLean.RankTwo.minimalSC_goodBranch
#print axioms McspLean.RankTwo.weighted_quad_elim_bound
#print axioms McspLean.RankTwo.theorem_quad_disperser_305n
#print axioms McspLean.RankTwo.theorem_quad_disperser_305n_log
#print axioms McspLean.RankTwo.theorem_quad_disperser_305n_sizeGe
#print axioms McspLean.RankTwo.quad_extractor_hamming_ball_305n_log
#print axioms McspLean.RankTwo.quad_extractor_hamming_ball_305n

-- McspLean.XorSelector
#print axioms McspLean.XorSelector.split_fixed_false
#print axioms McspLean.XorSelector.split_fixed_true
#print axioms McspLean.XorSelector.charged_cofactor
#print axioms McspLean.XorSelector.split_sizeLe
#print axioms McspLean.XorSelector.split_costs_gate
#print axioms McspLean.XorSelector.translations_exact

-- Monograph.AffineRobust
#print axioms McspLean.AffineRobust.distance_of_constant_flat
#print axioms McspLean.AffineRobust.disperser_under_edits
#print axioms McspLean.AffineRobust.size_bound_from_repo
#print axioms McspLean.AffineRobust.circuit_distance_of_constant_flats
#print axioms McspLean.AffineRobust.size_bound_of_constant_flats
#print axioms McspLean.AffineRobust.distance_from_color_count
#print axioms McspLean.AffineRobust.size_bound_from_color_count
#print axioms McspLean.AffineRobust.distance_from_disjoint_constant_flats

-- Monograph.AnchorRecovery
#print axioms RecordAnchor.oneVertexCover
#print axioms RecordAnchor.parityCopies_even
#print axioms RecordAnchor.parityCopies_odd
#print axioms RecordAnchor.query_fullSeeds
#print axioms RecordAnchor.target_decrypt
#print axioms RecordAnchor.other_decrypt
#print axioms RecordAnchor.query_consistent_iff
#print axioms RecordAnchor.keyBit_iff_existsProof

-- Monograph.AntipodalFiber
#print axioms AntipodalFiber.classify_exact
#print axioms AntipodalFiber.valid_iff_forced
#print axioms AntipodalFiber.forced_cover
#print axioms AntipodalFiber.exact_subcube

-- Monograph.Census
#print axioms BlockCensus.scores_exact
#print axioms BlockCensus.positive_census
#print axioms BlockCensus.score_lt_pow
#print axioms BlockCensus.actual_feasible
#print axioms BlockCensus.feasible_maximal
#print axioms BlockCensus.checked_block_exact

-- Monograph.ComplementaryPairs
#print axioms ComplementaryPairs.width_eq
#print axioms ComplementaryPairs.pairMap_valid
#print axioms ComplementaryPairs.pairMap_eval
#print axioms ComplementaryPairs.pairMap_injective
#print axioms ComplementaryPairs.constant_on_pairMap
#print axioms ComplementaryPairs.not_disperser_of_two_mul_le
#print axioms ComplementaryPairs.constant_flat_at_floor
#print axioms ComplementaryPairs.conditional_numeric_bound_zero

-- Monograph.CubicSupport
#print axioms McspLean.CubicSupport.interpolate_correct
#print axioms McspLean.CubicSupport.grid_bits_injective
#print axioms McspLean.CubicSupport.chosen_lifts_extend
#print axioms McspLean.CubicSupport.eval_pullAffine
#print axioms McspLean.CubicSupport.chosen_graph_variety
#print axioms McspLean.CubicSupport.block_domain
#print axioms McspLean.CubicSupport.two_block_domain

-- Monograph.CutoffAlgebra
#print axioms CutoffAlgebra.powTwo_add
#print axioms CutoffAlgebra.powTwo_shift
#print axioms CutoffAlgebra.factor_invariant
#print axioms CutoffAlgebra.supportProduct_invariant
#print axioms CutoffAlgebra.localBlock_shift
#print axioms CutoffAlgebra.localBlock_invariant_iff
#print axioms CutoffAlgebra.correctedBlock_invariant
#print axioms CutoffAlgebra.correctedBlock_pin
#print axioms CutoffAlgebra.envelope_invariant
#print axioms CutoffAlgebra.Coefficients.eval_add
#print axioms CutoffAlgebra.Coefficients.eval_translate
#print axioms CutoffAlgebra.Coefficients.eval_completed
#print axioms CutoffAlgebra.Coefficients.completed_invariant
#print axioms CutoffAlgebra.weightedSum_invariant
#print axioms CutoffAlgebra.packed_shift
#print axioms CutoffAlgebra.native_pair
#print axioms CutoffAlgebra.canonicalBase_invariant
#print axioms CutoffAlgebra.canonical_pair
#print axioms CutoffAlgebra.exponent_lt
#print axioms CutoffAlgebra.exponent_injective_at_width
#print axioms CutoffAlgebra.different_supports_disjoint
#print axioms CutoffAlgebra.digitChoices_selected
#print axioms CutoffAlgebra.choice_exists
#print axioms CutoffAlgebra.exponent_positive
#print axioms CutoffAlgebra.exponents_nodup
#print axioms CutoffAlgebra.expanded_supports_disjoint
#print axioms CutoffAlgebra.supportProduct_expansion

-- Monograph.EdgeDecoder
#print axioms EdgeDecoder.mark_controls
#print axioms EdgeDecoder.completes_iff
#print axioms EdgeDecoder.decode_candidate
#print axioms EdgeDecoder.distinct_candidates
#print axioms EdgeDecoder.recover_relative
#print axioms EdgeDecoder.chosen_cover
#print axioms EdgeDecoder.same_table_fixes_chosen_keys

-- Monograph.EncodedPair
#print axioms McspLean.EncodedPair.strict_pair
#print axioms McspLean.EncodedPair.no_unsatisfiable
#print axioms McspLean.EncodedPair.yes_satisfiable
#print axioms McspLean.EncodedPair.opposite_sat
#print axioms McspLean.EncodedPair.packed_no
#print axioms McspLean.EncodedPair.packed_yes
#print axioms McspLean.EncodedPair.first_modulus
#print axioms McspLean.EncodedPair.translate_points
#print axioms McspLean.EncodedPair.packSix_flip
#print axioms McspLean.EncodedPair.project_flip
#print axioms McspLean.EncodedPair.project_involution
#print axioms McspLean.EncodedPair.target_translate
#print axioms McspLean.EncodedPair.all_cutoffs

-- Monograph.FiveBitPositive
#print axioms McspLean.FiveBitPositive.fourteen_force_two
#print axioms McspLean.FiveBitPositive.passes_extractor
#print axioms McspLean.FiveBitPositive.passes_disperser
#print axioms McspLean.FiveBitPositive.trace7_on_addresses
#print axioms McspLean.FiveBitPositive.trace7_on_inputs

-- Monograph.FiveBitWitness
#print axioms McspLean.FiveBitWitness.mono_size
#print axioms McspLean.FiveBitWitness.mono_values
#print axioms McspLean.FiveBitWitness.thin_size
#print axioms McspLean.FiveBitWitness.thin_ones
#print axioms McspLean.FiveBitWitness.fails_disperser
#print axioms McspLean.FiveBitWitness.fails_extractor

-- Monograph.FractionalAffine
#print axioms FractionalAffine.clauses_agree
#print axioms FractionalAffine.mass_append
#print axioms FractionalAffine.mass_cut
#print axioms FractionalAffine.exact_multiplicity
#print axioms FractionalAffine.swap_zeros
#print axioms FractionalAffine.short_flat
#print axioms FractionalAffine.weighted_color

-- Monograph.GuardProjection
#print axioms GuardProjection.small_extension
#print axioms GuardProjection.tag_present
#print axioms GuardProjection.decode_label
#print axioms GuardProjection.sum_scores
#print axioms GuardProjection.better_default

-- Monograph.HeaderSelector
#print axioms McspLean.HeaderSelector.strict_gap_cutoff
#print axioms McspLean.HeaderSelector.chooseLarger_gap_correct
#print axioms McspLean.HeaderSelector.shear_twice
#print axioms McspLean.HeaderSelector.sizeLe_shear
#print axioms McspLean.HeaderSelector.withHeader_shear
#print axioms McspLean.HeaderSelector.public_header_one_gate

-- Monograph.IntervalPruning
#print axioms McspLean.IntervalPruning.CostInterval.lt_of_before
#print axioms McspLean.IntervalPruning.true_cost_mem
#print axioms McspLean.IntervalPruning.budgetInterval_before
#print axioms McspLean.IntervalPruning.compatibleTest_spec
#print axioms McspLean.IntervalPruning.compatible_count
#print axioms McspLean.IntervalPruning.compatible_filter_length
#print axioms McspLean.IntervalPruning.compatible_count_classes
#print axioms McspLean.IntervalPruning.exists_excluded_of_long_classes
#print axioms McspLean.IntervalPruning.delete_one
#print axioms McspLean.IntervalPruning.sequential_deletion_invariant

-- Monograph.MaskInfluence
#print axioms MaskInfluence.telescopes
#print axioms MaskInfluence.some_step
#print axioms MaskInfluence.one_record
#print axioms MaskInfluence.all_records
#print axioms MaskInfluence.choose_ciphertext

-- Monograph.MatchingSwitch
#print axioms McspLean.MatchingSwitch.forward_backward
#print axioms McspLean.MatchingSwitch.forward_separation
#print axioms McspLean.MatchingSwitch.oneBit_loss
#print axioms McspLean.MatchingSwitch.switched_distance
#print axioms McspLean.MatchingSwitch.switch_twice
#print axioms McspLean.MatchingSwitch.switched_inverse
#print axioms McspLean.MatchingSwitch.source_recovery

-- Monograph.OrbitSelector
#print axioms McspLean.OrbitSelector.sameCutoffs_of_projections
#print axioms McspLean.OrbitSelector.sameCutoffs_of_signedOrbit
#print axioms McspLean.OrbitSelector.flip_twice
#print axioms McspLean.OrbitSelector.sameCutoffs_of_flip
#print axioms McspLean.OrbitSelector.strict_yes_cutoff
#print axioms McspLean.OrbitSelector.chooseLarger_correct

-- Monograph.PairPromiseGeometry
#print axioms McspLean.PairPromiseGeometry.missing_corner_classification
#print axioms McspLean.PairPromiseGeometry.missing_corner_iff
#print axioms McspLean.PairPromiseGeometry.varying_center_star_iff
#print axioms McspLean.PairPromiseGeometry.varying_center_star_dimension_le_one
#print axioms McspLean.PairPromiseGeometry.independent_coordinates_flat
#print axioms McspLean.PairPromiseGeometry.ignored_coordinates_conflict
#print axioms McspLean.PairPromiseGeometry.compatible_gate_surplus
#print axioms McspLean.PairPromiseGeometry.duplicateWires_valid
#print axioms McspLean.PairPromiseGeometry.duplicateWires_netV_and_missing_point

-- Monograph.PolarIdentity
#print axioms McspLean.RankTwo.polarIdentity

-- Monograph.PotentialBounds
#print axioms McspLean.PotentialBounds.revised_cap
#print axioms McspLean.PotentialBounds.first_version_cap
#print axioms McspLean.PotentialBounds.optimal_binding_rows
#print axioms McspLean.PotentialBounds.slack_telescopes
#print axioms McspLean.PotentialBounds.surplus_identity

-- Monograph.QuadAffineBridge
#print axioms McspLean.QuadAffineBridge.pack_length
#print axioms McspLean.QuadAffineBridge.inVariety_pack
#print axioms McspLean.QuadAffineBridge.varCard_pack_of_definesImage
#print axioms McspLean.QuadAffineBridge.nonConst_of_extractor_of_definesImage

-- Monograph.RangePadding
#print axioms McspLean.RangePadding.sizeLe_ignoring_extra_iff
#print axioms McspLean.RangePadding.universal_gate_budget
#print axioms McspLean.RangePadding.sizeLe_clip_of_budget
#print axioms McspLean.RangePadding.sizeLe_cap_iff
#print axioms McspLean.RangePadding.exact_generator_reduction
#print axioms McspLean.RangePadding.synthesisBudget_fits
#print axioms McspLean.RangePadding.exact_generator_ten_extra

-- Monograph.RowEvidence
#print axioms McspLean.RowEvidence.singleton_mismatch_iff
#print axioms McspLean.RowEvidence.pair_mismatch_iff
#print axioms McspLean.RowEvidence.antiChecker_iff
#print axioms McspLean.RowEvidence.antiChecker_length
#print axioms McspLean.RowEvidence.antiChecker_distinct_rows
#print axioms McspLean.RowEvidence.class_distinct_rows
#print axioms McspLean.RowEvidence.representatives_optimal
#print axioms McspLean.RowEvidence.equality_distinct_rows

-- Monograph.SeedInvolution
#print axioms SeedInvolution.involution
#print axioms SeedInvolution.sameRange
#print axioms SeedInvolution.sameCounts
#print axioms SeedInvolution.leadingOne
#print axioms SeedInvolution.leadingOneHit
#print axioms SeedInvolution.leadingOneDistance

-- Monograph.SpoiledLeafMass
#print axioms SpoiledLeafMass.partition_mass_le_hamming
#print axioms SpoiledLeafMass.split_tree_covers
#print axioms SpoiledLeafMass.finite_truth_table_spoiled_mass
#print axioms SpoiledLeafMass.sharpness_example

-- Monograph.VeroneseTransfer
#print axioms VeroneseTransfer.ends_lt
#print axioms VeroneseTransfer.all_pairs
#print axioms VeroneseTransfer.mem_slots
#print axioms VeroneseTransfer.slots_length
#print axioms VeroneseTransfer.twice_pairCount
#print axioms VeroneseTransfer.linearization
#print axioms VeroneseTransfer.productEq_iff
#print axioms VeroneseTransfer.affineEq_eval
#print axioms VeroneseTransfer.liftedEquations_length
#print axioms VeroneseTransfer.reflection
#print axioms VeroneseTransfer.colored_zero_iff
#print axioms VeroneseTransfer.color_bijection
#print axioms VeroneseTransfer.equation_budget
