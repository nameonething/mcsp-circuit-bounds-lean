# Archived Lean source inventory

The nine native extension modules reproduce the cumulative round-four patch. The separate rank-two patch adds 2,883 lines inside the existing `McspLean.WeightedQuadElim` namespace. Its original file is pinned by SHA-256 `f9619f3a3b90c88e43520873910ac00b67bae67bee5709cf5d3560bc30666352`. Its archive patch is `5ca4bfb84ad55415c6918232cc26ed19ae4b1013b4932be5d17a172262db2098`.

Standalone proofs keep the namespaces and declarations used in the manuscript. The only source edit among those copies qualifies `Monograph.OrbitSelector` in `HeaderSelector`. Digests below use UTF-8 with LF line endings. Embedded manuscript sources were compared with their published hashes. The LRAT runner is listed after the theorem modules.

## `McspLean.LiteralRepair`

MCSP-frontier-proofs-and-checks.zip / mcsp-lean-residual-interfaces.patch / McspLean/LiteralRepair.lean.

Integrated SHA-256 `9151323852443614623ec54b45f881709a79fdca99422f386e437a809a650c1f`.

Public theorems (5)

- `McspLean.Repair.sizeLe_project`
- `McspLean.Repair.exact_section`
- `McspLean.Repair.sizeLe_majority`
- `McspLean.Repair.three_probe_section`
- `McspLean.Repair.sizeLe_onRepeatedTag_iff`

## `McspLean.OrthogonalCompletion`

MCSP-frontier-proofs-and-checks.zip / mcsp-lean-residual-interfaces.patch / McspLean/OrthogonalCompletion.lean.

Integrated SHA-256 `c2cb73226ed864c9d9ee2e4ba05c9650f2413e6c28048034bec3f485a18b84f8`.

Public theorems (8)

- `McspLean.OrthogonalCompletion.orthogonal_atom_count`
- `McspLean.OrthogonalCompletion.orthogonal_target_count`
- `McspLean.OrthogonalCompletion.orthogonal_mcsp_count`
- `McspLean.OrthogonalCompletion.unbiased_of_uniform`
- `McspLean.OrthogonalCompletion.low_weight_characters_orthogonal`
- `McspLean.OrthogonalCompletion.masksUpTo_length`
- `McspLean.OrthogonalCompletion.correlated_completion_count`
- `McspLean.OrthogonalCompletion.uniform_marginals_mcsp_count`

## `McspLean.PartialCompletionBounds`

MCSP-frontier-proofs-and-checks.zip / mcsp-lean-residual-interfaces.patch / McspLean/PartialCompletionBounds.lean.

Integrated SHA-256 `674b5d720bf955c923b79a66e08e999a49bea1b4b3b4e70318d3e790a3e14457`.

Public theorems (17)

- `McspLean.Partial.feasible_iff_single_completion`
- `McspLean.Partial.fillWith_completes`
- `McspLean.Partial.complementary_distances`
- `McspLean.Partial.single_default_covers`
- `McspLean.Partial.complementary_defaults_cover`
- `McspLean.Partial.completion_cover_gap_iff`
- `McspLean.Partial.single_default_gap_iff`
- `McspLean.Partial.complementary_defaults_gap_iff`
- `McspLean.Partial.one_hole_two_queries`
- `McspLean.Partial.trialTables_counts`
- `McspLean.Partial.allFunsOn_eq_tapes`
- `McspLean.Partial.independent_fill_counts`
- `McspLean.Partial.fair_tape_gap`
- `McspLean.Partial.fillFromTape_injective`
- `McspLean.Partial.fair_tape_count_upper`
- `McspLean.Partial.fair_tape_sparse_acceptance`
- `McspLean.Partial.fixed_default_one_hole`

## `McspLean.ResidualInterfaces`

MCSP-frontier-proofs-and-checks.zip / mcsp-lean-residual-interfaces.patch / McspLean/ResidualInterfaces.lean.

Integrated SHA-256 `8d6f453916b671fdd57d35aa771258c52d0402730a48e1becacc8eb0776344ba`.

Public theorems (8)

- `McspLean.ResidualInterfaces.allows_actual`
- `McspLean.ResidualInterfaces.visible_row_iff`
- `McspLean.ResidualInterfaces.visible_allows_iff`
- `McspLean.ResidualInterfaces.invisible_allows_iff`
- `McspLean.ResidualInterfaces.gate_allows`
- `McspLean.ResidualInterfaces.one_bit_iff_two_rows`
- `McspLean.ResidualInterfaces.forget_iff_fibers`
- `McspLean.ResidualInterfaces.balanced_subtree`

## `McspLean.RowChoice`

MCSP-frontier-proofs-and-checks.zip / mcsp-lean-residual-interfaces.patch / McspLean/RowChoice.lean.

Integrated SHA-256 `f1e0bca5f852705cf2dbc8ddc59d29cd203727e4a11c16e3422d3d6f5990de19`.

Public theorems (4)

- `McspLean.RowChoice.dictionaries_length`
- `McspLean.RowChoice.matches_count`
- `McspLean.RowChoice.any_cheap_matches`
- `McspLean.RowChoice.legal_implies_cover_floor`

## `McspLean.ScalarIndex`

MCSP-frontier-proofs-and-checks.zip / mcsp-lean-residual-interfaces.patch / McspLean/ScalarIndex.lean.

Integrated SHA-256 `5eb7d736caeb1bf9fc40b87b275b2defe7445e133854b8266743730419f2721b`.

Public theorems (6)

- `McspLean.ScalarIndex.joint_reindex`
- `McspLean.ScalarIndex.joint_reindex_iff`
- `McspLean.ScalarIndex.order_injective`
- `McspLean.ScalarIndex.marker_lower`
- `McspLean.ScalarIndex.cheap_order_count`
- `McspLean.ScalarIndex.named_output_floor`

## `McspLean.SeparatedGap`

MCSP-frontier-proofs-and-checks.zip / mcsp-lean-residual-interfaces.patch / McspLean/SeparatedGap.lean.

Integrated SHA-256 `d78578e6e4a6c256230f66b9f7f2a45c08a8a5d0879bb4c41d109f7734b18df4`.

Public theorems (10)

- `McspLean.Circuit.sizeLe_binaryOp`
- `McspLean.Circuit.sizeLe_xor`
- `McspLean.RectangleGap.fourth_corner`
- `McspLean.RectangleGap.fourth_corner_of_equal_profiles`
- `McspLean.RectangleGap.equal_row_of_cheap_difference`
- `McspLean.RectangleGap.profiles_injective`
- `McspLean.RectangleGap.profiles_count`
- `McspLean.RectangleGap.profiles_feature_bound`
- `McspLean.RectangleGap.separated_pair_sizeLe`
- `McspLean.RectangleGap.fixed_count_3sat_feature_bound`

## `McspLean.TupleCover`

MCSP-frontier-proofs-and-checks.zip / mcsp-lean-residual-interfaces.patch / McspLean/TupleCover.lean.

Integrated SHA-256 `1a360c8b7b99fa39f2752c3975a6731566fdc0f859ade012b48449c3afdc3441`.

Public theorems (6)

- `McspLean.TupleCover.common_subfamily`
- `McspLean.TupleCover.tuple_power_bound`
- `McspLean.TupleCover.exists_half_cover`
- `McspLean.TupleCover.exists_strict_half_cover`
- `McspLean.TupleCover.advice_cover`
- `McspLean.TupleCover.logarithmic_advice`

## `McspLean.WeightedQuadElim`

Master monograph / ranklean/rank-two.patch.

Integrated SHA-256 `309411613235d4fe037bb8f75c976f99c53fd3464fee9aa19ed4b5f0a018ebeb`.

Public theorems (18)

- `McspLean.QuadPoly.RankAtMostTwo.ofAff`
- `McspLean.QuadPoly.RankAtMostTwo.flip`
- `McspLean.QuadPoly.RankAtMostTwo.ofGate`
- `McspLean.QuadPoly.RankAtMostTwo.xorWireConst`
- `McspLean.QuadPoly.RankAtMostTwo.signed`
- `McspLean.RankTwo.Admissible.cons`
- `McspLean.RankTwo.quadDisperser_varCard_lt_of_const`
- `McspLean.RankTwo.quadDisperser_of_hammingDist_lt`
- `McspLean.RankTwo.sharedHe_z_branch`
- `McspLean.RankTwo.q_branch_universal`
- `McspLean.RankTwo.classify_top_gate_consumer`
- `McspLean.RankTwo.minimalSC_goodBranch`
- `McspLean.RankTwo.weighted_quad_elim_bound`
- `McspLean.RankTwo.theorem_quad_disperser_305n`
- `McspLean.RankTwo.theorem_quad_disperser_305n_log`
- `McspLean.RankTwo.theorem_quad_disperser_305n_sizeGe`
- `McspLean.RankTwo.quad_extractor_hamming_ball_305n_log`
- `McspLean.RankTwo.quad_extractor_hamming_ball_305n`

## `McspLean.XorSelector`

MCSP-frontier-proofs-and-checks.zip / mcsp-lean-residual-interfaces.patch / McspLean/XorSelector.lean.

Integrated SHA-256 `079226e8a8385ce8bdfea075cecd1046caba283e5098f911c025831e4f80eec6`.

Public theorems (6)

- `McspLean.XorSelector.split_fixed_false`
- `McspLean.XorSelector.split_fixed_true`
- `McspLean.XorSelector.charged_cofactor`
- `McspLean.XorSelector.split_sizeLe`
- `McspLean.XorSelector.split_costs_gate`
- `McspLean.XorSelector.translations_exact`

## `Monograph.AffineRobust`

MCSP-frontier-proofs-and-checks.zip / record_attempt/AffineRobust.lean.

Integrated SHA-256 `3bdbba8e44237ae05e7acbb901e64dd55e16d688d7ea7a66b0c892b50072cd31`.

Public theorems (8)

- `McspLean.AffineRobust.distance_of_constant_flat`
- `McspLean.AffineRobust.disperser_under_edits`
- `McspLean.AffineRobust.size_bound_from_repo`
- `McspLean.AffineRobust.circuit_distance_of_constant_flats`
- `McspLean.AffineRobust.size_bound_of_constant_flats`
- `McspLean.AffineRobust.distance_from_color_count`
- `McspLean.AffineRobust.size_bound_from_color_count`
- `McspLean.AffineRobust.distance_from_disjoint_constant_flats`

## `Monograph.AnchorRecovery`

SAT-MCSP-proofs-and-checks.zip / records/AnchorRecovery.lean.

Integrated SHA-256 `71918eb4a0f45f8ab186147e91ed730e5cc73a9bfcefc95bf9ec2ac95b5ade4f`.

Public theorems (8)

- `RecordAnchor.oneVertexCover`
- `RecordAnchor.parityCopies_even`
- `RecordAnchor.parityCopies_odd`
- `RecordAnchor.query_fullSeeds`
- `RecordAnchor.target_decrypt`
- `RecordAnchor.other_decrypt`
- `RecordAnchor.query_consistent_iff`
- `RecordAnchor.keyBit_iff_existsProof`

## `Monograph.AntipodalFiber`

Vertex-cover-proofs-and-checks.zip / round7/polarity/AntipodalFiber.lean.

Integrated SHA-256 `2f4695eae8a72587cf614f251deda5c295a0ff9537c8859c27aaa23f5dc82ca5`.

Public theorems (4)

- `AntipodalFiber.classify_exact`
- `AntipodalFiber.valid_iff_forced`
- `AntipodalFiber.forced_cover`
- `AntipodalFiber.exact_subcube`

## `Monograph.Census`

Master monograph / round9/censuslean/Census.lean.

Integrated SHA-256 `f0d879ba9a59d8f1a5436316cc92def827a35a85effb371cf655c9bec2c15573`.

Public theorems (6)

- `BlockCensus.scores_exact`
- `BlockCensus.positive_census`
- `BlockCensus.score_lt_pow`
- `BlockCensus.actual_feasible`
- `BlockCensus.feasible_maximal`
- `BlockCensus.checked_block_exact`

## `Monograph.ComplementaryPairs`

MCSP-frontier-proofs-and-checks.zip / pnp_review/ComplementaryPairs.lean.

Integrated SHA-256 `869a10a12a446473693c2f1d1625a61997b699a73ac9fd9bfca81954e0bc4454`.

Public theorems (8)

- `ComplementaryPairs.width_eq`
- `ComplementaryPairs.pairMap_valid`
- `ComplementaryPairs.pairMap_eval`
- `ComplementaryPairs.pairMap_injective`
- `ComplementaryPairs.constant_on_pairMap`
- `ComplementaryPairs.not_disperser_of_two_mul_le`
- `ComplementaryPairs.constant_flat_at_floor`
- `ComplementaryPairs.conditional_numeric_bound_zero`

## `Monograph.CubicSupport`

MCSP-frontier-proofs-and-checks.zip / disperser/CubicSupport.lean.

Integrated SHA-256 `015f721a4f0bdb74a867fea855c7c326b7e7d11fd52f9800c483adf6e9dd5419`.

Public theorems (7)

- `McspLean.CubicSupport.interpolate_correct`
- `McspLean.CubicSupport.grid_bits_injective`
- `McspLean.CubicSupport.chosen_lifts_extend`
- `McspLean.CubicSupport.eval_pullAffine`
- `McspLean.CubicSupport.chosen_graph_variety`
- `McspLean.CubicSupport.block_domain`
- `McspLean.CubicSupport.two_block_domain`

## `Monograph.CutoffAlgebra`

Circuit-cutoffs-proofs-and-checks.zip / round6/algebra/CutoffAlgebra.lean.

Integrated SHA-256 `777374096d4ae55f6a96c1e912a256336c7ffa7b560efaafedadf4338ed8ebe9`.

Public theorems (27)

- `CutoffAlgebra.powTwo_add`
- `CutoffAlgebra.powTwo_shift`
- `CutoffAlgebra.factor_invariant`
- `CutoffAlgebra.supportProduct_invariant`
- `CutoffAlgebra.localBlock_shift`
- `CutoffAlgebra.localBlock_invariant_iff`
- `CutoffAlgebra.correctedBlock_invariant`
- `CutoffAlgebra.correctedBlock_pin`
- `CutoffAlgebra.envelope_invariant`
- `CutoffAlgebra.Coefficients.eval_add`
- `CutoffAlgebra.Coefficients.eval_translate`
- `CutoffAlgebra.Coefficients.eval_completed`
- `CutoffAlgebra.Coefficients.completed_invariant`
- `CutoffAlgebra.weightedSum_invariant`
- `CutoffAlgebra.packed_shift`
- `CutoffAlgebra.native_pair`
- `CutoffAlgebra.canonicalBase_invariant`
- `CutoffAlgebra.canonical_pair`
- `CutoffAlgebra.exponent_lt`
- `CutoffAlgebra.exponent_injective_at_width`
- `CutoffAlgebra.different_supports_disjoint`
- `CutoffAlgebra.digitChoices_selected`
- `CutoffAlgebra.choice_exists`
- `CutoffAlgebra.exponent_positive`
- `CutoffAlgebra.exponents_nodup`
- `CutoffAlgebra.expanded_supports_disjoint`
- `CutoffAlgebra.supportProduct_expansion`

## `Monograph.EdgeDecoder`

Vertex-cover-proofs-and-checks.zip / round7/polarity/EdgeDecoder.lean.

Integrated SHA-256 `e9a6aa919c1893c898a0b000558c3ca427b555db6674f5a73f7927007719ecfb`.

Public theorems (7)

- `EdgeDecoder.mark_controls`
- `EdgeDecoder.completes_iff`
- `EdgeDecoder.decode_candidate`
- `EdgeDecoder.distinct_candidates`
- `EdgeDecoder.recover_relative`
- `EdgeDecoder.chosen_cover`
- `EdgeDecoder.same_table_fixes_chosen_keys`

## `Monograph.EncodedPair`

SAT-MCSP-proofs-and-checks.zip / native/EncodedPair.lean.

Integrated SHA-256 `6a9a18fabfae7d63c6e2d54a7f8f84c90cd5bf3a9780fa98964a74fa6bedb117`.

Public theorems (13)

- `McspLean.EncodedPair.strict_pair`
- `McspLean.EncodedPair.no_unsatisfiable`
- `McspLean.EncodedPair.yes_satisfiable`
- `McspLean.EncodedPair.opposite_sat`
- `McspLean.EncodedPair.packed_no`
- `McspLean.EncodedPair.packed_yes`
- `McspLean.EncodedPair.first_modulus`
- `McspLean.EncodedPair.translate_points`
- `McspLean.EncodedPair.packSix_flip`
- `McspLean.EncodedPair.project_flip`
- `McspLean.EncodedPair.project_involution`
- `McspLean.EncodedPair.target_translate`
- `McspLean.EncodedPair.all_cutoffs`

## `Monograph.FiveBitPositive`

MCSP-frontier-proofs-and-checks.zip / disperser/FiveBitPositive.lean.

Integrated SHA-256 `2882795bc307a713835bbbda13fe985c415d30952bf3a34a37a55abfd6f0b960`.

Public theorems (5)

- `McspLean.FiveBitPositive.fourteen_force_two`
- `McspLean.FiveBitPositive.passes_extractor`
- `McspLean.FiveBitPositive.passes_disperser`
- `McspLean.FiveBitPositive.trace7_on_addresses`
- `McspLean.FiveBitPositive.trace7_on_inputs`

## `Monograph.FiveBitWitness`

MCSP-frontier-proofs-and-checks.zip / disperser/FiveBitWitness.lean.

Integrated SHA-256 `2038e61ab7d95d3a9ce48e7017ccb49eed133b5808effd2b1683b6001682dd36`.

Public theorems (6)

- `McspLean.FiveBitWitness.mono_size`
- `McspLean.FiveBitWitness.mono_values`
- `McspLean.FiveBitWitness.thin_size`
- `McspLean.FiveBitWitness.thin_ones`
- `McspLean.FiveBitWitness.fails_disperser`
- `McspLean.FiveBitWitness.fails_extractor`

## `Monograph.FractionalAffine`

Master monograph / round11/geometry/FractionalAffine.lean.

Integrated SHA-256 `41ea9554c82bbf26ef6aaca01a183601c4c8179722ddedc843165ff04832ff73`.

Public theorems (7)

- `FractionalAffine.clauses_agree`
- `FractionalAffine.mass_append`
- `FractionalAffine.mass_cut`
- `FractionalAffine.exact_multiplicity`
- `FractionalAffine.swap_zeros`
- `FractionalAffine.short_flat`
- `FractionalAffine.weighted_color`

## `Monograph.GuardProjection`

Master monograph / round11/ordinary/GuardProjection.lean.

Integrated SHA-256 `a2c34bd17942dead0034cf91ac4c6f72e3b25a50c39d8ce22d8b85332c6d5c19`.

Public theorems (5)

- `GuardProjection.small_extension`
- `GuardProjection.tag_present`
- `GuardProjection.decode_label`
- `GuardProjection.sum_scores`
- `GuardProjection.better_default`

## `Monograph.HeaderSelector`

Circuit-cutoffs-proofs-and-checks.zip / round6/pair/lean/HeaderSelector.lean.

Integrated SHA-256 `7a0dbf26447d4a200344c8bd6abceb32f2f5be5656e687acfc0421385856e57a`.

Original SHA-256 `e12c7a2487f8854af22b57cef6b99cd1ac59f65f3d089ae3223a13e38a5270ea`. Only the OrbitSelector import path was qualified.

Public theorems (6)

- `McspLean.HeaderSelector.strict_gap_cutoff`
- `McspLean.HeaderSelector.chooseLarger_gap_correct`
- `McspLean.HeaderSelector.shear_twice`
- `McspLean.HeaderSelector.sizeLe_shear`
- `McspLean.HeaderSelector.withHeader_shear`
- `McspLean.HeaderSelector.public_header_one_gate`

## `Monograph.IntervalPruning`

New integration proof / opposite-order cutoff intervals and sequential deletion.

Integrated SHA-256 `b19767da75cb27acbc13d2e7ecfc755d0127b279b24a4755effa8940d728a119`.

Public theorems (10)

- `McspLean.IntervalPruning.CostInterval.lt_of_before`
- `McspLean.IntervalPruning.true_cost_mem`
- `McspLean.IntervalPruning.budgetInterval_before`
- `McspLean.IntervalPruning.compatibleTest_spec`
- `McspLean.IntervalPruning.compatible_count`
- `McspLean.IntervalPruning.compatible_filter_length`
- `McspLean.IntervalPruning.compatible_count_classes`
- `McspLean.IntervalPruning.exists_excluded_of_long_classes`
- `McspLean.IntervalPruning.delete_one`
- `McspLean.IntervalPruning.sequential_deletion_invariant`

## `Monograph.MaskInfluence`

Master monograph / round11/records/MaskInfluence.lean.

Integrated SHA-256 `49fffe0d131d516db2f405fdbafb920b360aca4c92f0c898738add3319381897`.

Public theorems (5)

- `MaskInfluence.telescopes`
- `MaskInfluence.some_step`
- `MaskInfluence.one_record`
- `MaskInfluence.all_records`
- `MaskInfluence.choose_ciphertext`

## `Monograph.MatchingSwitch`

Vertex-cover-proofs-and-checks.zip / round7/sparse/MatchingSwitch.lean.

Integrated SHA-256 `4c8dbc112cda257189743ecf93b2bbebc8c4aacfc1ccbbb5f7f691c549658e74`.

Public theorems (7)

- `McspLean.MatchingSwitch.forward_backward`
- `McspLean.MatchingSwitch.forward_separation`
- `McspLean.MatchingSwitch.oneBit_loss`
- `McspLean.MatchingSwitch.switched_distance`
- `McspLean.MatchingSwitch.switch_twice`
- `McspLean.MatchingSwitch.switched_inverse`
- `McspLean.MatchingSwitch.source_recovery`

## `Monograph.OrbitSelector`

Circuit-cutoffs-proofs-and-checks.zip / round6/pair/lean/OrbitSelector.lean.

Integrated SHA-256 `ee096691ce375f5bf98d0a6cdc577ab80b32ba5895d273a234f7306290c5320f`.

Public theorems (6)

- `McspLean.OrbitSelector.sameCutoffs_of_projections`
- `McspLean.OrbitSelector.sameCutoffs_of_signedOrbit`
- `McspLean.OrbitSelector.flip_twice`
- `McspLean.OrbitSelector.sameCutoffs_of_flip`
- `McspLean.OrbitSelector.strict_yes_cutoff`
- `McspLean.OrbitSelector.chooseLarger_correct`

## `Monograph.PairPromiseGeometry`

MCSP-frontier-proofs-and-checks.zip / record_attempt/PairPromiseGeometry.lean.

Integrated SHA-256 `84f65ff21503542c350d5a05a44cf97626267254648e37ab85e13719bd2648fc`.

Public theorems (9)

- `McspLean.PairPromiseGeometry.missing_corner_classification`
- `McspLean.PairPromiseGeometry.missing_corner_iff`
- `McspLean.PairPromiseGeometry.varying_center_star_iff`
- `McspLean.PairPromiseGeometry.varying_center_star_dimension_le_one`
- `McspLean.PairPromiseGeometry.independent_coordinates_flat`
- `McspLean.PairPromiseGeometry.ignored_coordinates_conflict`
- `McspLean.PairPromiseGeometry.compatible_gate_surplus`
- `McspLean.PairPromiseGeometry.duplicateWires_valid`
- `McspLean.PairPromiseGeometry.duplicateWires_netV_and_missing_point`

## `Monograph.PolarIdentity`

Master monograph / ranklean/PolarIdentity.lean.

Integrated SHA-256 `f061d48fd8e3c3b96fbe6e49135b78399deb30cf0f2619b18f010cf12bbca611`.

Public theorems (1)

- `McspLean.RankTwo.polarIdentity`

## `Monograph.PotentialBounds`

MCSP-frontier-proofs-and-checks.zip / record_attempt/PotentialBounds.lean.

Integrated SHA-256 `094fd567b5a5ba6946b1bd1a52eb284117afc049d44bd9934939d4fd74a7ec9d`.

Public theorems (5)

- `McspLean.PotentialBounds.revised_cap`
- `McspLean.PotentialBounds.first_version_cap`
- `McspLean.PotentialBounds.optimal_binding_rows`
- `McspLean.PotentialBounds.slack_telescopes`
- `McspLean.PotentialBounds.surplus_identity`

## `Monograph.QuadAffineBridge`

MCSP-frontier-proofs-and-checks.zip / pnp_review/QuadAffineBridge.lean.

Integrated SHA-256 `58e25cc45dd94c0c789d1b28f7647ec70cdecd6a24cf7100fd1e05db8ad70a95`.

Public theorems (4)

- `McspLean.QuadAffineBridge.pack_length`
- `McspLean.QuadAffineBridge.inVariety_pack`
- `McspLean.QuadAffineBridge.varCard_pack_of_definesImage`
- `McspLean.QuadAffineBridge.nonConst_of_extractor_of_definesImage`

## `Monograph.RangePadding`

MCSP-frontier-proofs-and-checks.zip / pnp_review/RangePadding.lean.

Integrated SHA-256 `97675451d37316c4647d6d1553c389b06a95509a6b1470b00a8eede1f7af491e`.

Public theorems (7)

- `McspLean.RangePadding.sizeLe_ignoring_extra_iff`
- `McspLean.RangePadding.universal_gate_budget`
- `McspLean.RangePadding.sizeLe_clip_of_budget`
- `McspLean.RangePadding.sizeLe_cap_iff`
- `McspLean.RangePadding.exact_generator_reduction`
- `McspLean.RangePadding.synthesisBudget_fits`
- `McspLean.RangePadding.exact_generator_ten_extra`

## `Monograph.RowEvidence`

MCSP-frontier-proofs-and-checks.zip / reframing/RowEvidence.lean.

Integrated SHA-256 `a277f28f2a6a055e55b489a09a4fb4a6a0b8c10263c7305d9192bd8192bc5130`.

Public theorems (8)

- `McspLean.RowEvidence.singleton_mismatch_iff`
- `McspLean.RowEvidence.pair_mismatch_iff`
- `McspLean.RowEvidence.antiChecker_iff`
- `McspLean.RowEvidence.antiChecker_length`
- `McspLean.RowEvidence.antiChecker_distinct_rows`
- `McspLean.RowEvidence.class_distinct_rows`
- `McspLean.RowEvidence.representatives_optimal`
- `McspLean.RowEvidence.equality_distinct_rows`

## `Monograph.SeedInvolution`

SAT-MCSP-proofs-and-checks.zip / native/SeedInvolution.lean.

Integrated SHA-256 `f2f1de824cbbdb43037780bc79e3858588a6eb4110de57af9a2880502ccc3a73`.

Public theorems (6)

- `SeedInvolution.involution`
- `SeedInvolution.sameRange`
- `SeedInvolution.sameCounts`
- `SeedInvolution.leadingOne`
- `SeedInvolution.leadingOneHit`
- `SeedInvolution.leadingOneDistance`

## `Monograph.SpoiledLeafMass`

Master monograph / round9/lean/SpoiledLeafMass.lean.

Integrated SHA-256 `4ca9ce3e1cbaa22e67e5de5b07e94b44934eb14c43abed43ebf4d0d215b4b227`.

Public theorems (4)

- `SpoiledLeafMass.partition_mass_le_hamming`
- `SpoiledLeafMass.split_tree_covers`
- `SpoiledLeafMass.finite_truth_table_spoiled_mass`
- `SpoiledLeafMass.sharpness_example`

## `Monograph.VeroneseTransfer`

Master monograph / round10/VeroneseTransfer.lean.

Integrated SHA-256 `c4dc393b4c77f10d9787840cc621a7f019b9393c304b425adf443d528af291ca`.

Public theorems (13)

- `VeroneseTransfer.ends_lt`
- `VeroneseTransfer.all_pairs`
- `VeroneseTransfer.mem_slots`
- `VeroneseTransfer.slots_length`
- `VeroneseTransfer.twice_pairCount`
- `VeroneseTransfer.linearization`
- `VeroneseTransfer.productEq_iff`
- `VeroneseTransfer.affineEq_eval`
- `VeroneseTransfer.liftedEquations_length`
- `VeroneseTransfer.reflection`
- `VeroneseTransfer.colored_zero_iff`
- `VeroneseTransfer.color_bijection`
- `VeroneseTransfer.equation_budget`

## Certificate runner

`scripts/CheckMonographLRAT.lean` reproduces `round7/quadratic/CheckLRAT.lean` in `Vertex-cover-proofs-and-checks.zip`, SHA-256 `54ef115b269ef78de5caedcf548fef0d53c570ad71904e6104c10a096cb04682`. It parses DIMACS and checks an LRAT proof through Lean’s standard library. It is an executable and has no new public theorem declarations.

## Coverage

The listing covers 37 proof-bearing source modules and 290 explicitly declared public theorems. A further 166 private lemmas support those proofs. The separate axiom audit names every public theorem above.

The earlier cumulative patches, duplicate archived dependency trees, signature-only audit scripts and round-eight generator fragment repeat integrated sources. They are represented by the merged files. The round-twelve archive has no additional Lean source module. Third-party source checkouts and binary LRAT payloads remain in their original archives.
