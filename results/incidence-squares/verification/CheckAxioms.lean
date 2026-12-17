import IncidenceSquare

-- Statement and Axiom Verification Harness (62 declarations:
-- 14 core graph/specification declarations + 48 main/supporting theorem declarations)

-- Core graph simplicity, symmetry, connectivity, enumeration, and monotonicity
#check @IncidenceSquare.IncidenceSystem.jEdge_ne
#check @IncidenceSquare.IncidenceSystem.sqEdge_ne
#check @IncidenceSquare.FactorSystem.jEdge_symm
#check @IncidenceSquare.FactorSystem.j_connected
#check @IncidenceSquare.FactorSystem.allVerts_complete
#check @IncidenceSquare.FactorSystem.allVerts_nodup
#check @IncidenceSquare.FactorSystem.allVerts_length
#check @IncidenceSquare.FactorSystem.allSqVerts_complete
#check @IncidenceSquare.FactorSystem.allSqVerts_nodup
#check @IncidenceSquare.FactorSystem.sqMass_initConfig
#check @IncidenceSquare.FactorSystem.fSolvable_mono
#check @IncidenceSquare.allMasks48_nodup
#check @IncidenceSquare.allMasks48_complete
#check @IncidenceSquare.allMasks48_length_le

-- Main theorems and supporting lemmas
#check @IncidenceSquare.grid48_count
#check @IncidenceSquare.grid48_nodup
#check @IncidenceSquare.gridCells_row_degree
#check @IncidenceSquare.gridCells_col_degree
#check @IncidenceSquare.hyperbola48_identity
#check @IncidenceSquare.strict_obstruction_48
#check @IncidenceSquare.baseline_N_lt_pow54
#check @IncidenceSquare.baseline_N_sq_lt_pow127
#check @IncidenceSquare.compact_100_valid
#check @IncidenceSquare.compact_99_fails
#check @IncidenceSquare.uniform_quad_lt_pow_sub1
#check @IncidenceSquare.uniform_nine_sq_lt_pow_add1
#check @IncidenceSquare.half_cover_mask_contains_n
#check @IncidenceSquare.half_cover_mask_nodup
#check @IncidenceSquare.half_cover_mask_in_range
#check @IncidenceSquare.half_cover_mask_half_cover
#check @IncidenceSquare.half_cover_mask_weight_le
#check @IncidenceSquare.IncidenceSystem.rising_edge_R_subset
#check @IncidenceSquare.IncidenceSystem.four_mul_R_le_W
#check @IncidenceSquare.IncidenceSystem.neighbor_of_target_bounds
#check @IncidenceSquare.IncidenceSystem.invariant_step
#check @IncidenceSquare.IncidenceSystem.initConfig_at_origin
#check @IncidenceSquare.IncidenceSystem.initConfig_at_helper
#check @IncidenceSquare.IncidenceSystem.product_unsolvable_of_pile_lt
#check @IncidenceSquare.square48_base_exact_budget_loses
#check @IncidenceSquare.square48_base_plus_one_loses
#check @IncidenceSquare.square48_compact_plus_one_loses
#check @IncidenceSquare.pathPushEnd_eq_div_pow
#check @IncidenceSquare.FactorSystem.fReachable_path_push
#check @IncidenceSquare.FactorSystem.level_project
#check @IncidenceSquare.FactorSystem.factor_internal_solvable
#check @IncidenceSquare.FactorSystem.pole_concentration_s
#check @IncidenceSquare.FactorSystem.pole_concentration_x
#check @IncidenceSquare.FactorSystem.delivery_budget_win
#check @IncidenceSquare.FactorSystem.factor_target_x_solvable
#check @IncidenceSquare.FactorSystem.factor_target_s_solvable
#check @IncidenceSquare.FactorSystem.factor_all_targets_solvable
#check @IncidenceSquare.FactorSystem.factor_lower_bound_s
#check @IncidenceSquare.FactorSystem.general_weighted_incidence_square_disproof
#check @IncidenceSquare.graham_disproved_on_J48_square
#check @IncidenceSquare.dyadic_gridCount_bound
#check @IncidenceSquare.hyperbola_le_gridCells
#check @IncidenceSquare.gridCount_gap_all_ge_48
#check @IncidenceSquare.gridCount_gap_unbounded
#check @IncidenceSquare.uniform_family_disproof_all_ge_48
#check @IncidenceSquare.unbounded_additive_gap_square_disproof
#check @IncidenceSquare.allMasks48_exact_length
#check @IncidenceSquare.graham_disproved_on_J48_compact

-- Axiom closures for all 62 declarations above
#print axioms IncidenceSquare.IncidenceSystem.jEdge_ne
#print axioms IncidenceSquare.IncidenceSystem.sqEdge_ne
#print axioms IncidenceSquare.FactorSystem.jEdge_symm
#print axioms IncidenceSquare.FactorSystem.j_connected
#print axioms IncidenceSquare.FactorSystem.allVerts_complete
#print axioms IncidenceSquare.FactorSystem.allVerts_nodup
#print axioms IncidenceSquare.FactorSystem.allVerts_length
#print axioms IncidenceSquare.FactorSystem.allSqVerts_complete
#print axioms IncidenceSquare.FactorSystem.allSqVerts_nodup
#print axioms IncidenceSquare.FactorSystem.sqMass_initConfig
#print axioms IncidenceSquare.FactorSystem.fSolvable_mono
#print axioms IncidenceSquare.allMasks48_nodup
#print axioms IncidenceSquare.allMasks48_complete
#print axioms IncidenceSquare.allMasks48_length_le
#print axioms IncidenceSquare.grid48_count
#print axioms IncidenceSquare.grid48_nodup
#print axioms IncidenceSquare.gridCells_row_degree
#print axioms IncidenceSquare.gridCells_col_degree
#print axioms IncidenceSquare.hyperbola48_identity
#print axioms IncidenceSquare.strict_obstruction_48
#print axioms IncidenceSquare.baseline_N_lt_pow54
#print axioms IncidenceSquare.baseline_N_sq_lt_pow127
#print axioms IncidenceSquare.compact_100_valid
#print axioms IncidenceSquare.compact_99_fails
#print axioms IncidenceSquare.uniform_quad_lt_pow_sub1
#print axioms IncidenceSquare.uniform_nine_sq_lt_pow_add1
#print axioms IncidenceSquare.half_cover_mask_contains_n
#print axioms IncidenceSquare.half_cover_mask_nodup
#print axioms IncidenceSquare.half_cover_mask_in_range
#print axioms IncidenceSquare.half_cover_mask_half_cover
#print axioms IncidenceSquare.half_cover_mask_weight_le
#print axioms IncidenceSquare.IncidenceSystem.rising_edge_R_subset
#print axioms IncidenceSquare.IncidenceSystem.four_mul_R_le_W
#print axioms IncidenceSquare.IncidenceSystem.neighbor_of_target_bounds
#print axioms IncidenceSquare.IncidenceSystem.invariant_step
#print axioms IncidenceSquare.IncidenceSystem.initConfig_at_origin
#print axioms IncidenceSquare.IncidenceSystem.initConfig_at_helper
#print axioms IncidenceSquare.IncidenceSystem.product_unsolvable_of_pile_lt
#print axioms IncidenceSquare.square48_base_exact_budget_loses
#print axioms IncidenceSquare.square48_base_plus_one_loses
#print axioms IncidenceSquare.square48_compact_plus_one_loses
#print axioms IncidenceSquare.pathPushEnd_eq_div_pow
#print axioms IncidenceSquare.FactorSystem.fReachable_path_push
#print axioms IncidenceSquare.FactorSystem.level_project
#print axioms IncidenceSquare.FactorSystem.factor_internal_solvable
#print axioms IncidenceSquare.FactorSystem.pole_concentration_s
#print axioms IncidenceSquare.FactorSystem.pole_concentration_x
#print axioms IncidenceSquare.FactorSystem.delivery_budget_win
#print axioms IncidenceSquare.FactorSystem.factor_target_x_solvable
#print axioms IncidenceSquare.FactorSystem.factor_target_s_solvable
#print axioms IncidenceSquare.FactorSystem.factor_all_targets_solvable
#print axioms IncidenceSquare.FactorSystem.factor_lower_bound_s
#print axioms IncidenceSquare.FactorSystem.general_weighted_incidence_square_disproof
#print axioms IncidenceSquare.graham_disproved_on_J48_square
#print axioms IncidenceSquare.dyadic_gridCount_bound
#print axioms IncidenceSquare.hyperbola_le_gridCells
#print axioms IncidenceSquare.gridCount_gap_all_ge_48
#print axioms IncidenceSquare.gridCount_gap_unbounded
#print axioms IncidenceSquare.uniform_family_disproof_all_ge_48
#print axioms IncidenceSquare.unbounded_additive_gap_square_disproof
#print axioms IncidenceSquare.allMasks48_exact_length
#print axioms IncidenceSquare.graham_disproved_on_J48_compact
