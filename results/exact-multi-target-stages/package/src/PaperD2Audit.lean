import PaperD2.Basic
import PaperD2.Allocation
import PaperD2.LibraryBounds
import PaperD2.SinkBounds
import PaperD2.WordReachability

/-! Axiom audit for every headline theorem in Paper D2. -/

#print axioms PaperD2.steps_add_reserve
#print axioms PaperD2.steps_monotone
#print axioms PaperD2.mass_steps_exact
#print axioms PaperD2.pushConfig_steps

#print axioms PaperD2.supplied_schedules_compose
#print axioms PaperD2.traceTokenAncestry
#print axioms PaperD2.traceSelectsOutputTokens
#print axioms PaperD2.unitDemand_is_minimal
#print axioms PaperD2.minimalDemand_target_coord
#print axioms PaperD2.minimalDemand_eq_unit_of_pos
#print axioms PaperD2.exists_minimal_demand_below
#print axioms PaperD2.multioutput_allocation_necessity
#print axioms PaperD2.allocation_sufficiency
#print axioms PaperD2.multioutput_allocation_iff
#print axioms PaperD2.allocation_token_necessity
#print axioms PaperD2.multioutput_zero_demand

#print axioms PaperD2.exists_substock_of_mass
#print axioms PaperD2.universalAtMass_reaches_of_ge
#print axioms PaperD2.minimalDemand_mass_le_of_universalAtMass
#print axioms PaperD2.finiteMassLibrary_complete
#print axioms PaperD2.exists_exactMass_substocks
#print axioms PaperD2.canReachK_add
#print axioms PaperD2.canReachK_of_universalAtMass_mul
#print axioms PaperD2.canReachK_of_supportedAtMass_mul

#print axioms PaperD2.stepAvoidsSink_move_iff
#print axioms PaperD2.exists_sinkSteps_first_hit
#print axioms PaperD2.minimalDemand_has_sink_witness
#print axioms PaperD2.sinkDemandPacking_has_sinkSteps
#print axioms PaperD2.canReachK_iff_sinkDemandPacking
#print axioms PaperD2.h_t_canReachK
#print axioms PaperD2.canReachK_le_h_t
#print axioms PaperD2.h_t_ge_mass_div_of_universalAtMass
#print axioms PaperD2.h_t_add_sinkStock
#print axioms PaperD2.cappedDelivery_unsaturated_exact
#print axioms PaperD2.cappedDelivery_saturated_lower
#print axioms PaperD2.cappedDelivery_reuse_from_saturation
#print axioms PaperD2.cappedDelivery_interval
#print axioms PaperD2.cappedDelivery_interval_exact

#print axioms PaperD2.firstFibreStage_iff_allocation
#print axioms PaperD2.secondFibreStage_iff_allocation
#print axioms PaperD2.firstInterleaving_iff_fibre_traces
#print axioms PaperD2.secondInterleaving_iff_fibre_traces
#print axioms PaperD2.firstInterleavedStage_iff_allocation
#print axioms PaperD2.secondInterleavedStage_iff_allocation
#print axioms PaperD2.interleavedWordActual_iff_allocation
#print axioms PaperD2.interleavedWordActual_realizes
#print axioms PaperD2.interleavedWordTrace_to_actual
#print axioms PaperD2.interleavedWordTrace_to_allocation
#print axioms PaperD2.interleavedWordTrace_allocation_iff
#print axioms PaperD2.interleavedWordTrace_canReachK_iff
#print axioms PaperD2.interleavedWordTrace_nil_iff
#print axioms PaperD2.interleavedWordTrace_forget
