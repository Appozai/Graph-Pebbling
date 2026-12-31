import PebblingCore
import FanResponse
import SelectedFanOptimality
import FailureCertificates
import FlowAndCuts
import CollectorDecode

/-! ### Paper T3 Axiom Audit
Every exported theorem must depend strictly on `{propext, Classical.choice, Quot.sound}`
with no placeholders, custom axioms, or kernel-bypassing reduction tactics. -/

-- Module 1: PebblingCore
#print axioms PaperT3.Trees.treeVertices_nodup_of_valid
#print axioms PaperT3.Trees.forestVertices_nodup_of_valid
#print axioms PaperT3.Trees.harvestTree_steps_frame
#print axioms PaperT3.Trees.harvestTree_stock_exact
#print axioms PaperT3.Trees.DirectedOptimality.DirectedTreeSteps.transferInitial
#print axioms PaperT3.Trees.DirectedOptimality.DirectedTreeSteps.root_stock_bound
#print axioms PaperT3.Trees.DirectedOptimality.directedTreeExactMaximum

-- Module 2: FanResponse
#print axioms PaperT3.Fan.maxUpTo_upper
#print axioms PaperT3.Fan.maxUpTo_attained
#print axioms PaperT3.Fan.response_mono_budget
#print axioms PaperT3.Fan.childResponse_mono_budget
#print axioms PaperT3.Fan.two_target_leaves_response
#print axioms PaperT3.Fan.nested_two_target_response
#print axioms PaperT3.Fan.fanAllocationOutput_le_response
#print axioms PaperT3.Fan.fanForestOutput_le_childResponse
#print axioms PaperT3.Fan.fanAllocation_attained
#print axioms PaperT3.Fan.fanForestAllocation_attained

-- Module 3: SelectedFanOptimality
#print axioms PaperT3.Fan.physicalTreeStock_correct
#print axioms PaperT3.Fan.SelectedFanRun.project_downstream
#print axioms PaperT3.Fan.SelectedFanRun.feeder_account
#print axioms PaperT3.Fan.selectedFanRun_response_upper
#print axioms PaperT3.Fan.selectedFanRun_response_attained
#print axioms PaperT3.Fan.selectedFanRun_exact_capacity
#print axioms PaperT3.Fan.nested_target_concrete_exact

-- Module 4: FailureCertificates
#print axioms PaperT3.Fan.boundedFailureCertificate_iff_response_zero
#print axioms PaperT3.Fan.encodedPhysicalTrees_mass_le
#print axioms PaperT3.Fan.selectedArchitectureLoses_iff_response_zero
#print axioms PaperT3.Fan.boundedFailureCertificate_iff_selectedArchitectureLoses
#print axioms PaperT3.Fan.physicalArchitectureCertificate_iff_loses
#print axioms PaperT3.Fan.finiteArchitectureCertificates_iff_all_lose
#print axioms PaperT3.Fan.sharedStockFamily_exists_iff

-- Module 5: FlowAndCuts
#print axioms PaperT3.Flow.exists_allocation_iff_cutFeasible
#print axioms PaperT3.Flow.flow_satisfies_cutBounds
#print axioms PaperT3.Flow.exists_integralFlow_of_cutBounds
#print axioms PaperT3.Flow.exists_integralFlow_iff_cutBounds
#print axioms PaperT3.Flow.positive_divergence_has_simple_path_in_base
#print axioms PaperT3.Flow.subtract_simplePath_preserves_balance
#print axioms PaperT3.Flow.exists_simple_unit_fin_path_decomposition

-- Module 6: CollectorDecode
#print axioms PaperT3.Collector.aggregate_cut_capacity_ge
#print axioms PaperT3.Collector.typedCutCapacity_eq_packetCut
#print axioms PaperT3.Collector.singleSourceNetworkFlow_implies_cutBound
#print axioms PaperT3.Collector.typedRouteFan_networkFlow
#print axioms PaperT3.Collector.typedRouteFan_of_supportPhysicalPaths
#print axioms PaperT3.Collector.decode_output_chain
#print axioms PaperT3.Collector.decode_source_chain
#print axioms PaperT3.Collector.singleSourceFlow_to_supportPhysicalPathFan
#print axioms PaperT3.Collector.singleSourceCutBound_to_supportPhysicalPathFan
#print axioms PaperT3.Collector.singleSourceCutBound_iff_physicalPathFan
