import PaperD3.Network
import PaperD3.Compression
import PaperD3.Bounds

/-! Axiom audit for every headline theorem in Paper D3. -/

#print axioms PaperD3.SPNet.Valid.source_ne_sink
#print axioms PaperD3.SPNet.Valid.two_le_minPathCost
#print axioms PaperD3.SPNet.Valid.minPathCost_le_arcProduct
#print axioms PaperD3.SPNet.Valid.exists_minPath
#print axioms PaperD3.SPNet.minPathCost_le_of_path
#print axioms PaperD3.SPNet.parallel_trace_split
#print axioms PaperD3.SPNet.series_trace_split
#print axioms PaperD3.SPNet.delivers_iff_demand_le

#print axioms PaperD3.CompressedCurve.evalFast_eq_eval
#print axioms PaperD3.CompressedCurve.sum_mergeSeq_eq_inf
#print axioms PaperD3.CompressedCurve.eval_mergeCurve_exact
#print axioms PaperD3.CompressedCurve.countLE_spec
#print axioms PaperD3.CompressedCurve.series_intermediate_count_le
#print axioms PaperD3.CompressedCurve.compressNet_wellFormed
#print axioms PaperD3.CompressedCurve.compressNet_eval
#print axioms PaperD3.CompressedCurve.compressNet_evalFast
#print axioms PaperD3.CompressedCurve.compressNet_mid_length_le_seriesCount
#print axioms PaperD3.CompressedCurve.compressNet_tail_eq_minPathCost
#print axioms PaperD3.CompressedCurve.compressNet_zeros_le_totalInternalStock
#print axioms PaperD3.CompressedCurve.demand_convex
#print axioms PaperD3.CompressedCurve.demand_le_mul_minPathCost
#print axioms PaperD3.CompressedCurve.delivers_iff_compressNet

#print axioms PaperD3.sharpFamily_valid
#print axioms PaperD3.sharpFamily_seriesCount
#print axioms PaperD3.sharpFamily_compress
#print axioms PaperD3.sharpFamily_mid_length_eq_seriesCount
#print axioms PaperD3.threeEdgePath_valid
#print axioms PaperD3.threeEdgePath_compress
#print axioms PaperD3.threeEdgePath_demands
#print axioms PaperD3.demand_antitone_stock
#print axioms PaperD3.demand_interval_bounds
#print axioms PaperD3.capEval_eq_some_iff
#print axioms PaperD3.capEval_eq_none_iff
#print axioms PaperD3.truncProfile_getElem?_eq_capEval
#print axioms PaperD3.truncProfile_length_le
#print axioms PaperD3.totalMidStored_le
#print axioms PaperD3.totalNodeWork_le_four_mul_sq
#print axioms PaperD3.maxDeliverable_spec
#print axioms PaperD3.embedded_sp_steps_lift
#print axioms PaperD3.k3_ambient_separation
