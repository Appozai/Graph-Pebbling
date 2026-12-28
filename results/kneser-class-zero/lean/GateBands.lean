import GateBand
namespace Prepub.K94.Packing
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000
def band0 : Band w0 := band data0 cert0 ok0 125 (by unfold disj; decide) (by decide)
def band1 : Band w1 := band data1 cert1 ok1 124 (by unfold disj; decide) (by decide)
def band2 : Band w2 := band data2 cert2 ok2 119 (by unfold disj; decide) (by decide)
def band3 : Band w3 := band data3 cert3 ok3 104 (by unfold disj; decide) (by decide)
def band4 : Band w4 := band data4 cert4 ok4 69 (by unfold disj; decide) (by decide)
end Prepub.K94.Packing
