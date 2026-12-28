import G10Root0
import G10Root1
import G10Root4
import G10Root6
import G10Root8
open GraphPebbling.Core Prepub.GateSharp Prepub.GateRow
namespace Prepub.Returned

theorem g10_all (r : X) : P r ≤ 12 :=
  cases10 (Q:=fun i => P i ≤ 12) r Root0.upper Root1.upper G10_diam3_root2_le_12
    G10_diam3_root3_le_12 Root4.upper G10_diam3_root5_le_12 Root6.upper
    G10_diam3_root7_le_12 Root8.upper G10_diam3_root9_le_12

theorem g10_exact : P 0 = 12 ∧ piK g conn 1 = 12 := by
  have low : 12 ≤ P 0 := g10_lower (t:=1) (by decide)
  have upper : piK g conn 1 ≤ 12 := by
    apply piK_le_of_upper
    intro r C big
    exact (piRooted_spec g conn r 1).1 C (Nat.le_trans (g10_all r) big)
  have mid : P 0 ≤ piK g conn 1 := piRooted_le_piK g conn 0 1
  omega

theorem g10_gap : ¬ Certificate g 0 (piK g conn 1) :=
  G10_diam3_no_cert_of_le_12 (Nat.le_of_eq g10_exact.2)

end Prepub.Returned
