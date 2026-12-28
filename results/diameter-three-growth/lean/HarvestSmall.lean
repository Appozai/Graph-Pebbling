import HarvestCases
open GraphPebbling.Core
namespace TriGrowth.Small
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {k : Nat} {B C D : Board (TkVert k)} {x y t : TkVert k} {m n : Nat}

theorem improved (hk : 8 ≤ k) : piK (TkGraph k) (connected (by omega)) 1 ≤ 4*k+8 := by
  apply piK_le_of_upper;intro r C m
  apply Classical.byContradiction;intro miss
  have := all_roots hk (t:=r) (C:=C) miss;omega

theorem witness34 :
    let G := TkGraph 8
    let c := connected (k:=8) (by decide)
    G.order=34 ∧ HasDiam G 3 ∧ piK G c 1 ≤ 40 ∧ 57 ≤ piK G c 3 ∧
      piK G c 1 + 16 < piK G c 3 ∧
      (piK G c 1 + 9 ≤ piK G c 2 ∨ piK G c 2 + 9 ≤ piK G c 3) := by
  have a : piK (TkGraph 8) (connected (by decide)) 1 ≤ 40 := improved (k:=8) (by decide)
  have b : 56 < piK (TkGraph 8) (connected (by decide)) 3 := lower (k:=8) (by decide)
  refine ⟨TkGraph_order 8,diameter (by decide),a,b,?_,?_⟩ <;> omega

theorem gap_family (r : Nat) :
    ∃ k, ∃ hk : 1 ≤ k, (TkGraph k).order=34+12*r ∧ HasDiam (TkGraph k) 3 ∧
      piK (TkGraph k) (connected hk) 1 + 8*(r+2)+r <
        piK (TkGraph k) (connected hk) (r+3) := by
  let u := 8+3*r
  have hu : 8 ≤ u := by unfold u;omega
  have hp : 1 ≤ u := by omega
  refine ⟨u,hp,by rw [TkGraph_order];unfold u;omega,diameter hp,?_⟩
  have a := improved hu
  have b := lower hp
  rw [show u/3+1=r+3 by unfold u;omega] at b
  have : u=8+3*r := rfl
  omega
end TriGrowth.Small
