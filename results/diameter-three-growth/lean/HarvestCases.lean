import HarvestCount
open GraphPebbling.Core
namespace TriGrowth.Small
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {k : Nat} {B C D : Board (TkVert k)} {x y t : TkVert k} {m n : Nat}

theorem at_a (hk : 8 ≤ k) (fail : ¬Solves (TkGraph k) C .a) :
    mass (TkGraph k) C ≤ 4*k+7 := by
  have a := cap_zero fail (here _ _)
  have p (j) := gate_bound fail j (.inr True.intro)
  by_cases active : ∃ j, 0 < C (.g j)
  · obtain ⟨j,b⟩ := active
    have m := gate_count C j (fun i => (p i).1)
    obtain ⟨u,w⟩ := p j
    unfold uj at u;unfold wj at w;unfold shortfall emptyBit at m
    omega
  have g (j) : C (.g j)=0 := Nat.eq_zero_of_not_pos (fun b => active ⟨j,b⟩)
  have z := cap (by omega : 1 ≤ k) fail (include_back (gather_z C))
  have w (i) := cap (by omega : 1 ≤ k) fail (include_back (gather_w C i))
  have h : W C ≤ 7 := by have := w ⟨0,by omega⟩;unfold wj at this;omega
  have b := mid_count C (by intro i;have := (p i).1;omega) hk z
  have e := side_count C w h
  have f : total (List.finRange k) (fun i => C (.g i)+C (.u i)+C (.w i)+C (.x i)) ≤
      total (List.finRange k) (fun i => 1+rows C i+cols C i) := by
    apply total_le_total;intro i _;rw [g i];unfold rows cols;omega
  rw [total_add _ (fun i => 1+rows C i) (cols C),total_add _ (fun _ => 1) (rows C),total_const,List.length_finRange,Nat.mul_one] at f
  rw [mass_eq];omega

theorem at_g (j : Fin k) (fail : ¬Solves (TkGraph k) C (.g j)) :
    mass (TkGraph k) C ≤ 4*k+7 := by
  have lo (i : Fin k) : C (.g i)+uj C i/2 ≤ 1 := by
    apply (gate_bound fail i ?_).1
    by_cases e : i=j
    · exact .inl (congrArg _ e)
    exact .inr e
  have m := gate_count C j lo
  have a := near_cap fail (x:=.a) (.inr True.intro) (here _ _)
  have p := cap_zero fail (here _ _)
  have u := near_cap fail (x:=.u j) (.inr rfl) (include_back (gather_u C j))
  have w := near_cap fail (x:=.u j) (.inr rfl)
    (move_half (include_back (gather_w C j)) (y:=.u j) rfl)
  unfold uj at u;unfold wj at w;unfold shortfall emptyBit at m;omega

theorem at_z (j : Fin k) (fail : ¬Solves (TkGraph k) C .z) :
    mass (TkGraph k) C ≤ 4*k+7 := by
  have z := cap_zero fail (include_back (gather_z C))
  have m := broad C j
  have q := near_cap fail (x:=.u j) (.inr True.intro) (rim_line C j)
  unfold penalty emptyBit at m;unfold gj wj at q;omega

theorem at_end (j : Fin k) (fail : ¬Solves (TkGraph k) C t)
    (kind : t=.x j ∨ t=.w j ∨ t=.u j) :
    mass (TkGraph k) C ≤ 4*k+7 := by
  have nu : TkVert.u j=t ∨ (TkGraph k).adj (.u j) t := by
    rcases kind with rfl|rfl|rfl
    · exact .inr rfl
    · exact .inr rfl
    exact .inl rfl
  have nw : TkVert.w j=t ∨ (TkGraph k).adj (.w j) t := by
    rcases kind with rfl|rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
    exact .inr rfl
  have u := near_cap fail nu (stock_line C j)
  have w := near_cap fail nw (include_back (gather_w C j))
  have extra : C (.x j)=0 ∨ wj C j=0 ∨ gj C j/2+uj C j=0 := by
    rcases kind with rfl|rfl|rfl
    · exact .inl (cap_zero fail (here _ _))
    · exact .inr (.inl (cap_zero fail (include_back (gather_w C j))))
    exact .inr (.inr (cap_zero fail (stock_line C j)))
  have m := broad C j
  unfold penalty emptyBit at m;unfold gj uj at u;unfold wj at w
  unfold gj uj wj at extra
  omega

theorem all_roots (hk : 8 ≤ k) (fail : ¬Solves (TkGraph k) C t) :
    mass (TkGraph k) C ≤ 4*k+7 := by
  cases t with
  | a => exact at_a hk fail
  | g j => exact at_g j fail
  | z => exact at_z ⟨0,by omega⟩ fail
  | x j => exact at_end j fail (.inl rfl)
  | w j => exact at_end j fail (.inr (.inl rfl))
  | u j => exact at_end j fail (.inr (.inr rfl))
end TriGrowth.Small
