import Balance
open GraphPebbling.Core
namespace Five
open V
set_option maxHeartbeats 1800000

theorem before_last {B : Board V} {b : Bool} (z : B (dest b) = 0)
    (p : CoversDist G B (single (dest b) 1)) :
    ∃ g : J, color g = b ∧ CoversDist G B (single (mid g) 2) := by
  obtain ⟨E,t,h⟩ := delivers_iff_coversDist_single.mpr p
  rcases SolePile.last_entry t h with s | ⟨v,e,u⟩
  · omega
  rcases e with e|e
  · cases e with
    | last j => exact ⟨j,rfl,delivers_iff_coversDist_single.mp u⟩
  cases e

theorem impossible (a b : J) (ca : color a = false) (cb : color b = true)
    (p : CoversDist G stock (addBoard (single (mid a) 2) (single (mid b) 2))) : False := by
  obtain ⟨B,w,u⟩ := p
  have h (i : I) : 8*K ≤ load (cost i) B := by
    have e := load_mono (cost i) u
    rw [load_add,load_single,load_single] at e
    exact Nat.le_trans (by change 8*K ≤ 2*K*2+2*K*2; decide) e
  have bound := cut_bound (range_choice a b) w h
  have t := Nat.le_trans (load_mono (val (choice a b)) u) bound
  simp only [load_add,load_single,val] at t
  have q := conflict a b ca cb
  omega

theorem loss : ¬ CoversDist G stock demand := by
  intro u
  obtain ⟨A,B,h,p,q⟩ := (coversDist_split G stock _ _).mp u
  have x := h (dest false); have y := h (dest true)
  simp [stock,pack,addBoard,single] at x y
  obtain ⟨a,ca,r⟩ := before_last (by omega) p
  obtain ⟨b,cb,s⟩ := before_last (by omega) q
  exact impossible a b ca cb (coversDist_mono G h (coversDist_add G r s))

theorem strict_lower : lower < piDist G conn demand := by
  rw [←stock_mass]
  exact piDist_gt_of_fail G conn demand loss
end Five
