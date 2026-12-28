import Grouping
open GraphPebbling.Core
namespace Five
open V
set_option maxHeartbeats 1300000

theorem bulk {B : Board V} {x y : V} {d n : Nat}
    (p : ∀ v, 0 < B v → W v x d) (q : W x y n)
    (h : (2*2^n+340)*2^d ≤ mass G B) : Delivers G B y 2 := by
  obtain ⟨k,t,u⟩ := gather p
  apply push t q
  have a := Nat.le_of_mul_le_mul_right (Nat.le_trans h u) (Nat.pow_pos (by decide : 0<2))
  omega

theorem local_root {B : Board V} (h : upper ≤ mass G B)
    {x : V} {i : I} (e : W (line i 24) x 24) : Delivers G B x 2 :=
  bulk (fun v _ => to_pivot v i) e (Nat.le_trans (by decide) h)

theorem high_root {B : Board V} (h : upper ≤ mass G B)
    {x : V} (e : bucket x = none)
    (finish : 12*K + 2^56 ≤ mass G (bottom B) → Delivers G (bottom B) x 2) :
    Delivers G B x 2 := by
  by_cases t : ∃ v, bucket v = none ∧ 2^47 ≤ B v
  · obtain ⟨v,a,b⟩ := t
    exact push (stay b) (high_dist a e) (by decide)
  have u : mass G (rest B) ≤ 340*2^47 := by
    have p : leBoard (rest B) (fun _ => 2^47) := by
      intro v; unfold rest
      split
      · next q => exact Nat.le_of_not_lt (fun f => t ⟨v,q,Nat.le_of_lt f⟩)
      · exact Nat.zero_le _
    have j := mass_mono G p
    unfold mass at j
    rw [total_const] at j
    exact Nat.le_trans j (Nat.mul_le_mul_right _ small)
  have q := mass_add G (bottom B) (rest B)
  rw [partition] at q
  exact delivers_mono G (bottom_le B) (finish (by unfold upper at h; unfold K; omega))

theorem far_root {B : Board V} (h : upper ≤ mass G B)
    {x : V} (e : bucket x = none) (finish : ∀ f, 8 ≤ five f → Delivers G (pile f) x 2) :
    Delivers G B x 2 := by
  apply high_root h e; intro t
  obtain ⟨f,u,p⟩ := make_tokens t
  exact play_after u (finish f p)

theorem global_bound : HasGlobalKUpper G 2 upper := by
  intro x B h
  cases x with
  | spur i => exact local_root h ((W.edge (.entry i)).weaken (by decide))
  | hub i => exact local_root h (((W.edge (.entry i)).trans (W.edge (.center i))).weaken (by decide))
  | gate g => exact far_root h rfl (fun _ => near_gate ((W.refl (gate g)).weaken (by decide)))
  | mid g => exact far_root h rfl (fun _ => near_gate (W.edge (.up g)))
  | dest b =>
    cases b
    · exact far_root h rfl two_false
    · exact far_root h rfl two_true
  | line i l =>
    by_cases a : l.val ≤ 24
    · exact local_root h ((climb i l 24 a).symm.weaken (by omega))
    by_cases b : l.val ≤ 48
    · exact local_root h ((climb i 24 l (by omega)).weaken (by omega))
    have e : bucket (line i l) = none := by simp [bucket]; omega
    by_cases c : l.val ≤ 57
    · apply high_root h e; intro p
      apply bulk (d:=29) _ ((climb i 24 l (by omega)).weaken (m:=33) (by omega))
        (Nat.le_trans (by decide) p)
      intro v t
      cases f : bucket v with
      | some j => exact (low_site f).trans (shuttle j i)
      | none => simp [bottom,pack,portion,addBoard,f] at t
    exact far_root h e (fun _ => near_portal ((climb i l 59 (by omega)).symm.weaken (by omega)))

theorem price_bound : piK G conn 2 ≤ upper := piK_le_of_upper G conn 2 global_bound
end Five
