import UniversalSaving
open GraphPebbling.Core GraphPebbling.PaperF
namespace TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D B : Board V}

def tri : Nat → Nat
  | 0 => 0
  | s+1 => tri s + s

theorem triangle (s : Nat) : 2*tri s = s*(s-1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [tri,Nat.mul_add,ih,Nat.succ_sub_one,Nat.succ_mul s s,Nat.mul_sub,Nat.mul_one]
    cases s with
    | zero => decide
    | succ s => have h : s+1 ≤ (s+1)*(s+1) := Nat.le_mul_of_pos_right _ (by omega); omega

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri]; omega

theorem tri_le {s t p : Nat} (hst : s ≤ t) (hsp : s ≤ p) : tri s ≤ t*p := by
  have := Nat.mul_le_mul hst (show s-1 ≤ p by omega)
  have := triangle s; omega

theorem finish {x : V} (hx : 0 < D x) (hb : leBoard B C) (win : Solves G B x)
    (rest : CoversDist G (fun v => C v - B v) (decAt D x)) :
    CoversDist G C D := by
  have h := coversDist_add G rest (delivers_iff_coversDist_single.mp win)
  have eq : addBoard (decAt D x) (single x 1) = D := by
    funext v
    by_cases e : v = x <;> simp [single,addBoard,e,decAt] <;> omega
  rw [eq] at h
  exact coversDist_mono G (fun v => by have := hb v; simp only [addBoard]; omega) h

omit [DecidableEq V] in
theorem mass_rest (G : Graph V) (hb : leBoard B C) :
    mass G (fun v => C v - B v) + mass G B = mass G C := by
  rw [← mass_add]
  exact congrArg (mass G) (funext fun v => Nat.sub_add_cancel (hb v))

theorem order_le (conn : Connected G) (pos : 0 < mass G D) :
    G.order ≤ piK G conn 1 := by
  obtain ⟨x,_⟩ := positive G D pos
  exact Nat.le_trans (GraphPebbling.PaperD.piRooted_ge_order G conn x)
    (piRooted_le_piK G conn x 1)

/-- At support s one can reach at least one demanded site for cost P+1-s.
The remaining demand has support at least s-1. -/
theorem triangular_play (conn : Connected G)
    (budget : mass G D * piK G conn 1 ≤ mass G C + tri (supportSize G D)) :
    CoversDist G C D := by
  induction m : mass G D generalizing C D with
  | zero =>
    exact ⟨C,.refl _,fun v => by
      have hv : D v ≤ mass G D := le_total_of_mem (G.complete v); omega⟩
  | succ t ih =>
    have pos : 0 < mass G D := by omega
    obtain ⟨hs,hn,ht⟩ := size G D pos
    have hp := order_le conn pos
    let s := supportSize G D - 1
    let P := piK G conn 1
    have he : supportSize G D = s+1 := by unfold s; omega
    have hl : s ≤ P := by unfold P; omega
    have hm := tri_le (show s ≤ t by omega) hl
    rw [he,tri,m,Nat.succ_mul] at budget
    change t*P + P ≤ _ at budget
    obtain ⟨A,le,ma⟩ := trim_board G C (P-s) (by omega)
    have aux : piK G conn 1 + 1 ≤ mass G A + supportSize G D := by change P+1 ≤ _; omega
    obtain ⟨B,hb,mb,x,hx,win⟩ := cheap conn pos (q:=P-s) aux (by rw [Nat.one_mul]; omega)
    have sub := leBoard_trans hb le
    apply finish hx sub win
    have r := mass_rest G sub
    have h := mass_decAt G hx
    have hs' := supportSize_decAt_ge G D x
    have := tri_mono (show s ≤ supportSize G (decAt D x) by omega)
    apply ih _ (by omega)
    rw [show mass G (decAt D x) = t by omega]
    change t*P ≤ _
    omega

/-- Universal bound including zero demand and one-vertex graphs. -/
theorem triangular (conn : Connected G) (D : Board V) :
    piDist G conn D + tri (supportSize G D) ≤ mass G D * piK G conn 1 := by
  have ht : tri (supportSize G D) ≤ mass G D * piK G conn 1 := by
    by_cases h : 0 < mass G D
    · obtain ⟨_,hn,hs⟩ := size G D h
      exact tri_le hs (Nat.le_trans hn (order_le conn h))
    have hs : supportSize G D ≤ mass G D := by
      rw [← marks_count]; exact mass_mono G (fun v => by unfold marks; split <;> omega)
    rw [show supportSize G D = 0 by omega,tri]; omega
  have hu := piDist_le_of_upper G conn D (P:=mass G D*piK G conn 1 - tri (supportSize G D))
    (fun _ h => triangular_play conn (by omega))
  omega

/-- Strong Target holds at any demand whose stacked-price deficit is
at most (s−1)(s−2)/2, in particular at a linear stacked price. -/
theorem strong_of_deficit (conn : Connected G) (D : Board V)
    (h : mass G D*piK G conn 1 + supportSize G D ≤
      piK G conn (mass G D)+1+tri (supportSize G D)) :
    piDist G conn D + supportSize G D ≤ piK G conn (mass G D)+1 := by
  have := triangular conn D; omega

theorem strong_of_linear (conn : Connected G) (D : Board V)
    (linear : piK G conn (mass G D) = mass G D*piK G conn 1) :
    piDist G conn D + supportSize G D ≤ piK G conn (mass G D)+1 := by
  apply strong_of_deficit conn D
  rw [linear]
  cases supportSize G D with
  | zero => omega
  | succ s => rw [tri]; omega
end TargetSaving
