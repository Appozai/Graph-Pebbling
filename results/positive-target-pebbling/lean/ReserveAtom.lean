import ReserveGeometry
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Reserve
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} [DecidableEq V] {G : Graph V} {C D A B E U : Board V}
    {x y z : V} {k t : Nat} {F : V → Bool}

variable {P H : Board V}

/-- Find a whole payment untouched by H. It can be removed from the
    background while retaining a win for the other outputs. -/
theorem untouched (win : Delivers G (addBoard C H) y t) (small : mass G H < t) :
    ∃ L, leBoard L C ∧ Solves G L y ∧
      Delivers G (addBoard (minus C L) H) y (t-1) := by
  induction t generalizing C H with
  | zero => omega
  | succ t ih =>
    obtain ⟨L,R,s,l,r⟩ := (delivers_split G _ y 1 t).mp (by rw [Nat.add_comm]; exact win)
    by_cases sub : leBoard L C
    · refine ⟨L,sub,l,delivers_mono G ?_ r⟩
      intro i; have := s i; have := sub i
      simp only [addBoard,minus] at *; omega
    let W := realPart C L
    let K := minus L W
    have sw : leBoard W C := real_sub _ _
    have sk : leBoard K H := by
      intro i; have := s i; simp only [K,W,realPart,minus,addBoard] at *; omega
    have p : 0 < mass G K := by
      apply Nat.pos_of_ne_zero; intro z; apply sub; intro i
      have := total_eq_zero_iff.mp z i (G.complete i)
      simp only [K,W,realPart,minus] at *; omega
    have := minus_mass G sk
    have rem : leBoard R (addBoard (minus C W) (minus H K)) := by
      intro i; have := s i
      simp only [addBoard,K,W,realPart,minus] at *; omega
    obtain ⟨U,g,o,k⟩ := ih (delivers_mono G rem r) (by omega)
    refine ⟨U,fun i => Nat.le_trans (g i) (Nat.sub_le ..),o,?_⟩
    rw [show t.succ-1=1+(t-1) by omega]
    apply (delivers_split G _ y 1 (t-1)).mpr
    refine ⟨_,_,?_,l,k⟩
    intro i; have := g i; have := sk i
    simp only [addBoard,K,W,realPart,minus] at *; omega

theorem restore_pair (e : G.adj x z) (win : Delivers G (addBoard C (single z 1)) y k) :
    Delivers G (addBoard C (single x 2)) y k := by
  obtain ⟨B,r,s⟩ := win
  exact ⟨B,reach_trans (reach_add_left G C (reach_edge_push G e 1)) r,s⟩

/-- A designated off-root pair is either discarded or spent once before
    splitting. The chosen payment need not use any designated pair. -/
theorem avoid_pairs (away : P y = 0)
    (win : Delivers G (addBoard (addBoard C H) (scale 2 P)) y t)
    (small : mass G H + mass G P < t) :
    ∃ L, leBoard L C ∧ Solves G L y ∧
      Delivers G (addBoard (addBoard (minus C L) H) (scale 2 P)) y (t-1) := by
  induction n : mass G P using Nat.strongRecOn generalizing H P with
  | ind n ih =>
    by_cases z : mass G P = 0
    · have empty (B : Board V) : addBoard B (scale 2 P) = B := by
        funext i; simp [addBoard,scale,total_eq_zero_iff.mp z i (G.complete i)]
      rw [empty] at win
      obtain ⟨L,a,b,d⟩ := untouched win (by omega)
      exact ⟨L,a,b,by rw [empty]; exact d⟩
    obtain ⟨x,hx⟩ := positive_site (G:=G) (B:=P) (by omega)
    have ne : x ≠ y := by rintro rfl; omega
    obtain ⟨Q,q,sub,m⟩ := take_pile G (B:=P) (x:=x) (a:=1) hx
    have off : Q y = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (sub y) (by omega))
    have split (B : Board V) : addBoard B (scale 2 P) =
        addBoard (addBoard B (scale 2 Q)) (single x 2) := by
      rw [q]; funext i; by_cases d:i=x <;> simp [addBoard,scale,single,d] <;> omega
    rw [split] at win
    rcases first_pair ne win with w|⟨v,e,w⟩
    · obtain ⟨L,a,b,d⟩ := ih _ (by omega) off w (by omega) rfl
      refine ⟨L,a,b,?_⟩; rw [split]; exact delivers_mono G (fun _ => Nat.le_add_right ..) d
    have arrange (B : Board V) :
        addBoard (addBoard (addBoard B H) (scale 2 Q)) (single v 1) =
        addBoard (addBoard B (addBoard H (single v 1))) (scale 2 Q) := by
      funext i; simp only [addBoard]; omega
    rw [arrange] at w
    obtain ⟨L,a,b,d⟩ := ih _ (by omega) off w (by rw [mass_add,mass_single]; omega) rfl
    rw [←arrange] at d
    exact ⟨L,a,b,by rw [split]; exact restore_pair e d⟩

end Prepub.Reserve
