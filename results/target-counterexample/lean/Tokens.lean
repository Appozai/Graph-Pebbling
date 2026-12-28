import Boards
open GraphPebbling.Core
namespace Five
open V
set_option maxHeartbeats 1800000

def capacity (g : J) (f : I → Nat) := five (fun i => if inc g i then f i else 0)
theorem to_gate (g : J) (f : I → Nat) : Delivers G (pile f) (gate g) (capacity g f) := by
  apply pack_play
  intro i
  split
  · next p =>
    exact push (stay (by simp [single] : 2*f i ≤ single (line i 59) (2*f i) (line i 59)))
      (W.edge (.port i g p)) (by omega)
  · exact stay (Nat.zero_le _)
theorem buy {g : J} {b : Bool} {f : I → Nat} (c : color g = b) (h : 4 ≤ capacity g f) :
    Delivers G (pile f) (dest b) 1 := by
  subst b
  exact push (to_gate g f) ((W.edge (.up g)).trans (W.edge (.last g))) h

theorem take_one (f : I → Nat) (p : 0 < five f) :
    ∃ i : I, ∃ t : I → Nat, five t + 1 = five f ∧
      leBoard (addBoard (single (line i 59) 2) (pile t)) (pile f) := by
  have a : ∃ i, 0 < f i := by
    apply Classical.byContradiction; intro h
    have q (i : I) : f i = 0 := Nat.eq_zero_of_not_pos (fun t => h ⟨i,t⟩)
    simp [five,q] at p
  obtain ⟨i,hi⟩ := a
  let t := fun j => if j=i then f j-1 else f j
  let r := fun j => if j=i then 1 else 0
  have u : pile r = single (line i 59) 2 := by
    funext v
    rcases five_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [r,pile,pack,addBoard,single]
  refine ⟨i,t,?_,?_⟩
  · rcases five_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [t,five] <;> omega
  rw [←u]; apply pile_le
  intro j; by_cases e : j=i
  · subst j; simp [t,r]; omega
  simp [t,r,e]

theorem pairs {x : V} (p : ∀ i j : I, ∃ g : J, inc g i ∧ inc g j ∧ W (gate g) x 1)
    (n : Nat) (f : I → Nat) (h : 2*n ≤ five f) : Delivers G (pile f) x n := by
  induction n generalizing f with
  | zero => exact stay (Nat.zero_le _)
  | succ n ih =>
    obtain ⟨i,t,et,ut⟩ := take_one f (by omega)
    obtain ⟨j,r,er,ur⟩ := take_one t (by omega)
    obtain ⟨g,a,b,e⟩ := p i j
    have one (l : I) (q : inc g l) : Delivers G (single (line l 59) 2) (gate g) 1 :=
      push (stay (by simp [single] : 2 ≤ single (line l 59) 2 (line l 59)))
        (W.edge (.port l g q)) (by decide)
    have y := push (play_add (one i a) (one j b)) e (by decide : 1 * 2^1 ≤ 1+1)
    apply delivers_mono G _ (play_add (ih r (by omega)) y)
    intro v; have d := ut v; have m := ur v
    unfold addBoard at d m ⊢; omega

theorem near_portal {x : V} {i : I} (e : W (line i 59) x 1) {f : I → Nat}
    (h : 8 ≤ five f) : Delivers G (pile f) x 2 := by
  refine push (pairs (x:=line i 59) ?_ 4 f h) e (by decide)
  intro j k; obtain ⟨g,a,b,c⟩ := triples j k i
  exact ⟨g,a,b,(W.edge (.port i g c)).symm⟩
theorem near_gate {x : V} {g : J} (e : W (gate g) x 1) {f : I → Nat}
    (h : 8 ≤ five f) : Delivers G (pile f) x 2 := by
  refine push (pairs (x:=gate g) ?_ 4 f h) e (by decide)
  intro j k; obtain ⟨s,a,b,_⟩ := triples j k k
  exact ⟨s,a,b,gates s g⟩
end Five
