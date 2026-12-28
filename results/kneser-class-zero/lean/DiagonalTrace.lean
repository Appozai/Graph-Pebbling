import DiagonalPool
open GraphPebbling.Core GraphPebbling.PaperD
namespace Prepub.Diagonal
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : Graph V} {H : Graph W} {r x y : V} {s i j : W}
  {A B C : Board (V × W)} {k : Nat}

def Split (G : Graph V) (H : Graph W) (r : V) (s : W)
    (C : Board (V × W)) (Y : Board W) :=
  ∃ F : W → Board (V × W), (∀ i, Pool G H r s i (Y i) (F i)) ∧
    ∀ v, mass H (fun i => F i v) ≤ C v

theorem exchange (h : Meet G r) {Y Z : Board W} (a : Split G H r s C Y) (m : Step H Y Z) :
    Split G H r s C Z := by
  obtain ⟨F,t,l⟩ := a
  obtain ⟨i,j,e,g,z,w,o⟩ := m
  have ne : i ≠ j := by intro u; subst j; exact H.irrefl _ e
  obtain ⟨B,R,f,b,c⟩ := pop (t i) g e
  let U := fun v => if v=i then B else if v=j then addBoard (F j) R else F v
  refine ⟨U,?_,?_⟩
  · intro v
    by_cases d : v=i
    · subst v; simpa [U,←z] using b
    by_cases q : v=j
    · subst v; simpa [U,w,d] using insert h (t j) c
    simpa [U,d,q,o v d q] using t v
  intro x
  have eq : addBoard (fun v => U v x) (single i (R x)) =
      addBoard (fun v => F v x) (single j (R x)) := by
    funext v
    by_cases a : v=i
    · subst v; simp [U,single,addBoard,ne,f]
    by_cases d : v=j
    · subst v; simp [U,single,addBoard,a]
    simp [U,single,addBoard,d,a]
  have u := congrArg (mass H) eq
  rw [mass_add,mass_add,mass_single,mass_single] at u
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_right_cancel u)) (l x)

theorem track (h : Meet G r) {Y : Board W} (a : Split G H r s C Y) (m : Delivers H Y s k) :
    Delivers (Strong G H) C (r,s) k := by
  obtain ⟨Z,b,n⟩ := m
  have t : Split G H r s C Z := by
    clear n
    induction b with
    | refl => exact a
    | tail _ k ih => exact exchange h ih k
  obtain ⟨F,t,le⟩ := t
  obtain ⟨E,w,p⟩ := hit (t s)
  refine delivers_mono _ ?_ (show Delivers (Strong G H) (F s) (r,s) k from
    ⟨E,w,Nat.le_trans n p⟩)
  intro x; exact Nat.le_trans (le_total_of_mem (f:=fun i => F i x) (H.complete s)) (le x)

def sheet (i : W) (D : Board V) : Board (V × W) :=
  fun v => if v.2=i then D v.1 else 0

theorem split_sheet {Y : Board W}
    (a : ∀ i, Pool G H r s i (Y i) (sheet i (fibre C i))) :
    Split G H r s C Y := by
  refine ⟨_,a,?_⟩
  rintro ⟨x,j⟩
  apply Nat.le_of_eq
  change total H.verts (fun i => if j=i then C (x,i) else 0) = C (x,j)
  have e : (fun i => if j=i then C (x,i) else 0) = single j (C (x,j)) := by
    funext i; by_cases q : i=j
    · subst i; simp [single]
    simp [single,q,Ne.symm q]
  rw [e]
  exact mass_single H j _

theorem embed (g : Connected G) (miss : ¬ Solves (Strong G H) C (r,s)) :
    mass G (fibre C s) < piRooted G g r 1 := by
  apply Nat.lt_of_not_ge; intro ge
  obtain ⟨B,a,b⟩ := (piRooted_spec G g r 1).1 (fibre C s) ge
  obtain ⟨D,d,q,elsewhere⟩ := reach_lift_fibre G H s a C rfl
  have l : Reach (Strong G H) C D := by
    clear q miss ge a elsewhere
    induction d with
    | refl => exact .refl _
    | tail _ m ih =>
      obtain ⟨u,v,e,x,y,z,p⟩ := m
      exact .tail ih ⟨u,v,.inl e,x,y,z,p⟩
  exact miss ⟨D,l,show 1 ≤ fibre D s r by rw [q];exact b⟩
end Prepub.Diagonal
