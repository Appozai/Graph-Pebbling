import SevenCost

/-! Walking a donor pair through occupied sites, one pebble short of the price.
    In a loss every site such a pair can reach has an even neighbour off the walk through which
    the extra pebble must leave. No distance or connectivity hypothesis is used. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- The pair at `x` can be brought to `w` with every other pair kept. -/
def Token (G : Graph V) (B : Board V) (x w : V) : Prop :=
  ∃ E, Reach G B E ∧ leBoard (addBoard (less (halfFloor B) x 1) (single w 1)) (halfFloor E)

/-- A donor play followed by crossing every pair. -/
theorem cross_after {A B E : Board V} (w : Reach G B E)
    (h : Solves G (addBoard A (halfFloor E)) r) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  obtain ⟨X,x,x1,x0⟩ := reach_lift_fibre G K2Graph 1 w (two A B) (two_one A B)
  have same : X = two A E := by
    rw [← layers X,x1,x0 0 (by decide),two_zero]
  rw [same] at x
  obtain ⟨Z,z,hz⟩ := receive (r:=r) (C:=two A E) (.refl _) (by rw [two_zero,two_one]; exact h)
  exact ⟨Z,reach_trans x z,hz⟩

theorem Token.wins {A B : Board V} {x w : V} (t : Token G B x w)
    (h : Solves G (addBoard A (addBoard (less (halfFloor B) x 1) (single w 1))) r) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  obtain ⟨E,e,le⟩ := t
  exact cross_after e (solves_mono _ (fun v => Nat.add_le_add_left (le v) _) h)

/-- Wherever the pair can stand, the price sends its extra pebble to a neighbour where it cannot. -/
theorem escape {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (size : p ≤ mass G A + pairSum G B + 1)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x v : V} (pair : 2 ≤ B x)
    (t : Token G B x v) : ∃ y, G.adj v y ∧ ¬ Token G B x y ∧
      Solves G (addBoard A (addBoard (less (halfFloor B) x 1) (single y 1))) r := by
  let R := addBoard A (less (halfFloor B) x 1)
  have total : mass G R + 1 = mass G A + pairSum G B := by
    have whole : addBoard (less (halfFloor B) x 1) (single x 1) = halfFloor B := by
      funext u; unfold addBoard less single halfFloor; split
      · next e => subst e; omega
      · rfl
    have one : mass G (single x 1) = 1 := mass_single G x 1
    have sum := mass_add G (less (halfFloor B) x 1) (single x 1)
    rw [whole,one] at sum
    have all : mass G R = mass G A + mass G (less (halfFloor B) x 1) := mass_add G _ _
    have pairs : mass G (halfFloor B) = pairSum G B := rfl
    omega
  have win : Solves G (addBoard R (single v 2)) r := by
    apply up
    have q : mass G (single v 2) = 2 := mass_single G v 2
    rw [mass_add,q]; omega
  rcases greedy (x:=v) (by simp only [addBoard,single,ite_true]; omega) win with h | ⟨y,a,h⟩
  · refine (bad (t.wins ?_)).elim
    refine solves_mono _ (fun u => ?_) h
    simp only [R,addBoard,less,single]; split <;> omega
  · have s : Solves G (addBoard A (addBoard (less (halfFloor B) x 1) (single y 1))) r := by
      refine solves_mono _ (fun u => ?_) h
      simp only [R,addBoard,less,single]; split <;> split <;> omega
    exact ⟨y,a,fun k => bad (k.wins s),s⟩

/-- A simple walk of the pair from `x` through sites odd in `B`. `S` lists the visited sites,
    `v` is the last one and `E` is the donor after the walk. -/
inductive Walked (G : Graph V) (B : Board V) (x : V) : List V → V → Board V → Prop
  | start : Walked G B x [x] x B
  | step {S : List V} {v w : V} {E : Board V} : Walked G B x S v E → G.adj v w → B w % 2 = 1 →
      w ∉ S → Walked G B x (w :: S) w
        (fun u => if u = v then E v - 2 else if u = w then E w + 1 else E u)

theorem Walked.facts {B E : Board V} {x v : V} {S : List V} (pair : 2 ≤ B x)
    (h : Walked G B x S v E) : Reach G B E ∧ 2 ≤ E v ∧ (∀ u, u ∉ S → E u = B u) ∧ v ∈ S ∧
      halfFloor E = addBoard (less (halfFloor B) x 1) (single v 1) := by
  induction h with
  | start =>
    refine ⟨.refl _,pair,fun _ _ => rfl,List.mem_cons_self,?_⟩
    funext u; unfold addBoard less single halfFloor; split
    · next e => subst e; omega
    · rfl
  | @step S v w E h a odd new ih =>
    obtain ⟨reach,two_v,off,mem,half⟩ := ih
    have ne : v ≠ w := fun q => G.irrefl v (q ▸ a)
    have ew := off w new
    refine ⟨.tail reach ⟨v,w,a,two_v,by simp; omega,by simp [Ne.symm ne],?_⟩,?_,?_,
      List.mem_cons_self,?_⟩
    · intro u uv uw; simp [uv,uw]
    · simp [Ne.symm ne]; omega
    · intro u hu
      have uw : u ≠ w := fun q => hu (q ▸ List.mem_cons_self)
      have us : u ∉ S := fun q => hu (List.mem_cons_of_mem _ q)
      have uv : u ≠ v := fun q => us (q ▸ mem)
      simp [uw,uv,off u us]
    · funext u
      have hu := congrFun half u
      simp only [halfFloor,addBoard,less,single] at hu ⊢
      by_cases uv : u = v
      · subst uv; simp [ne] at hu ⊢; omega
      by_cases uw : u = w
      · subst uw; simp [uv] at hu ⊢; omega
      simpa [uv,uw] using hu

/-- Every site of the walk is a place where the pair can stand. -/
theorem Walked.token {B E : Board V} {x v : V} {S : List V} (pair : 2 ≤ B x)
    (h : Walked G B x S v E) : ∀ u, u ∈ S → Token G B x u := by
  induction h with
  | start =>
    intro u hu
    have : u = x := by simpa using hu
    subst this
    exact ⟨B,.refl _,fun w => by rw [← (Walked.start (G:=G) (B:=B) (x:=u)).facts pair |>.2.2.2.2]; exact Nat.le_refl _⟩
  | @step S v w E h a odd new ih =>
    intro u hu
    rcases List.mem_cons.mp hu with e | e
    · subst e
      have f := (Walked.step h a odd new).facts pair
      exact ⟨_,f.1,fun q => by rw [f.2.2.2.2]; exact Nat.le_refl _⟩
    · exact ih u e

/-- The lock lemma. In a loss one pebble short, wherever a donor pair walks through odd sites it
    has an even neighbour off its walk, and one pebble there completes the crossed board. -/
theorem locked {p : Nat} {A B E : Board V} (up : HasRootedUpper G r 1 p)
    (size : p ≤ mass G A + pairSum G B + 1)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x v : V} {S : List V} (pair : 2 ≤ B x)
    (h : Walked G B x S v E) : ∃ y, G.adj v y ∧ B y % 2 = 0 ∧ y ∉ S ∧
      Solves G (addBoard A (addBoard (less (halfFloor B) x 1) (single y 1))) r := by
  have mem := (h.facts pair).2.2.2.1
  obtain ⟨y,a,no,s⟩ := escape up size bad pair (h.token pair v mem)
  have off : y ∉ S := fun k => no (h.token pair y k)
  refine ⟨y,a,?_,off,s⟩
  apply Classical.byContradiction
  intro odd
  exact no ((h.step a (by omega) off).token pair y List.mem_cons_self)

/-- Winning form: a pair that can walk to a site whose neighbours are all odd or already
    visited wins, one pebble short of the price. -/
theorem free_pair {p : Nat} {A B E : Board V} (up : HasRootedUpper G r 1 p)
    (size : p ≤ mass G A + pairSum G B + 1) {x v : V} {S : List V} (pair : 2 ≤ B x)
    (h : Walked G B x S v E) (free : ∀ y, G.adj v y → B y % 2 = 1 ∨ y ∈ S) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨y,a,even,off,_⟩ := locked up size bad pair h
  rcases free y a with q | q
  · omega
  · exact off q
end Seven
