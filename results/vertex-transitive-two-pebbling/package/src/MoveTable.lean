import DemandChunks
open GraphPebbling.Core
namespace Prepub.Table
variable {V : Type} {G : Graph V} {B D E : Board V} {u v : V}

abbrev Moves (V : Type) := V → V → Nat
variable {F H R : Moves V}
def out (G : Graph V) (F : Moves V) (u : V) := total G.verts (F u)
def inp (G : Graph V) (F : Moves V) (v : V) := total G.verts (fun u => F u v)
def size (G : Graph V) (F : Moves V) := mass G (out G F)
def Legal (G : Graph V) (F : Moves V) := ∀ u v, 0 < F u v → G.adj u v
def Pays (G : Graph V) (F : Moves V) (B D : Board V) :=
  ∀ i, 2 * out G F i + D i ≤ B i + inp G F i
def Sub (R F : Moves V) := ∀ i j, R i j ≤ F i j

theorem swap (l m : List V) (f : Moves V) :
    total l (fun a => total m (f a)) = total m (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => simp [total_const]
  | cons a l ih => simp only [total_cons,ih,total_add]

theorem sum_in (G : Graph V) (F : Moves V) : mass G (inp G F) = size G F := by
  exact (swap G.verts G.verts F).symm

def plus (F H : Moves V) : Moves V := fun i j => F i j + H i j
def cut (F H : Moves V) : Moves V := fun i j => F i j - H i j

theorem out_plus (G : Graph V) (F R : Moves V) (u : V) :
    out G (plus F R) u = out G F u + out G R u := total_add _ _ _

theorem inp_plus (G : Graph V) (F R : Moves V) (v : V) :
    inp G (plus F R) v = inp G F v + inp G R v := total_add _ _ _

theorem out_cut (G : Graph V) (sub : Sub R F) (u : V) :
    out G (cut F R) u + out G R u = out G F u := by
  rw [←out_plus,show plus (cut F R) R = F from funext fun i =>
    funext fun j => Nat.sub_add_cancel (sub i j)]

theorem inp_cut (G : Graph V) (sub : Sub R F) (v : V) :
    inp G (cut F R) v + inp G R v = inp G F v := by
  rw [←inp_plus,show plus (cut F R) R = F from funext fun i =>
    funext fun j => Nat.sub_add_cancel (sub i j)]

theorem out_pos (G : Graph V) (p : 0 < F u v) : 0 < out G F u :=
  Nat.lt_of_lt_of_le p (le_total_of_mem (G.complete v))

theorem smaller (G : Graph V) (sub : Sub R F) (p : 0 < R u v) :
    size G (cut F R) < size G F := by
  have r : 0 < mass G (out G R) := Nat.lt_of_lt_of_le (out_pos G p)
    (le_total_of_mem (G.complete u))
  have e := mass_add G (out G (cut F R)) (out G R)
  rw [show addBoard (out G (cut F R)) (out G R) = out G F from funext (out_cut G sub)] at e
  unfold size; omega

theorem legal_cut (e : Legal G F) (R : Moves V) : Legal G (cut F R) :=
  fun i j p => e i j (Nat.lt_of_lt_of_le p (Nat.sub_le ..))

variable [DecidableEq V]
def arc (u v : V) (k : Nat) : Moves V :=
  fun i j => if i = u ∧ j = v then k else 0

theorem out_arc (G : Graph V) (u v : V) (k : Nat) (i : V) :
    out G (arc u v k) i = single u k i := by
  change total G.verts (fun j => arc u v k i j) = _
  by_cases e : i = u
  · simp [arc,e,single,total_ite_eq G.nodup (G.complete v)]
  simp [arc,e,single,total_const]

theorem inp_arc (G : Graph V) (u v : V) (k : Nat) (i : V) :
    inp G (arc u v k) i = single v k i := by
  by_cases e : i = v
  · simp [inp,arc,e,single,total_ite_eq G.nodup (G.complete u)]
  simp [inp,arc,e,single,total_const]

theorem arc_sub {k : Nat} (p : k ≤ F u v) : Sub (arc u v k) F := by
  intro i j
  by_cases a : i = u ∧ j = v
  · rcases a with ⟨rfl,rfl⟩; simpa [arc]
  simp [arc,a]

theorem record (r : Reach G B E) : ∃ F, Legal G F ∧ Pays G F B E := by
  induction r with
  | refl =>
    refine ⟨fun _ _ => 0,fun _ _ p => (Nat.lt_irrefl 0 p).elim,?_⟩
    intro i; simp [inp,out,total_const]
  | @tail A Z r step ih =>
    obtain ⟨F,l,b⟩ := ih
    obtain ⟨x,y,a,_,p,q,h⟩ := step
    refine ⟨plus F (arc x y 1),?_,?_⟩
    · intro i j c
      by_cases d : i = x ∧ j = y
      · rcases d with ⟨rfl,rfl⟩; exact a
      exact l i j (by simpa [plus,arc,d] using c)
    intro i
    have := b i
    have ne : x ≠ y := fun e => G.irrefl x (e ▸ a)
    rw [out_plus,inp_plus,out_arc,inp_arc]
    by_cases s : i = x
    · subst i; simp only [single,ne,↓reduceIte]; omega
    by_cases t : i = y
    · subst i; simp only [single,s,↓reduceIte]; omega
    simp only [h i s t,single,s,t,↓reduceIte]; omega

omit [DecidableEq V] in
/-- A stalled table cannot have any unmet demand. Sum the local inequalities
    after reserving one outgoing move at each active site. -/
theorem stalled (p : Pays G F B D)
    (stop : ∀ x y, 0 < F x y → B x < 2) : leBoard D B := by
  have row (x : V) : out G F x ≤ inp G F x := by
    by_cases b : B x < 2
    · have := p x; omega
    have e : out G F x = 0 := total_zero_of_all_zero fun y _ =>
      Nat.eq_zero_of_not_pos fun h => b (stop x y h)
    omega
  have eq : out G F = inp G F := by
    have m := Prepub.Demand.minus_mass G (show leBoard (out G F) (inp G F) from row)
    rw [sum_in] at m
    have z : mass G (Prepub.Demand.minus (inp G F) (out G F)) = 0 := by unfold size at m; omega
    funext x
    have q := total_eq_zero_iff.mp z x (G.complete x)
    unfold Prepub.Demand.minus at q
    have := row x; omega
  intro x; have a := p x; rw [eq] at a; omega

theorem execute (l : Legal G F) (p : Pays G F B D) : CoversDist G B D := by
  induction n : size G F using Nat.strongRecOn generalizing F B with
  | ind n ih =>
    by_cases h : ∃ u v, 0 < F u v ∧ 2 ≤ B u
    · obtain ⟨x,y,a,b⟩ := h
      have sub := arc_sub (show 1 ≤ F x y from a)
      have ne : x ≠ y := fun e => G.irrefl x (e ▸ l x y a)
      let X : Board V := fun i => if i = x then B x-2 else if i = y then B y+1 else B i
      have s : Step G B X := by
        refine ⟨x,y,l x y a,b,by simp [X]; omega,by simp [X,Ne.symm ne],?_⟩
        intro i h k; simp [X,h,k]
      have q : Pays G (cut F (arc x y 1)) X D := by
        intro i
        have o := out_cut G sub i
        have j := inp_cut G sub i
        rw [out_arc] at o
        rw [inp_arc] at j
        have w := p i
        by_cases c : i = x
        · subst i; simp only [single,X,ne,↓reduceIte] at *; omega
        by_cases d : i = y
        · subst i; simp only [single,X,c,↓reduceIte] at *; omega
        simp only [single,X,c,d,↓reduceIte] at *; omega
      have less := smaller G sub (u:=x) (v:=y) (by simp [arc])
      obtain ⟨Z,r,z⟩ := ih _ (by omega) (legal_cut l _) q rfl
      exact ⟨Z,reach_head s r,z⟩
    exact ⟨_,.refl _,stalled p (fun x y z => Nat.lt_of_not_ge fun b => h ⟨x,y,z,b⟩)⟩

end Prepub.Table
