import OrbitHoles
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

def Feed (F : TokenFrame G r) (y x : V) := Outer G r x ∧ F.a x = y
def Hot (F : TokenFrame G r) (B : Board V) (y : V) :=
  Mid G r y ∧ 5 ≤ B y + (if 0 < B y then 1 else 0) + loadAt F B y
def Red (F : TokenFrame G r) (B : Board V) (y : V) :=
  Hot F B y ∧ 6 ≤ B y + (if 0 < B y then 1 else 0) + loadAt F B y
def Leak (F : TokenFrame G r) (B : Board V) (w : V) :=
  B w = 0 ∧ (Outer G r w ∨ (Mid G r w ∧ F.got B w ≤ 1))
def Hard (G : Graph V) (r : V) (B : Board V) :=
  ∀ W, leBoard W B → Solves G W r → 13 ≤ mass G W

theorem Hard.co (h : Hard G r B) : Costly G r B :=
  fun W l t => Nat.le_trans (by decide : 9 ≤ 13) (h W l t)

structure Guard (G : Graph V) (r : V) (B : Board V) : Prop where
  cheap : ∀ W, leBoard W B → Solves G W r → 12 ≤ mass G W
  cases : Hard G r B ∨ Stable G B

theorem Guard.co (h : Guard G r B) : Costly G r B :=
  fun W l t => Nat.le_trans (by decide : 9 ≤ 12) (h.cheap W l t)

theorem Hard.guard (h : Hard G r B) : Guard G r B :=
  ⟨fun W l t => Nat.le_trans (by decide : 12 ≤ 13) (h W l t),.inl h⟩

theorem Feed.edge (a : Feed F y x) : G.adj x y := a.2 ▸ (F.outer x a.1).1
theorem Feed.ne (a : Feed F y x) (m : Mid G r y) : x ≠ y :=
  fun p => TokenFrame.not_outer_of_mid m (p ▸ a.1)

theorem bound (F : TokenFrame G r) (B : Board V) (y : V) :
    loadAt F B y ≤ 2*F.got B y := by
  unfold loadAt TokenFrame.got
  rw [← total_scale_left]
  apply total_le_total
  intro v _
  split <;> omega

theorem info (h : Guard G r B) (p : Packed G B) (a : Hot F B y) :
    1 ≤ B y ∧ B y + F.got B y = 3 ∧
    (∃ x, Feed F y x ∧ 3 ≤ B x) ∧
    B y + (if 0 < B y then 1 else 0) + loadAt F B y ≤ 6 := by
  classical
  have m := a.1
  have k := a.2
  have c := F.rest_le h.co m
  rw [F.rest_mid B m] at c
  have big : ∃ x, Feed F y x ∧ 3 ≤ B x := by
    apply Classical.byContradiction
    intro none
    have t := light_paid (B:=B) F m (fun u o e => by
      have : ¬ 3 ≤ B u := fun b => none ⟨u,⟨o,e⟩,b⟩
      omega)
    rw [F.rest_mid B m] at t
    omega
  obtain ⟨x,f,b⟩ := big
  have py := p x b y f.edge
  have unit : (if 0 < B y then 1 else 0) = 1 := ite_eq_left py
  have := bound F B y
  exact ⟨by omega,by omega,⟨x,f,b⟩,by omega⟩

open Classical in
noncomputable def shot (F : TokenFrame G r) (B : Board V) (y : V) : Board V :=
  fun v => if v=y then B y else if Feed F y v then 2*(B v/2) else 0
noncomputable def rem (F : TokenFrame G r) (B : Board V) (y : V) : Board V :=
  fun v => B v - shot F B y v

theorem shot_le (F : TokenFrame G r) (B : Board V) (y : V) : leBoard (shot F B y) B := by
  intro v; unfold shot; split
  next e => rw [e]; omega
  next => split <;> omega

theorem off (ny : x ≠ y) (nf : ¬ Feed F y x) : rem F B y x = B x := by simp [rem,shot,ny,nf]
theorem intact (m : Mid G r y) (f : Feed F z x) (n : z ≠ y) :
    rem F B y x = B x :=
  off (fun e => TokenFrame.not_outer_of_mid m (e ▸ f.1)) (fun a => n (f.2.symm.trans a.2))
theorem spent (m : Mid G r y) (f : Feed F y x) :
    rem F B y x = B x % 2 := by
  simp only [rem,shot,ite_eq_right (f.ne m),ite_eq_left f]
  omega

theorem shot_win (h : Guard G r B) (p : Packed G B) (a : Hot F B y) :
    mass G (shot F B y) ≤ 5 ∧ Delivers G (shot F B y) y 3 := by
  classical
  obtain ⟨b,c,_⟩ := info h p a
  have m := a.1
  have same : F.got (shot F B y) y = F.got B y := by
    apply total_congr
    intro v _
    by_cases f : Outer G r v ∧ F.a v = y
    · have ff : Feed F y v := f
      simp only [ite_eq_left f,shot,ite_eq_right (ff.ne m),ite_eq_left ff]
      omega
    simp [f]
  have atY : shot F B y y = B y := by simp [shot]
  have rest : 3 ≤ F.rest (shot F B y) y := by rw [F.rest_mid _ m,same,atY,c]; omega
  obtain ⟨W,l,_,_,E,t,g⟩ := F.gather _ m rest
  refine ⟨?_,GraphPebbling.Core.delivers_mono G l ⟨E,t,g⟩⟩
  suffices mass G (shot F B y) ≤ mass G (single y (B y)) + 2 * F.got B y by
    rw [mass_single] at this; omega
  unfold mass TokenFrame.got
  rw [← total_scale_left,← total_add]
  apply total_le_total
  intro v _
  by_cases e : v=y
  · subst v; simp [shot,single]
  by_cases t : Outer G r v ∧ F.a v = y <;> simp [shot,e,single,Feed,t]
  
theorem no_four_at (h : Guard G r B) (p : Packed G B) (a : Hot F B y)
    {W : Board V} (l : leBoard W (rem F B y)) (cost : mass G W ≤ 6 ∨ (mass G W ≤ 7 ∧ Hard G r B))
    (d : Delivers G W y 1) : False := by
  obtain ⟨m,t⟩ := shot_win h p a
  obtain ⟨b,yb,br⟩ := a.1.2.2
  have le : leBoard (addBoard (shot F B y) W) B := by
    intro v
    have q := l v
    have s := shot_le F B y v
    unfold rem at q; unfold addBoard; omega
  have sol := near_two br (move_one (k:=2) yb (delivers_plus (i:=3) (j:=1) t d))
  rcases cost with c|⟨c,h'⟩
  · have k := h.cheap _ le sol
    rw [mass_add] at k; omega
  have k := h' _ le sol
  rw [mass_add] at k; omega

theorem no_four (h : Hard G r B) (p : Packed G B) (a : Hot F B y)
    {W : Board V} (l : leBoard W (rem F B y)) (cost : mass G W ≤ 7)
    (d : Delivers G W y 1) : False :=
  no_four_at h.guard p a l (.inr ⟨cost,h⟩) d

theorem short_four (h : Guard G r B) (p : Packed G B) (a : Hot F B y)
    {W : Board V} (l : leBoard W (rem F B y)) (cost : mass G W ≤ 6)
    (d : Delivers G W y 1) : False :=
  no_four_at h p a l (.inl cost) d

def Lost (F : TokenFrame G r) (B : Board V) (y x : V) :=
  Feed F y x ∧ 0 < B x ∧ B x % 2 = 0

theorem lost_tax (l : Lost F B y x) : loadAt F B y + 1 ≤ 2 * F.got B y := by
  classical
  rw [← mass_single G x 1]
  unfold mass loadAt TokenFrame.got
  rw [← total_scale_left,← total_add]
  apply total_le_total
  intro u _
  by_cases e : u=x
  · subst u
    have f : Outer G r x ∧ F.a x = y := l.1
    have := l.2.1
    have := l.2.2
    simp only [single,ite_true,ite_eq_left f]; omega
  simp only [single,ite_eq_right e]; split <;> omega

theorem red_clear (h : Guard G r B) (p : Packed G B) (a : Red F B y) :
    ∀ x, ¬ Lost F B y x := by
  intro x l
  have := lost_tax l
  have t := a.2
  obtain ⟨u,v,_⟩ := info h p a.1
  rw [ite_eq_left (show 0 < B y from u)] at t
  omega

theorem lost_unique (h : Guard G r B) (p : Packed G B) (a : Hot F B y)
    (l : Lost F B y x) (l' : Lost F B y u) : x=u := by
  classical
  apply Classical.byContradiction
  intro ne
  have tax : loadAt F B y + mass G (addBoard (single x 1) (single u 1)) ≤ 2 * F.got B y := by
    unfold mass loadAt TokenFrame.got
    rw [← total_scale_left,← total_add]
    apply total_le_total
    intro v _
    by_cases e : v=x
    · subst v
      have f : Outer G r x ∧ F.a x = y := l.1
      have := l.2.1
      have := l.2.2
      simp only [addBoard,single,ite_true,ite_eq_right ne,ite_eq_left f]; omega
    by_cases i : v=u
    · subst v
      have f : Outer G r u ∧ F.a u = y := l'.1
      have := l'.2.1
      have := l'.2.2
      simp only [addBoard,single,ite_true,ite_eq_right e,ite_eq_left f]; omega
    simp only [addBoard,single,ite_eq_right e,ite_eq_right i]; split <;> omega
  rw [mass_add,mass_single,mass_single] at tax
  have t := a.2
  obtain ⟨b,c,_⟩ := info h p a
  rw [ite_eq_left (show 0 < B y from b)] at t
  omega
end TenCross
#print axioms TenCross.no_four
#print axioms TenCross.lost_unique
