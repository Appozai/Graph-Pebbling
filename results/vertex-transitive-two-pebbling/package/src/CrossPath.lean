import CrossRows
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

theorem diff (e : G.adj x u) : x ≠ u := fun h => G.irrefl _ (h ▸ e)

def Stop (G : Graph V) (R : Board V) (y : V) (k : Nat) :=
  ∀ W, leBoard W R → mass G W ≤ k → W y = 0 → Delivers G W y 1 → False

theorem wall (h : Guard G r B) (p : Packed G B) (a : Hot F B y) :
    Stop G (rem F B y) y 6 :=
  fun _ l m _ => short_four h p a l m

theorem first {k : Nat} (s : Stop G R y k) (n : 2 ≤ k) (b : 2 ≤ R z) (e : G.adj z y) : False := by
  apply s (single z 2) _ _ (by simp [single,Ne.symm (diff e)]) (move_one (k:=1) e (lone z 2))
  · intro v; by_cases i : v=z <;> simp [single,i,b]
  · rw [mass_single]; omega

def Way (G : Graph V) (R : Board V) (z w : V) :=
  G.adj z w ∨ ∃ u, G.adj z u ∧ G.adj u w ∧ 1 ≤ R u

def toll (z u : V) := addBoard (single z 2) (single u 1)
theorem relay (zu : G.adj z u) (uw : G.adj u w) : Delivers G (toll z u) w 1 :=
  move_one (k:=1) uw (delivers_plus (i:=1) (j:=1) (move_one (k:=1) zu (lone z 2)) (lone u 1))

theorem Way.play (q : Way G R z w) (b : 3 ≤ R z) (eq : z ≠ w) :
    ∃ W : Board V, leBoard W R ∧ mass G W ≤ 3 ∧ Delivers G W w 1 ∧
      W w = 0 ∧ W z = 2 ∧ ∀ v, W v ≠ 0 → (v=z ∧ W v = 2) ∨ (G.adj z v ∧ G.adj v w ∧ W v = 1) := by
  rcases q with e | ⟨u,f,g,t⟩
  · refine ⟨single z 2,?_,by rw [mass_single]; decide,move_one (k:=1) e (lone z 2),?_,by simp [single],?_⟩
    · intro v; by_cases a : v=z <;> simp [single,a] <;> omega
    · simp [single,Ne.symm (diff e)]
    · intro v v0
      have i : v=z := Classical.byContradiction fun n => v0 (by simp [single,n])
      exact .inl ⟨i,by simp [single,i]⟩
  refine ⟨toll z u,?_,by rw [toll,mass_add,mass_single,mass_single]; decide,relay f g,?_,by simp [toll,addBoard,single,diff f],?_⟩
  · intro v
    by_cases a : v=z
    · subst v; simp [toll,addBoard,single,diff f]; omega
    by_cases i : v=u
    · subst v; simp [toll,addBoard,single,a,t]
    simp [toll,addBoard,single,a,i]
  · simp [toll,addBoard,single,Ne.symm eq,Ne.symm (diff g)]
  · intro v v0
    by_cases a : v=z
    · exact .inl ⟨a,by simp [toll,addBoard,single,a,diff f]⟩
    have i : v=u := Classical.byContradiction fun n => v0 (by simp [toll,addBoard,single,a,n])
    subst v; exact .inr ⟨f,g,by simp [toll,addBoard,single,a]⟩

theorem block {k : Nat} (s : Stop G R y k) (n : 4 ≤ k) (b : 3 ≤ R z)
    (ny : z ≠ y) (q : Way G R z w) (wy : G.adj w y) : R w = 0 := by
  by_cases i : z=w
  · subst w; exact (first s (by omega) (by omega : 2 ≤ R z) wy).elim
  obtain ⟨W,l,m,d,o,_,j⟩ := q.play b i
  have zero : W y = 0 := by
    apply Classical.byContradiction; intro t
    rcases j y t with e | f
    · exact ny e.1.symm
    exact first s (by omega) (by omega : 2 ≤ R z) f.1
  apply Nat.eq_zero_of_not_pos
  intro t
  apply s (addBoard W (single w 1)) _ _ (by simp [addBoard,single,zero,Ne.symm (diff wy)]) (move_one (k:=1) wy (delivers_plus (i:=1) (j:=1) d (lone w 1)))
  · intro v; by_cases e : v=w
    · subst v; simp [addBoard,single,o]; omega
    simp [addBoard,single,e,l v]
  rw [mass_add,mass_single]; omega

theorem no_way {k : Nat} (s : Stop G R y k) (n : 3 ≤ k) (b : 3 ≤ R z)
    (ny : z ≠ y) (q : Way G R z y) : False := by
  obtain ⟨W,l,m,d,o,_⟩ := q.play b ny
  exact s W l (by omega) o d

theorem route {k : Nat} (size : 4 ≤ k) (d : Within G y) (ny : z ≠ y) (s : Stop G R y k) (b : 3 ≤ R z)
    (near : ∀ u, G.adj z u → R u = 0 → G.adj u y) :
    ∃ w, G.adj w y ∧ R w = 0 ∧ Way G R z w := by
  obtain ⟨l,lk,path⟩ := d z
  cases path with
  | refl => exact (ny rfl).elim
  | @step _ u _ _ f t =>
    cases t with
    | refl => exact (first s (by omega) (by omega : 2 ≤ R z) f).elim
    | @step _ w _ _ g t =>
      by_cases b0 : R u = 0
      · exact ⟨u,near u f b0,b0,.inl f⟩
      cases t with
      | refl => exact (no_way s (by omega) b ny (.inr ⟨u,f,g,by omega⟩)).elim
      | step e t =>
        cases t with
        | step => omega
        | refl =>
          have q : Way G R z w := .inr ⟨u,f,g,by omega⟩
          exact ⟨w,e,block s (by omega) b ny q e,q⟩

theorem still (a : Hot F B y)
    (byx : 0 < B u) (nu : u ≠ y) (l : ¬ Lost F B y u) : 1 ≤ rem F B y u := by
  by_cases f : Feed F y u
  · rw [spent a.1 f]
    have : ¬ B u % 2 = 0 := fun e => l ⟨f,byx,e⟩
    omega
  rw [off nu f]; exact byx

theorem odd_stop (h : Guard G r B) (p : Packed G B) (a : Hot F B y) (f : Feed F y x)
    (odd : B x % 2 = 1) : Stop G (rem F B y) x 5 := by
  intro W l m zero d
  · apply short_four h p a (W:=addBoard W (single x 1)) _ _
      (move_one (k:=1) f.edge (delivers_plus (i:=1) (j:=1) d (lone x 1)))
    · intro v; by_cases e : v=x
      · subst v; simp [addBoard,single,zero,spent a.1 f,odd]
      simp [addBoard,single,e,l v]
    rw [mass_add,mass_single]; omega


theorem apart (h : Guard G r B) (p : Packed G B) (a : Hot F B y)
    (f : Feed F y x) (g : Feed F v z) (n : v ≠ y) (b : 3 ≤ B z)
    (odd : B x % 2 = 1) (q : G.adj z u) (t : G.adj u x) : B u ≠ 1 := by
  intro one
  have bz : 3 ≤ rem F B y z := by rw [intact a.1 g n]; exact b
  have ny : u ≠ y := fun e => first (wall h p a) (by decide) (by omega : 2 ≤ rem F B y z) (e ▸ q)
  have c := still a (by omega : 0 < B u) ny (fun l => by have := l.2.2; omega)
  exact no_way (odd_stop h p a f odd) (by decide) bz (fun e => n (g.2.symm.trans (by rw [e]; exact f.2)))
    (.inr ⟨u,q,t,c⟩)

theorem lone_red (h : Guard G r B) (p : Packed G B) (a : Red F B y)
    (diam : ∀ u, Within G u) (j : Hot F B v) : v=y := by
  apply Classical.byContradiction; intro n
  obtain ⟨x,f,bx⟩ := (info h p a.1).2.2.1
  obtain ⟨z,g,bz⟩ := (info h p j).2.2.1
  have b : 3 ≤ rem F B y z := by rw [intact a.1.1 g n]; exact bz
  have odd : B x % 2 = 1 := by
    have t : ¬ B x % 2 = 0 := fun e => red_clear h p a x ⟨f,by omega,e⟩
    omega
  have zx : z ≠ x := fun e => n (g.2.symm.trans (by rw [e]; exact f.2))
  have pos : ∀ u, G.adj z u → 1 ≤ rem F B y u := by
    intro u q
    have ny : u ≠ y := fun e => first (wall h p a.1) (by decide) (by omega : 2 ≤ rem F B y z) (e ▸ q)
    exact still a.1 (p z bz u q) ny (red_clear h p a u)
  obtain ⟨w,wx,zero,q⟩ := route (by decide : 4 ≤ 5) (diam x) zx (odd_stop h p a.1 f odd) b
    (fun u e l => by have := pos u e; omega)
  have wy : w ≠ y := fun e => no_way (wall h p a.1) (by decide) b
    (fun t => TokenFrame.not_outer_of_mid a.1.1 (t ▸ g.1)) (e ▸ q)
  have := still a.1 (p x bx w (G.symm wx)) wy (red_clear h p a w)
  omega
end TenCross
#print axioms TenCross.lone_red
#print axioms TenCross.apart
