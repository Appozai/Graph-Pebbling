import OrbitNine
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}
open TenAtoms
variable {m a k n : Nat} {A C : V → Prop}

namespace AtGate
def Expensive (G : Graph V) (r : V) (B : Board V) : Prop :=
  ∀ W, leBoard W B → Solves G W r → 11 ≤ mass G W

theorem Expensive.co (h : Expensive G r B) : Costly G r B :=
  fun _ l d => Nat.le_trans (by decide : 9 ≤ 11) (h _ l d)

theorem info (h : Expensive G r B) (p : Packed G B) (a : Hot F B y) :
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

theorem shot_win (h : Expensive G r B) (p : Packed G B) (a : Hot F B y) :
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
  
theorem short_four (h : Expensive G r B) (p : Packed G B) (a : Hot F B y)
    {W : Board V} (l : leBoard W (rem F B y)) (cost : mass G W ≤ 5)
    (d : Delivers G W y 1) : False := by
  obtain ⟨m,t⟩ := shot_win h p a
  obtain ⟨b,yb,br⟩ := a.1.2.2
  have le : leBoard (addBoard (shot F B y) W) B := by
    intro v
    have q := l v
    have s := shot_le F B y v
    unfold rem at q; unfold addBoard; omega
  have sol := near_two br (move_one (k:=2) yb (delivers_plus (i:=3) (j:=1) t d))
  have k := h _ le sol
  rw [mass_add] at k; omega

theorem red_clear (h : Expensive G r B) (p : Packed G B) (a : Red F B y) :
    ∀ x, ¬ Lost F B y x := by
  intro x l
  have := lost_tax l
  have t := a.2
  obtain ⟨u,v,_⟩ := info h p a.1
  rw [ite_eq_left (show 0 < B y from u)] at t
  omega

theorem wall (h : Expensive G r B) (p : Packed G B) (a : Hot F B y) :
    Stop G (rem F B y) y 5 :=
  fun _ l m _ => short_four h p a l m

theorem odd_stop (h : Expensive G r B) (p : Packed G B) (a : Hot F B y) (f : Feed F y x)
    (odd : B x % 2 = 1) : Stop G (rem F B y) x 4 := by
  intro W l m zero d
  · apply short_four h p a (W:=addBoard W (single x 1)) _ _
      (move_one (k:=1) f.edge (delivers_plus (i:=1) (j:=1) d (lone x 1)))
    · intro v; by_cases e : v=x
      · subst v; simp [addBoard,single,zero,spent a.1 f,odd]
      simp [addBoard,single,e,l v]
    rw [mass_add,mass_single]; omega


theorem apart (h : Expensive G r B) (p : Packed G B) (a : Hot F B y)
    (f : Feed F y x) (g : Feed F v z) (n : v ≠ y) (b : 3 ≤ B z)
    (odd : B x % 2 = 1) (q : G.adj z u) (t : G.adj u x) : B u ≠ 1 := by
  intro one
  have bz : 3 ≤ rem F B y z := by rw [intact a.1 g n]; exact b
  have ny : u ≠ y := fun e => first (wall h p a) (by decide) (by omega : 2 ≤ rem F B y z) (e ▸ q)
  have c := still a (by omega : 0 < B u) ny (fun l => by have := l.2.2; omega)
  exact no_way (odd_stop h p a f odd) (by decide) bz (fun e => n (g.2.symm.trans (by rw [e]; exact f.2)))
    (.inr ⟨u,q,t,c⟩)

theorem lone_red (h : Expensive G r B) (p : Packed G B) (a : Red F B y)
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
  obtain ⟨w,wx,zero,q⟩ := route (by decide : 4 ≤ 4) (diam x) zx (odd_stop h p a.1 f odd) b
    (fun u e l => by have := pos u e; omega)
  have wy : w ≠ y := fun e => no_way (wall h p a.1) (by decide) b
    (fun t => TokenFrame.not_outer_of_mid a.1.1 (t ▸ g.1)) (e ▸ q)
  have := still a.1 (p x bx w (G.symm wx)) wy (red_clear h p a w)
  omega
open Classical in
theorem row_bound (h : Expensive G r B) (p : Packed G B) (F : TokenFrame G r) (m : Mid G r y) :
    B y + (if 0 < B y then 1 else 0) + loadAt F B y + (if Leak F B y then 1 else 0) ≤
    2 + 2*(if F.Big B y then 1 else 0) + (if Hot F B y then 1 else 0) + (if Red F B y then 1 else 0) := by
  by_cases e : B y = 0
  · have low := light_sum p F e
    have k := F.rest_le h.co m
    have eq := F.rest_mid B m
    by_cases big : F.Big B y
    · rw [ite_eq_left big]; rw [e]; simp only [Nat.lt_irrefl,ite_false]
      split <;> omega
    have a : ¬ 2 ≤ F.rest B y := fun b => big ⟨m,b⟩
    rw [e]; simp only [Nat.lt_irrefl,ite_false]
    split <;> omega
  have t : ¬ Leak F B y := fun i => e i.1
  rw [ite_eq_right t,ite_eq_left (Nat.pos_of_ne_zero e)]
  by_cases big : F.Big B y
  · rw [ite_eq_left big]
    by_cases a : Hot F B y
    · rw [ite_eq_left a]
      have le := (info h p a).2.2.2
      rw [ite_eq_left (Nat.pos_of_ne_zero e)] at le
      by_cases j : Red F B y
      · rw [ite_eq_left j]; omega
      have b : ¬ 6 ≤ B y + 1 + loadAt F B y := fun l => j ⟨a,by rw [ite_eq_left (Nat.pos_of_ne_zero e)]; exact l⟩
      omega
    have b : ¬ 5 ≤ B y + 1 + loadAt F B y := fun l => a ⟨m,by rw [ite_eq_left (Nat.pos_of_ne_zero e)]; exact l⟩
    omega
  have a : ¬ 2 ≤ F.rest B y := fun b => big ⟨m,b⟩
  have := F.rest_mid B m
  have := bound F B y
  omega

open Classical in
theorem pressure (h : Expensive G r B) (p : Packed G B) (diam : ∀ u, Within G u)
    (high : 2*G.order + 1 + n ≤ mass G B + supportSize G B) (F : TokenFrame G r) :
    sites G (Leak F B) + 3 + n + 2*(sites G (fun v => G.adj v r ∧ B v = 0) - sites G (F.Big B)) ≤ sites G (Hot F B) := by
  let Gate := fun v => G.adj v r ∧ B v = 0
  let out := fun v => if Outer G r v then B v - 1 else 0
  have go : mass G (loadAt F B) = mass G out :=
    Seven.push (G:=G) G.verts F.a (Outer G r) (fun v => B v - 1)
  have pay : sites G (F.Big B) ≤ sites G Gate := by
    apply inject_sites (fun x v => F.z x = v)
    · intro x b
      obtain ⟨e,n⟩ := F.mid _ b.1
      exact ⟨F.z x,⟨n,F.big_nbr h.co b e n⟩,rfl⟩
    intro x y w a b e f
    exact F.z_inj h.co a b (e.trans f.symm)
  have totalBound : mass G B + supportSize G B + mass G (loadAt F B) + sites G (Leak F B) +
      mass G (single r 2) + 2*sites G Gate ≤ 2*mass G (fun _ => 1) + mass G out +
      2*sites G (F.Big B) + sites G (Hot F B) + sites G (Red F B) := by
    rw [support_count]
    unfold mass sites
    simp only [← total_scale_left,← total_add]
    apply total_le_total
    intro v _
    have off : ¬ Mid G r v → loadAt F B v = 0 := by
      intro n
      apply total_zero_of_all_zero
      intro x _
      exact ite_eq_right fun f : Outer G r x ∧ F.a x = v => n (f.2 ▸ (F.outer x f.1).2)
    simp only [Gate,out,single]
    by_cases m : Mid G r v
    · have a := row_bound h p F m
      rw [ite_eq_right m.1,ite_eq_right (fun t : G.adj v r ∧ B v = 0 => m.2.1 t.1)]
      omega
    rw [off m]
    by_cases o : Outer G r v
    · rw [ite_eq_right o.1,ite_eq_right (fun t : G.adj v r ∧ B v = 0 => o.2.1 t.1),ite_eq_left o]
      by_cases l : Leak F B v
      · rw [ite_eq_left l,l.1]; simp <;> omega
      rw [ite_eq_right l]; split <;> omega
    have nl : ¬ Leak F B v := fun t => m (t.2.resolve_left o).1
    rw [ite_eq_right nl,ite_eq_right o]
    by_cases e : v=r
    · subst v; simp [costly_root h.co,G.irrefl] <;> omega
    have near := near_of e o m
    have low := TokenFrame.near_le h.co near
    rw [ite_eq_right e]
    simp only [near,true_and]
    split <;> split <;> omega
  rw [mass_single,show mass G (fun _ => 1) = G.order from Seven.total_one] at totalBound

  change sites G (Leak F B) + 3 + n + 2*(sites G Gate - sites G (F.Big B)) ≤ _
  by_cases existsRed : ∃ y, Red F B y
  · obtain ⟨y,t⟩ := existsRed
    have a : sites G (Hot F B) ≤ 1 := by
      rw [← sites_eq (G:=G) y]
      exact sites_mono fun _ j => lone_red h p t diam j
    have b : sites G (Red F B) ≤ sites G (Hot F B) := sites_mono fun _ i => i.1
    omega
  have red : sites G (Red F B) = 0 := total_zero_of_all_zero fun v _ => ite_eq_right fun f => existsRed ⟨v,f⟩
  omega

end AtGate
end TenCross
#print axioms TenCross.AtGate.pressure
#print axioms TenCross.AtGate.apart
