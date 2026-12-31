import CrossJoint
open GraphPebbling.Core GraphPebbling.PaperD Seven Prepub Prepub.Prism Prepub.EccTwo TenNext
namespace TenCross
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r x y z u v w : V}
variable {B R : Board V} {F : TokenFrame G r}

theorem light_sum (p : Packed G B) (F : TokenFrame G r) (e : B w = 0) :
    loadAt F B w ≤ F.got B w := by
  apply total_le_total
  intro v _
  split
  next f =>
    have t : Feed F w v := f
    have low : ¬ 3 ≤ B v := fun b => by have := p v b w t.edge; omega
    omega
  next => omega

theorem charge (h : Guard G r B) (p : Packed G B) (a : Hot F B y)
    (i : Donor F B y v x) (wy : G.adj w y) (zero : rem F B y w = 0)
    (q : Way G (rem F B y) x w) : Lost F B y w ∨ Leak F B w := by
  classical
  by_cases bw : B w = 0
  case neg =>
    left
    exact Classical.byContradiction fun j => by
      have := still a (Nat.pos_of_ne_zero bw) (diff wy) j
      omega
  have b := i.free a
  obtain ⟨W,l,m,d,_,wx,_⟩ := q.play b (fun f => by subst w; omega)
  have wr := avoids_gate h p a wy l m d
  have nr : w ≠ r := fun e => a.1.2.1 (e ▸ G.symm wy)
  refine .inr ⟨bw,?_⟩
  by_cases wo : Outer G r w
  · exact .inl wo
  have mw : Mid G r w := ⟨nr,wr,Classical.byContradiction fun no => wo ⟨nr,wr,no⟩⟩
  refine .inr ⟨mw,?_⟩
  suffices F.got B w + mass G (single x 2) ≤ mass G W by rw [mass_single] at this; omega
  unfold TokenFrame.got mass
  rw [← total_add]
  apply total_le_total
  intro u _
  by_cases ux : u=x
  · subst u
    have no : ¬ (Outer G r x ∧ F.a x = w) := fun f => by
      have t : Feed F w x := f
      have := p x i.large w t.edge; omega
    simp [single,no,wx]
  rw [show single x 2 u = 0 by simp [single,ux]]
  split
  next f =>
    have feed : Feed F w u := f
    have low : ¬ 3 ≤ B u := fun t => by have := p u t w feed.edge; omega
    by_cases paid : W u = 0
    · by_cases act : 2 ≤ B u
      · have le : leBoard (addBoard W (single u 2)) (rem F B y) := by
          intro z
          by_cases zu : z=u
          · subst z; simp [addBoard,single,paid,intact a.1 feed (diff wy),act]
          simp [addBoard,single,zu,l z]
        exact False.elim (short_four h p a le (by rw [mass_add,mass_single]; omega)
          (move_one (k:=1) wy (delivers_plus (i:=1) (j:=1) d (move_one (k:=1) feed.edge (lone u 2)))))
      omega
    omega
  next => omega

open Classical in
theorem inject_sites {A C : V → Prop} (P : V → V → Prop)
    (ex : ∀ x, A x → ∃ w, C w ∧ P x w)
    (one : ∀ x v w, A x → A v → P x w → P v w → x=v) :
    sites G A ≤ sites G C := by
  let D := fun v => if h : A v then Classical.choose (ex v h) else v
  have ok : ∀ v, A v → C (D v) ∧ P v (D v) := by
    intro v x
    simp only [D,dite_eq_left x]
    exact Classical.choose_spec (ex v x)
  unfold sites
  rw [← Seven.push (G:=G) G.verts D A (fun _ => 1)]
  apply total_le_total
  intro w _
  by_cases hit : ∃ v, A v ∧ D v = w
  · obtain ⟨v,a,e⟩ := hit
    subst w
    rw [ite_eq_left (ok v a).1]
    apply Nat.le_trans _ (Nat.le_of_eq (total_ite_eq G.nodup (G.complete v) 1))
    apply total_le_total
    intro x _
    split
    next f =>
      have z := (ok x f.1).2
      rw [f.2] at z
      rw [ite_eq_left (one x v _ f.1 a z (ok v a).2)]
      omega
    next => omega
  have e : total G.verts (fun x => if A x ∧ D x=w then 1 else 0) = 0 :=
    total_zero_of_all_zero fun x _ => ite_eq_right fun h => hit ⟨x,h⟩
  rw [e]; omega

theorem count (h : Guard G r B) (p : Packed G B) (diam : ∀ u, Within G u) (F : TokenFrame G r) :
    sites G (Hot F B) + sites G (Red F B) ≤ sites G (Leak F B) + 2 := by
  classical
  by_cases existsRed : ∃ y, Red F B y
  · obtain ⟨y,t⟩ := existsRed
    have a : sites G (Hot F B) ≤ 1 := by
      rw [← sites_eq (G:=G) y]
      exact sites_mono fun _ j => lone_red h p t diam j
    have b : sites G (Red F B) ≤ sites G (Hot F B) := sites_mono fun _ i => i.1
    omega
  have red : sites G (Red F B) = 0 := total_zero_of_all_zero fun v _ => ite_eq_right fun f => existsRed ⟨v,f⟩
  by_cases enough : 1 ≤ sites G (Hot F B)
  case neg => omega
  obtain ⟨y,a⟩ := sites_some enough
  have one : sites G (Lost F B y) ≤ 1 := by
    by_cases pos : 1 ≤ sites G (Lost F B y)
    · obtain ⟨x,l⟩ := sites_some pos
      rw [← sites_eq (G:=G) x]
      exact sites_mono fun _ i => lost_unique h p a i l
    omega
  let P := fun v w => G.adj w y ∧ rem F B y w = 0 ∧
    ∃ x, Donor F B y v x ∧ Way G (rem F B y) x w
  have ub : sites G (fun v => Hot F B v ∧ v ≠ y) ≤
      sites G (fun w => Lost F B y w ∨ Leak F B w) := by
    apply inject_sites P
    · rintro v ⟨j,n⟩
      obtain ⟨x,f,b⟩ := (info h p j).2.2.1
      have i : Donor F B y v x := ⟨j,n,f,b⟩
      obtain ⟨w,e,t,q⟩ := i.seek diam h p a
      exact ⟨w,charge h p a i e t q,e,t,x,i,q⟩
    rintro u v w _ _ ⟨e,t,x,i,q⟩ ⟨_,_,z,j,s⟩
    exact single_owner h p a i j e t q s
  have t := sites_or (G:=G) (Lost F B y) (Leak F B)
  have f := sites_drop (G:=G) a
  omega
end TenCross
#print axioms TenCross.count
