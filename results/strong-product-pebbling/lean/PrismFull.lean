import PrismRoute
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Far
namespace Prepub.Prism
set_option maxHeartbeats 1900000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {C F : Board V} {x y z u : V}

theorem price_single (L : Levels G r) (v : V) (a : Nat) :
    price3 L (single v a)=cost3 L v*a := by
  have b : (fun z => cost3 L z * single v a z)=single v (cost3 L v*a) := by
    funext z; by_cases h : z=v <;> simp [single,h]
  unfold price3; rw [b,mass_single]

omit [DecidableEq V] in
theorem price_add (L : Levels G r) (A B : Board V) :
    price3 L (addBoard A B)=price3 L A+price3 L B := by
  simp only [price3,mass,addBoard,Nat.mul_add,total_add]

def Full (L : Levels G r) (C : Board V) (u : V) := ∃ A, leBoard A C ∧
  price3 L A=6 ∧ Delivers G A u 3 ∧
    ∀ v, v≠u → A v%2=0 ∧ (0<A v → L.d v=3 ∧ Home L v u)

theorem backward (du : L.d u=2) (dx : L.d x=3) (e : G.adj x y) (dy : L.d y=2)
    (own : y=u → Home L x u) (h : Full L (sweep C x y) u) : Full L C u := by
  obtain ⟨A,w,b,k,l⟩ := h
  by_cases fit : A y ≤ C y
  · refine ⟨A,?_,b,k,l⟩
    intro i; have t := w i
    by_cases g : i=y
    · subst i; exact fit
    by_cases a : i=x
    · subst i; simp [sweep] at t; omega
    simpa [sweep,a,g] using t
  have c : y=u := by
    apply Classical.byContradiction; intro i
    have := ((l y i).2 (by omega)).1; omega
  subst y
  let n := A u-C u
  let B v := if v=u then C u else A v
  have eq : addBoard B (single u n)=A := by
    funext i; by_cases a : i=u <;> simp [B,single,addBoard,n,a] <;> omega
  have j : A x=0 := by
    have t := w x; simp [sweep] at t
    have := (l x (ne e)).1; omega
  have q : 2*n≤C x := by
    have t := w u; simp [sweep,Ne.symm (ne e)] at t
    unfold n; omega
  refine ⟨addBoard B (single x (2*n)),?_,?_,?_,?_⟩
  · intro v
    by_cases a : v=x
    · subst v; simp [addBoard,single,B,ne e,j,q]
    by_cases g : v=u
    · subst v; simp [addBoard,single,B,Ne.symm (ne e)]
    simpa [sweep,a,g,addBoard,single,B] using w v
  · rw [← eq,price_add,price_single] at b
    rw [price_add,price_single]
    simp [cost3,dx,du] at b ⊢; omega
  · have a := reach_add_left G B (reach_edge_push G e n)
    rw [eq] at a
    obtain ⟨D,z,t⟩ := k; exact ⟨D,reach_trans a z,t⟩
  intro v g
  by_cases a : v=x
  · subst v; simp [B,addBoard,single,ne e,j,dx,own rfl]
  simpa [B,addBoard,single,g,a] using l v g

theorem Tight.full (t : Tight L C F) (du : L.d u=2) (f : Free C F u) : Full L C u := by
  induction n : mass G C using Nat.strongRecOn generalizing C F with
  | ind j ih =>
    by_cases a : ∃ w, L.d w=3 ∧ 2≤C w
    · obtain ⟨x,y,F',i,k,e,d,b,h,w,_⟩ := t.route du f a
      exact backward du i e d b (ih _ (by have := less e k; omega) h w rfl)
    have q := t.finish_two du f (fun w d => Nat.le_of_not_gt (fun k => a ⟨w,d,k⟩))
    refine ⟨single u 3,?_,?_,⟨_,.refl _,by simp [single]⟩,?_⟩
    · intro v; by_cases i : v=u <;> simp [single,i,q]
    · rw [price_single]; simp [cost3,du]
    intro v g; simp [single,g]

theorem push_four (h : Denied L C) (du : L.d u=2) (p : Full L C u)
    (B : Board V) (cheap : price3 L B≤4) (s : Solves G B u)
    (sub : ∀ v, B v≤C v)
    (disj : ∀ v, 0<B v → L.d v=3 ∧ (¬Home L v u ∨ (B v=1 ∧ C v%2=1))) : False := by
  obtain ⟨A,t,q,k,l⟩ := p
  obtain ⟨D,w,i⟩ := meet k s
  obtain ⟨Y,a,b⟩ := delivers_of_walkLen G (B:=D) (k:=1) (L.walks u) (by rw [du]; omega)
  apply h.ten (addBoard A B) _ (by rw [price_add,q]; omega) ⟨_,reach_trans w a,b⟩
  intro v; unfold addBoard
  have := t v
  by_cases z : 0<B v
  · obtain ⟨d,r⟩ := disj v z
    obtain ⟨g,o⟩ := l v (fun i => by subst v; omega)
    rcases r with r|r
    · have p : A v≤0 := Nat.le_of_not_gt (fun i => r (o i).2)
      have := sub v; omega
    omega
  omega
end Prepub.Prism
