import ZLCount
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism Prepub.Far
open Prepub.TwoFar (mark count positive count_sel mem_sel selected two_sel)
namespace Prepub.Zero
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B : Board V} {x y z u v g : V} {Q : V → Board V} {T U : V → Prop}

def Boundary (G : Graph V) (r : V) (B : Board V) (x : V) :=
  B x%2=0 ∧ x≠r ∧ ¬G.adj x r

omit [DecidableEq V] in
theorem degree (conn : IsKConnected G 3) (x : V) (v : V) (n : x≠v) (d : ¬G.adj x v) :
    3 ≤ count G (G.adj x) := by
  classical
  apply Nat.le_of_not_gt; intro p
  let S := selected G (G.adj x)
  have l : S.length<3 := by rw [show S.length = _ from count_sel _ _]; exact p
  have mem (y) : y∈S ↔ G.adj x y := mem_sel _ _ _
  have a := conn.2 S l x v (fun i => G.irrefl _ ((mem _).mp i)) (fun i => d ((mem _).mp i))
  cases a with
  | refl => exact n rfl
  | @step _ y _ _ e w =>
    have t : y∉S := by cases w with | refl t => exact t | step t _ _ => exact t
    exact t ((mem _).mpr e)

theorem Quiet.neighbors (h : Quiet L B) (d : L.d x=3) (p : 2≤B x) :
    3≤count G (G.adj x) ∧ (∀ i, G.adj x i → Boundary G r B i) := by
  have l := L.zero
  refine ⟨degree h.conn x r (fun i => by subst x; omega) (fun e => by have := h.lip x r e; omega),?_⟩
  intro i a; have := h.lip _ _ a
  exact ⟨h.still _ _ p a,fun e => by subst i; omega,fun e => by have := h.lip _ _ e; omega⟩

omit [DecidableEq V] in
theorem card_le (G : Graph V) (l : ∀ i, T i → U i) : count G T≤count G U := by
  classical
  apply mass_mono; intro i
  by_cases j : T i
  · simp [mark,j,l i j]
  simp [mark,j]

theorem same_set (G : Graph V) (s : ∀ i, T i → U i) (l : count G U≤count G T)
    (u : U v) : T v := by
  classical
  apply Classical.byContradiction; intro n
  have b : leBoard (addBoard (mark T) (single v 1)) (mark U) := by
    intro i; by_cases a : i=v
    · subst i; simp [mark,addBoard,single,u,n]
    by_cases j : T i
    · simp [mark,addBoard,single,a,j,s i j]
    simp [mark,addBoard,single,a,j]
  have := mass_mono G b; rw [mass_add,mass_single] at this
  unfold count at l; omega

theorem Quiet.split (h : Quiet L B) :
    count G (Boundary G r B)+count G (freeGate G r B)+1=M G B := by
  classical
  rw [show 1=mass G (single r 1) from (mass_single _ _ _).symm]
  unfold count M mass; simp only [← total_add]
  apply total_congr; intro i _
  by_cases n : i=r
  · subst i; simp [mark,single,ev,Boundary,freeGate,h.root,G.irrefl]
  by_cases e : G.adj i r
  · have := h.gate e
    rcases (show B i=0 ∨ B i=1 by omega) with p|p <;>
      simp [mark,single,ev,Boundary,freeGate,n,e,p]
  by_cases q : B i%2=1
  · simp [mark,single,ev,Boundary,freeGate,n,e,q]
  simp [mark,single,ev,Boundary,freeGate,n,e,show B i%2=0 by omega]

structure Small (L : Levels G r) (B : Board V) (u g : V) : Prop where
  du : L.d u=2
  e : G.adj u g
  f : G.adj g r
  free : B g=0
  uniq : ∀ y, freeGate G r B y → y=g
  bd : count G (Boundary G r B)=3
  six : P G B=6

theorem Quiet.small (h : Quiet L B) (a : Assignment L B Q) (b : 2≤load G Q u)
    (q : P G B≤6) : ∃ g, Small L B u g := by
  have d : L.d u=2 := a.site (u:=u) (by omega)
  obtain ⟨x,t⟩ := pos (G:=G) (A:=Q u) (show 0<load G Q u by omega)
  obtain ⟨n,l⟩ := h.neighbors (a.legal _ _ t).2.1 (by have := a.one u x; omega)
  have i := card_le G l
  have := h.split; have := h.many
  obtain ⟨g,e,dg,f⟩ := exit d
  have j := h.empty (by omega) a (u:=u) ⟨d,by omega⟩ e dg f
  have k : freeGate G r B g := ⟨f,j⟩
  have m : 0<count G (freeGate G r B) := (positive _ _).mpr ⟨g,k⟩
  refine ⟨g,d,e,f,j,?_,by omega,by omega⟩
  intro y s
  exact same_set G (T:=fun z => z=g) (fun i w => w.symm ▸ k)
    (by have z := (positive G (fun z => z=g)).mpr ⟨g,rfl⟩; omega) s

theorem Quiet.deep (h : Quiet L B) (a : Assignment L B Q) (b : 2≤load G Q u)
    (s : Small L B u g) (l : 2≤B y) : L.d y=3 := by
  have d := h.depth l; have := L.bound y
  by_cases i : L.d y=2
  · obtain ⟨z,e,_,f⟩ := exit i
    have empty := (thm_odd2pp_failure_structure_part4 _ h.con _ _ (Nat.le_refl _) _ h.fail).2.1 y z e f l
    have j := s.uniq z ⟨f,empty⟩; subst z
    obtain ⟨A,c,k⟩ := trim_board G (Q u) 2 b
    have w := collect (G:=G) (u:=u) A (fun i p => (a.legal u i (Nat.lt_of_lt_of_le p (c i))).2.2)
    rw [k] at w
    have t := meet (send w s.e (k:=1) (by decide)) (parcel e 1)
    apply False.elim; apply h.ban _ (by rw [mass_add,double_m,mass_single,k]; have := s.six; omega)
      (send t s.f (by decide))
    intro v; have := c v; have := a.one u v
    by_cases n : v=y
    · subst v
      have z : Q u y=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt
        (fun p => by have := (a.legal u y p).2.1; omega))
      simp [addBoard,single,twice]; omega
    simp [addBoard,single,twice,n]; omega
  omega
end Prepub.Zero
