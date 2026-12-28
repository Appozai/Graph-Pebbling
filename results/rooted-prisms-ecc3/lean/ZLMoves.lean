import ZLAssign
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism Prepub.Far
namespace Prepub.Zero
set_option maxHeartbeats 1500000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B : Board V} {x y z u v g : V} {Q : V → Board V}

theorem four (du : L.d u=2) {A : Board V} (d : Delivers G A u 4) : Solves G A r := by
  obtain ⟨g,e,_,f⟩ := exit du
  exact send (send d e (k:=2) (by decide)) f (by decide)

theorem Quiet.room (h : Quiet L B) (p : 7≤P G B) (du : L.d u=2) (T : Board V)
    (e : ∀ i, 0<T i → L.d i=3 ∧ G.adj i u) (l : ∀ i, 2*T i≤B i) :
    B u + mass G T ≤ 3 := by
  have b : B u≤3 := by obtain ⟨_,f,_,j⟩ := exit du; exact h.outer f j
  apply Nat.le_of_not_gt; intro k
  obtain ⟨A,m,a⟩ := trim_board G T (4-B u) (by omega)
  have t := meet (collect (G:=G) (u:=u) A (fun i c => (e i (Nat.lt_of_lt_of_le c (m i))).2))
    (show Delivers G (single u (B u)) u (B u) from ⟨_,.refl _,by simp [single]⟩)
  rw [a,show 4-B u+B u=4 by omega] at t
  apply h.ban _ (by rw [mass_add,double_m,mass_single,a]; omega) (four du t)
  intro i; have := l i; have := m i
  by_cases s : i=u
  · subst i
    have q : T u=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun c => G.irrefl _ (e u c).2))
    simp [addBoard,twice,single]; omega
  simp [addBoard,twice,single,s]; omega

theorem Quiet.limit (h : Quiet L B) (p : 7≤P G B) (a : Assignment L B Q)
    (du : L.d u=2) : B u+load G Q u≤3 :=
  h.room p du (Q u) (fun _ i => (a.legal _ _ i).2) (a.one u)

theorem Quiet.full (h : Quiet L B) (p : 7≤P G B) (a : Assignment L B Q)
    (b : load G Q u=3) (d : L.d x=3) (e : G.adj x u) :
    Q u x=B x/2 := by
  have := a.one u x
  apply Nat.le_antisymm (by omega); apply Nat.le_of_not_gt; intro k
  have m : L.d u=2 := a.site (u:=u) (by omega)
  have j := h.room p m (addBoard (Q u) (single x 1)) (by
    intro i t; by_cases w : i=x
    · subst i; exact ⟨d,e⟩
    exact (a.legal u i (by simpa [addBoard,single,w] using t)).2) (by
    intro i; by_cases w : i=x
    · subst i; simp [addBoard,single]; omega
    simpa [addBoard,single,w] using a.one u i)
  rw [mass_add,mass_single] at j
  unfold load at b; omega

def stake (Q : V → Board V) (B : Board V) (u : V) :=
  addBoard (twice (Q u)) (single u (B u))

theorem senders (a : Assignment L B Q) (k : active L B Q u) :
    ∃ A, leBoard A (stake Q B u) ∧ mass G A≤4 ∧ Delivers G A u 2 := by
  let m := min 2 (B u)
  have b := k.2
  obtain ⟨A,s,l⟩ := trim_board G (Q u) (2-m)
    (by unfold m; change 2≤B u+mass G (Q u) at b; omega)
  refine ⟨addBoard (twice A) (single u m),?_,?_,?_⟩
  · intro i; have := s i
    simp only [stake,twice,addBoard,single,m]; split <;> omega
  · rw [mass_add,double_m,mass_single,l]; unfold m; omega
  have q := meet (collect (G:=G) (u:=u) A (fun i j => (a.legal _ _ (Nat.lt_of_lt_of_le j (s i))).2.2))
    (show Delivers G (single u m) u m from ⟨_,.refl _,by simp [single]⟩)
  rw [l,show 2-m+m=2 by unfold m; omega] at q
  exact q

theorem stake_two (a : Assignment L B Q) (du : L.d u=2) (dv : L.d v=2) (n : u≠v) :
    leBoard (addBoard (stake Q B u) (stake Q B v)) B := by
  intro i
  have w (x : V) (d : L.d x=2) (z : V) : Q z x=0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun p => by have := (a.legal _ _ p).2.1; omega))
  by_cases j : i=u
  · subst i; simp [stake,addBoard,single,twice,n,w _ du]
  by_cases t : i=v
  · subst i; simp [stake,addBoard,single,twice,j,w _ dv]
  have := a.two n i
  simp [stake,addBoard,single,j,t,twice]; omega

theorem Quiet.separate (h : Quiet L B) (p : 7≤P G B) (a : Assignment L B Q)
    (i : active L B Q u) (j : active L B Q v)
    (e : G.adj u g) (f : G.adj v g) (k : G.adj g r) : u=v := by
  apply Classical.byContradiction; intro n
  obtain ⟨A,l,b,w⟩ := senders a i
  obtain ⟨D,m,c,s⟩ := senders a j
  have t := meet (send w e (k:=1) (by decide)) (send s f (k:=1) (by decide))
  apply h.ban _ (by rw [mass_add]; omega) (send t k (by decide))
  intro z; have := stake_two a i.1 j.1 n z; have := l z; have := m z
  unfold addBoard at *; omega

theorem Quiet.empty (h : Quiet L B) (p : 4≤P G B) (a : Assignment L B Q)
    (i : active L B Q u) (e : G.adj u g) (d : L.d g=1) (k : G.adj g r) : B g=0 := by
  apply Nat.eq_zero_of_le_zero; apply Nat.le_of_not_gt; intro z
  obtain ⟨A,l,b,w⟩ := senders a i
  have t := via (send w e (k:=1) (by decide)) k 1 1 (by decide)
  apply h.ban _ (by rw [mass_add,mass_single]; omega) t
  intro x
  have b := l x
  have q : Q u u=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt
    (fun p => G.irrefl _ (a.legal _ _ p).2.2))
  by_cases v : x=g
  · subst x
    have s : Q u g=0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt
      (fun p => by have := (a.legal _ _ p).2.1; omega))
    simp [stake,twice,addBoard,single,s,Ne.symm (ne e)] at b ⊢; omega
  by_cases j : x=u
  · subst x; simp [stake,twice,addBoard,single,q,v] at b ⊢; omega
  simp [stake,twice,addBoard,single,v,j] at b ⊢
  exact Nat.le_trans b (a.one u x)
end Prepub.Zero
