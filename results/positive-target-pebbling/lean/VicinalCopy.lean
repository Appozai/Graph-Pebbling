import VicinalExact
open GraphPebbling.Core GraphPebbling.PaperF
namespace Prepub.Vicinal
open Prepub.Demand Prepub.Payment TargetSaving
variable {V : Type} {G : Graph V} {x y z : V} {B C D E A : Board V}
    {k t : Nat}

open Prepub.Clone
variable [DecidableEq V]

theorem copies_near (G : Graph V) (x : V) :
    ∀ i j : Option V, fold x i = x → fold x j = x →
    ∀ u, Near (graph G x) u i → Near (graph G x) u j := by
  intro i j a b u w
  by_cases q:u=j
  · exact .inl q
  right; refine ⟨q,?_⟩
  rcases w with rfl|e
  · exact .inl (a.trans b.symm)
  rw [←a.trans b.symm]
  exact e.2

theorem copy_loss (bad : ¬ Delivers G C x t) :
    ¬ Delivers (graph G x) (extend C 1) (some x) t := by
  intro win
  have d : Below (graph G x) none (some x) :=
    fun u e => copies_near G x _ _ rfl rfl u (.inr e)
  rw [show extend C 1 = addBoard (extend C 0) (single none 1) by
    funext i; cases i <;> simp [addBoard,single,extend]] at win
  obtain ⟨U,r,p⟩ := ignore_one (C:=extend C 0) rfl (by simp) d win
  obtain ⟨W,q,w⟩ := GraphPebbling.PaperE.weakHom_reach (G:=graph G x) (H:=G) (f:=fold x)
    (fun e => e.2) r
  rw [folded,show addBoard C (single x 0) = C by funext i; simp [addBoard,single]] at q
  exact bad ⟨_,q,Nat.le_trans p (Nat.le_trans
    (pushBoard_ge_point (graph G x) (fold x) U (some x)) (w x))⟩

/-- The one-unit general upper bound is attained at the duplicated root. -/
theorem copy_price (h : Connected G) (ord : 2 ≤ G.order) (x : V) (pos : 0 < t) :
    piRooted (graph G x) (connected h x) (some x) t = piRooted G h x t + 1 := by
  apply Nat.le_antisymm
  · exact piRooted_le_of_upper _ _ _ _ (fun _ m => old_root h ord m)
  have a : piRooted G h x 1 ≤ piRooted G h x t := by
    apply piRooted_le_of_upper
    intro A m; obtain ⟨F,w,g⟩ := (piRooted_spec G h x _).1 A m
    exact ⟨F,w,by omega⟩
  have := GraphPebbling.PaperD.piRooted_ge_order G h x
  obtain ⟨B,m,b⟩ := (piRooted_spec G h x t).2 (by omega)
  have l := piRooted_gt_of_fail _ (connected h x) _ _ (copy_loss b)
  rw [weigh] at l; omega

theorem copy_global (h : Connected G) (ord : 2 ≤ G.order) (pos : 0 < t)
    (worst : piRooted G h x t = piK G h t) :
    piK (graph G x) (connected h x) t = piK G h t + 1 := by
  have q := piRooted_le_piK _ (connected h x) (some x) t
  rw [copy_price h ord x pos,worst] at q
  exact Nat.le_antisymm (price h ord x t) q

theorem split_price (h : Connected G) (ord : 2 ≤ G.order) (x : V)
    {a b : Nat} (p : 0 < a) (q : 0 < b) :
    piDist (graph G x) (connected h x) (extend (single x a) b) = piRooted G h x (a+b) := by
  obtain ⟨z,ne⟩ : ∃ z, z ≠ x := by
    apply Classical.byContradiction; intro no
    cases e : G.verts with
    | nil => simp [Graph.order,e] at ord
    | cons i l =>
      cases d : l with
      | nil => simp [Graph.order,e,d] at ord
      | cons j k =>
        have n := G.nodup; rw [e,d] at n
        have r : i = x := Classical.byContradiction (fun a => no ⟨i,a⟩)
        have s : j = x := Classical.byContradiction (fun a => no ⟨j,a⟩)
        simp [r,s] at n
  let T := extend (single x a) b
  have inside (i) (r : 0 < T i) : fold x i = x := by
    cases i with
    | none => rfl
    | some v =>
      by_cases l:v=x
      · exact l
      simp [T,extend,single,l] at r
  have tw : Twins (graph G x) T := fun i j r s => copies_near G x i j (inside _ r) (inside _ s)
  have u := exact_twins (connected h x) tw (y:=some x) (z:=some z)
    (by simp [T,extend,single,p]) (by simp [T,extend,single,ne])
  have m : mass (graph G x) T = a+b := by unfold T; rw [weigh,mass_single,Nat.add_comm]
  have v : marks T = extend (single x 1) 1 := by
    funext i; cases i with
    | none => simp [marks,T,extend,q]
    | some i => by_cases l:i=x <;> simp [marks,T,extend,single,l,p]
  rw [m,copy_price h ord x (by omega),←marks_count,v,weigh,mass_single] at u
  change piDist _ _ T = _
  omega

end Prepub.Vicinal
