import SevenRigid

/-! # Seven pairs: the price as a barrier, and joined full groups
    `barrier`: under the price hypothesis pairs placed anywhere win, as long as not too many other sites are
    empty. The pairs need not be those of the board.
    `joined_win`: two full groups in one component win inside it.
    `seven_joined`: a losing board with seven pairs and no fill move left has two joined full groups.
    `joined_five`: if every empty site next to their component is next to the root, and the component is not
    next to the root, then the component holds at least five pairs.
    The seven-pair case itself (`LeafSeven`) stays open. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

open Classical in
/-- **Barrier.** `u v` pairs at `v`, one more pebble on every site outside `Y`. -/
theorem barrier {C : Board V} (all : Priced G r C) (u : V → Nat) (Y : V → Prop)
    (few : sites G Y + pairSum G C ≤ evenCount G C + 2 * mass G u + 1) :
    Solves G (fun v => (if Y v then 0 else 1) + 2 * u v) r := by
  refine all _ ?_
  have one : ∀ l : List V, total l (fun _ => 1) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [total,List.length_cons] at *; omega
  have a : mass G (fun v => (if Y v then 0 else 1) + 2 * u v) + sites G Y = G.order + 2 * mass G u := by
    unfold mass sites
    rw [← total_scale_left,← total_add,show G.order = total G.verts (fun _ => 1) from (one _).symm,← total_add]
    refine total_congr fun v _ => ?_
    by_cases h : Y v <;> simp [h] <;> omega
  have b := evenCount_add_oddCount G C
  omega

/-- **Joined groups win** inside their component. -/
theorem joined_win {C A B : Board V} {h w h' w' : V} (odd : ∀ v, C v = 0 ∨ C v % 2 = 1)
    (f : FullAt G r C A h w) (f' : FullAt G r C B h' w') (le : ∀ x, A x + B x ≤ C x) (c : Comp G C h h') :
    Gives G C (Comp G C h) (single r 1) := by
  obtain ⟨x,hx⟩ := some_site (G := G) (U := B) (by have := f'.four; omega)
  have ex := f'.even x
  have cx : Comp G C h x := c.trans (.step c.right (G.symm (f'.near x hx)) (.refl (by have := le x; omega)))
  obtain ⟨W,i,t,win⟩ := home_tight odd f c
  refine Gives.of_solves (W := addBoard (single x 2) W) (fun v => ?_) (fun v hv => ?_)
    (win _ (move_one (k := 1) (f'.near x hx) (lone x 2)))
  · by_cases e : v = x
    · subst e
      have := t v; have := odd v; have := le v; have := f.even v
      simp only [addBoard,single,if_true]; omega
    · have := i.le v; simp only [addBoard,single,if_neg e]; omega
  · by_cases e : v = x
    · exact e ▸ cx
    · exact i.on v (by simp only [addBoard,single,if_neg e] at hv; omega)

/-- **Only joined groups are left.** Seven pairs, no fill move, a loss: two full groups share a component. -/
theorem seven_joined {C : Board V} (conn : IsKConnected G 2) (d : Within G r) (seven : pairSum G C = 7)
    (root : C r = 0) (all : Priced G r C) (co : Costly G r C) (ff : FillFree G C) (three : 3 ≤ evenCount G C)
    (fail : ¬ Delivers G C r 2) :
    ∃ (A B : Board V) (h w h' w' : V), FullAt G r C A h w ∧ FullAt G r C B h' w' ∧
      (∀ x, A x + B x ≤ C x) ∧ Comp G C h h' := by
  apply Classical.byContradiction
  intro no
  have zero : ∀ v, C v % 2 = 0 → C v = 0 := fun v h => by have := ff.1 v; omega
  obtain ⟨q,hb,s⟩ := stage_of d all root co ff fail fun A B h w h' w' a b le cc =>
    no ⟨A,B,h,w,h',w',a,b,le,cc⟩
  have e := even_empty (G := G) root ff.1
  have f := few_empty all root zero
  have f' : sites G (fun v => C v = 0 ∧ v ≠ r) = sites G (fun v => v ≠ r ∧ C v = 0) :=
    Nat.le_antisymm (sites_mono fun v h => ⟨h.2,h.1⟩) (sites_mono fun v h => ⟨h.2,h.1⟩)
  exact s.none (k := pairSum G C - 2 - sites G (fun v => v ≠ r ∧ C v = 0)) (by omega) (by omega) (by omega)
    conn d

/-- **At least five pairs** in the component of two joined full groups, if its rim consists of doors. -/
theorem joined_five {C A B : Board V} {h w h' w' : V} (seven : 7 ≤ pairSum G C) (root : C r = 0)
    (all : Priced G r C) (odd : ∀ v, C v = 0 ∨ C v % 2 = 1) (fail : ¬ Delivers G C r 2)
    (f : FullAt G r C A h w) (f' : FullAt G r C B h' w') (le : ∀ x, A x + B x ≤ C x) (c : Comp G C h h')
    (off : ¬ Rim G C h r) (doors : ∀ z, Rim G C h z → C z = 0 → G.adj z r) :
    5 ≤ pairsOn G C (Comp G C h) := by
  classical
  apply Classical.byContradiction
  intro few
  have zero : ∀ v, C v % 2 = 0 → C v = 0 := fun v h => by have := odd v; omega
  have cl := comp_closed (G := G) odd h
  have rim : ∀ {z}, Touch G (Comp G C h) z → Rim G C h z := fun ⟨_,v,a,b⟩ => ⟨v,a,b⟩
  have win := joined_win odd f f' le c
  obtain ⟨D,w,q⟩ := outside_supply all root zero cl (fun t => off (rim t)) (by omega)
  have out : Gives G C (fun v => ¬ Comp G C h v) D :=
    ⟨_,D,fun v => by simp only [cut]; split <;> omega,
      fun v hv k => by simp [cut,k] at hv,w,fun _ => Nat.le_refl _⟩
  have done : Gives G C (fun v => ¬ Comp G C h v) (single r 1) := by
    rcases q with q | ⟨t,tt,two,_⟩
    · exact out.mono (fun _ h => h) fun v => by
        by_cases e : v = r
        · subst e; simp only [single,if_true]; omega
        · simp only [single,if_neg e]; omega
    · refine out.two_at two (doors t (rim tt) ?_)
      obtain ⟨n,v,a,b⟩ := tt
      apply Classical.byContradiction
      intro ne
      exact n (cl.2 v t a b (by have := odd t; omega))
  exact Gives.clash fail win done fun x a b => b a
end Seven
#print axioms Seven.barrier
#print axioms Seven.joined_win
#print axioms Seven.seven_joined
#print axioms Seven.joined_five
