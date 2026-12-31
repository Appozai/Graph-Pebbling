import SevenAlone

/-! # Two joined full groups in a counterexample to `LossLaw`
    A full group is a board of two pairs that puts two pebbles on its hub `u`; the hub has a neighbour `w`
    next to the root. `joined_groups`: let `C` satisfy the hypotheses of `LossCore`, fail two, and have at least
    eight pairs. If a path `l` of odd sites joins the hubs of two full groups, then, with `K` the rest of `C`,
    `K` is empty on `l`, no pair of `K` is joined to `l` by single pebbles, and `K` puts two pebbles on
    an empty site that is neither on `l` nor next to the root. Any graph, any distance. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- Two pairs that reach a hub form a port there. -/
theorem port_hub {A : Board V} {u w : V} (d : Delivers G A u 2) (uw : G.adj u w) (wr : G.adj w r) :
    Port G r A u := by
  refine ⟨?_,near_two wr (move_one (k := 2) uw (delivers_plus (i := 2) (j := 2) d (lone u 2)))⟩
  obtain ⟨E,a,b⟩ := d
  exact ⟨E,a,by omega⟩

/-- `l` lists the sites of a walk from `u` to `t`. -/
inductive PathList (G : Graph V) : V → V → List V → Prop where
  | one (u) : PathList G u u [u]
  | cons {u v t l} : G.adj u v → PathList G v t l → PathList G u t (u :: l)

theorem PathList.head {u t : V} {l : List V} (p : PathList G u t l) : ∃ l', l = u :: l' := by
  cases p with
  | one => exact ⟨[],rfl⟩
  | cons _ _ => exact ⟨_,rfl⟩

theorem linked_of_path {B : Board V} {u t : V} {l : List V} (p : PathList G u t l) (b : Port G r B t) :
    ∀ A : Board V, Port G r A u → Linked G r A B l := by
  induction p with
  | one => intro A a; exact linked_one a b
  | @cons u v t l uv q ih =>
    intro A a
    obtain ⟨l',e⟩ := q.head
    have h := ih b (addBoard A (single u 1)) (a.walk uv)
    subst e
    exact linked_cons a uv h

/-- Without two wins the rest of the board is empty on the path. -/
theorem path_clear {A B K : Board V} {l : List V} {q : V} (link : Linked G r A B l) (nd : l.Nodup)
    (rl : r ∉ l) (ne : l ≠ []) (avoid : ∀ v ∈ l, Solves G (addBoard K (drop (sg l) v)) r)
    (fail : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2) (ql : q ∈ l) : K q = 0 := by
  obtain ⟨lose,v,vl,w,wl,vw,wv,ww⟩ := two_crossings link nd rl ne avoid fail
  apply Classical.byContradiction
  intro kq
  obtain ⟨s,sl,sq,ws⟩ : ∃ s ∈ l, s ≠ q ∧ Solves G (addBoard K (single s 1)) r := by
    by_cases h : v = q
    · exact ⟨w,wl,fun e => vw (h.trans e.symm),ww⟩
    · exact ⟨v,vl,h,wv⟩
  obtain ⟨A',B',a,b,c⟩ := ports_at link sl ql sq
  refine fail (dmono (fun y => ?_) (settled (show s ≠ r from fun h => rl (h ▸ sl)) lose ws a b (by omega)))
  have := c y; simp only [addBoard]; omega

/-- **Two joined full groups, eight or more pairs.** -/
theorem joined_groups {C A B : Board V} {l : List V} {u u' w w' : V} (all : Priced G r C)
    (fail : ¬ Delivers G C r 2) (eight : 8 ≤ pairSum G C)
    (ma : mass G A = 4) (mb : mass G B = 4) (da : Delivers G A u 2) (db : Delivers G B u' 2)
    (uw : G.adj u w) (wr : G.adj w r) (uw' : G.adj u' w') (wr' : G.adj w' r)
    (path : PathList G u u' l) (nd : l.Nodup) (rl : r ∉ l)
    (le : leBoard (addBoard (sg l) (addBoard A B)) C) :
    ∃ K : Board V, (∀ v, K v + sg l v + A v + B v = C v) ∧ (∀ q ∈ l, K q = 0) ∧
      (∀ q ∈ l, ∀ x P, Line G P q x → ¬ leBoard (addBoard P (single x 2)) K) ∧
      ∃ z, K z = 0 ∧ z ∉ l ∧ z ≠ r ∧ ¬ G.adj z r ∧ Delivers G K z 2 := by
  let K : Board V := fun v => C v - (sg l v + A v + B v)
  have eK : ∀ v, K v + sg l v + A v + B v = C v := fun v => by
    have := le v; simp only [addBoard,K] at *; omega
  have link := linked_of_path path (port_hub db uw' wr') A (port_hub da uw wr)
  obtain ⟨l',e⟩ := path.head
  have ne : l ≠ [] := by rw [e]; simp
  have eC : C = addBoard (addBoard K (sg l)) (addBoard A B) := by
    funext v; have := eK v; simp only [addBoard]; omega
  have m := congrArg (mass G) eC
  rw [mass_add,mass_add,mass_add,ma,mb] at m
  have t := mass_eq_two_pairSum_add_odd G C
  have big : oddCount G C + pairSum G C ≤ mass G K + mass G (sg l) := by omega
  have fail' : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2 := by rwa [← eC]
  have avoid : ∀ v ∈ l, Solves G (addBoard K (drop (sg l) v)) r := by
    intro v vl
    refine all _ ?_
    have p : 1 ≤ sg l v := List.one_le_count_iff.2 vl
    have e := congrArg (mass G) (drop_add p)
    rw [mass_add,mass_single] at e
    rw [mass_add]; omega
  have off : ∀ q ∈ l, K q = 0 := fun q ql => path_clear link nd rl ne avoid fail' ql
  have h := alone all fail link nd rl ne off (by rw [← eC]; exact fun _ => Nat.le_refl _) big
  exact ⟨K,eK,off,h.1,h.2⟩
end Seven
#print axioms Seven.joined_groups
