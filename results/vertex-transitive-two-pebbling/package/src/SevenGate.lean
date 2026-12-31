import SevenJoined

/-! # How the other pairs reach the path between two joined full groups
    `C` is as in `LossCore`, fails two, and has eight or more pairs; `l` is a path of odd sites joining two
    full groups `A`, `B`; `K` is the rest. In `Gate`:
    `same`: two disjoint parts of `K` that reach `l` reach it at the same site.
    `robust`: a part of `K` that misses at most `pairs - 7` pebbles still reaches `l`, by two pairs or more,
    and a third pair finishes the win.
    `two_lose`: two pairs of `K`, with all of `l` and any single pebbles of `K`, lose.
    Any graph, any distance. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- Two disjoint deliveries to different sites of the path are two wins. -/
theorem same_gate {A B K U U' : Board V} {l : List V} {v w : V} (link : Linked G r A B l)
    (fail : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2)
    (le : leBoard (addBoard U U') K) (vl : v ∈ l) (wl : w ∈ l)
    (u : Delivers G U v 1) (u' : Delivers G U' w 1) : v = w := by
  apply Classical.byContradiction
  intro vw
  obtain ⟨A',B',a,b,c⟩ := ports_at link vl wl vw
  refine fail (dmono (fun x => ?_) (two_of (a.absorb u) (b.absorb u') (fun _ => Nat.le_refl _)))
  have := c x; have := le x
  simp only [addBoard] at *; omega

/-- A win of `K'` with the path crosses the path at a site that `K'` reaches with two pairs or more, and
    needs a further pair of `K'` afterwards. `K` itself wins with one more pebble at `s`, and at `t`. -/
theorem heavy_cross {A B K K' : Board V} {l : List V} {s t : V} (link : Linked G r A B l) (nd : l.Nodup)
    (rl : r ∉ l) (off : ∀ q ∈ l, K q = 0) (lose : ¬ Solves G K r)
    (fail : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2)
    (sl : s ∈ l) (tl : t ∈ l) (st : s ≠ t) (ws : Solves G (addBoard K (single s 1)) r)
    (wt : Solves G (addBoard K (single t 1)) r) (le : leBoard K' K)
    (win : Solves G (addBoard K' (sg l)) r) :
    ∃ v ∈ l, ∃ U D y, leBoard (addBoard U D) K' ∧ Delivers G U v 1 ∧ G.adj v y ∧
      Solves G (addBoard D (single y 1)) r ∧ 2 ≤ pairSum G U ∧ 1 ≤ pairSum G D := by
  have lose' : ¬ Solves G K' r := fun h => lose (dmono le h)
  rcases one_site link nd rl lose' _ (sg l) rfl (fun _ => Nat.le_refl _) win with h | ⟨v,vl,_,wv⟩
  · exact absurd (dmono (fun x => by have := le x; simp only [addBoard]; omega) h) fail
  have vr : v ≠ r := fun h => rl (h ▸ vl)
  obtain ⟨U,D,y,le2,u,vy,d⟩ := split vr lose' wv
  refine ⟨v,vl,U,D,y,le2,u,vy,d,?_⟩
  obtain ⟨q,ql,qv,wq⟩ : ∃ q ∈ l, v ≠ q ∧ Solves G (addBoard K (single q 1)) r := by
    by_cases h : v = s
    · exact ⟨t,tl,fun e => st (h.symm.trans e),wt⟩
    · exact ⟨s,sl,h,ws⟩
  apply Classical.byContradiction
  intro light
  obtain ⟨A',B',a,b,c⟩ := ports_at link vl ql qv
  refine fail (dmono (fun x => ?_) (light_leg (show q ≠ r from fun h => rl (h ▸ ql)) (off q ql) (off v vl)
    lose wq (fun x => Nat.le_trans (le2 x) (le x)) u vy d (by omega) a b))
  have := c x; simp only [addBoard] at *; omega

/-- What is known about the rest `K` of a counterexample next to two joined full groups. -/
structure Gate (G : Graph V) (r : V) (C K : Board V) (l : List V) : Prop where
  /-- `K` loses and is empty on the path. -/
  lose : ¬ Solves G K r
  off : ∀ q ∈ l, K q = 0
  /-- Disjoint deliveries to the path end at the same site. -/
  same : ∀ U U' v w, leBoard (addBoard U U') K → v ∈ l → w ∈ l → Delivers G U v 1 →
    Delivers G U' w 1 → v = w
  /-- Two different sites of the path are each enough. -/
  two : ∃ v ∈ l, ∃ w ∈ l, v ≠ w ∧ Solves G (addBoard K (single v 1)) r ∧ Solves G (addBoard K (single w 1)) r
  /-- A win with the path uses three pairs or more of `K`: two or more to reach it, one or more after. -/
  cross : ∀ K', leBoard K' K → Solves G (addBoard K' (sg l)) r →
    ∃ v ∈ l, ∃ U D y, leBoard (addBoard U D) K' ∧ Delivers G U v 1 ∧ G.adj v y ∧
      Solves G (addBoard D (single y 1)) r ∧ 2 ≤ pairSum G U ∧ 1 ≤ pairSum G D
  /-- Any part of `K` that misses at most `pairs - 7` pebbles still does so. -/
  robust : ∀ K', leBoard K' K → mass G K + 7 ≤ mass G K' + pairSum G C → Solves G (addBoard K' (sg l)) r

/-- **The gate.** -/
theorem joined_gate {C A B : Board V} {l : List V} {u u' w w' : V} (all : Priced G r C)
    (fail : ¬ Delivers G C r 2) (eight : 8 ≤ pairSum G C)
    (ma : mass G A = 4) (mb : mass G B = 4) (da : Delivers G A u 2) (db : Delivers G B u' 2)
    (uw : G.adj u w) (wr : G.adj w r) (uw' : G.adj u' w') (wr' : G.adj w' r)
    (path : PathList G u u' l) (nd : l.Nodup) (rl : r ∉ l)
    (le : leBoard (addBoard (sg l) (addBoard A B)) C) :
    ∃ K : Board V, (∀ v, K v + sg l v + A v + B v = C v) ∧ Gate G r C K l := by
  obtain ⟨K,eK,off,_⟩ := joined_groups all fail eight ma mb da db uw wr uw' wr' path nd rl le
  have link := linked_of_path path (port_hub db uw' wr') A (port_hub da uw wr)
  obtain ⟨l',e⟩ := path.head
  have ne : l ≠ [] := by rw [e]; simp
  have eC : C = addBoard (addBoard K (sg l)) (addBoard A B) := by
    funext v; have := eK v; simp only [addBoard]; omega
  have m := congrArg (mass G) eC
  rw [mass_add,mass_add,mass_add,ma,mb] at m
  have t := mass_eq_two_pairSum_add_odd G C
  have fail' : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2 := by rwa [← eC]
  have avoid : ∀ v ∈ l, Solves G (addBoard K (drop (sg l) v)) r := by
    intro v vl
    refine all _ ?_
    have p : 1 ≤ sg l v := List.one_le_count_iff.2 vl
    have e := congrArg (mass G) (drop_add p)
    rw [mass_add,mass_single] at e
    rw [mass_add]; omega
  obtain ⟨lose,s,sl,q,ql,sq,ws,wq⟩ := two_crossings link nd rl ne avoid fail'
  refine ⟨K,eK,lose,off,?_,⟨s,sl,q,ql,sq,ws,wq⟩,?_,?_⟩
  · intro U U' v w le vl wl d d'
    exact same_gate link fail' le vl wl d d'
  · intro K' le win
    exact heavy_cross link nd rl off lose fail' sl ql sq ws wq le win
  · intro K' _ big
    refine all _ ?_
    rw [mass_add]; omega

/-- **Two pairs lose.** At most two pairs of `K`, any single pebbles of `K`, and all of the path. -/
theorem Gate.two_lose {C K K' : Board V} {l : List V} (g : Gate G r C K l) (le : leBoard K' K)
    (few : pairSum G K' ≤ 2) : ¬ Solves G (addBoard K' (sg l)) r := by
  intro win
  obtain ⟨_,_,U,D,_,le2,_,_,_,a,b⟩ := g.cross K' le win
  have := pairs_add (G := G) le2
  omega

/-- So such a board reaches many empty sites. -/
theorem Gate.two_reach {C K K' : Board V} {l : List V} (all : Priced G r C) (g : Gate G r C K l)
    (le : leBoard K' K) (few : pairSum G K' ≤ 2) :
    mass G K' + mass G (sg l) + sites G (fun v => v ≠ r ∧ ¬ Delivers G (addBoard K' (sg l)) v 1) + 2 ≤
      oddCount G C + pairSum G C := by
  have := kept_reach all (g.two_lose le few)
  rwa [mass_add] at this

/-- **No bottleneck.** Without any one pebble, `K` still reaches the path with two pairs or more, and a
    third pair finishes. -/
theorem Gate.no_cut {C K : Board V} {l : List V} (g : Gate G r C K l) (eight : 8 ≤ pairSum G C) {c : V}
    (kc : 1 ≤ K c) : ∃ v ∈ l, ∃ U D y, leBoard (addBoard U D) (drop K c) ∧ Delivers G U v 1 ∧ G.adj v y ∧
      Solves G (addBoard D (single y 1)) r ∧ 2 ≤ pairSum G U ∧ 1 ≤ pairSum G D := by
  refine g.cross _ drop_le (g.robust _ drop_le ?_)
  have e := congrArg (mass G) (drop_add kc)
  rw [mass_add,mass_single] at e
  omega
end Seven
#print axioms Seven.joined_gate
#print axioms Seven.Gate.two_reach
#print axioms Seven.Gate.no_cut
