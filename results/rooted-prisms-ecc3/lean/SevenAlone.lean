import SevenLinked

/-! # Two joined full groups stand alone
    Two ports joined by a path `l` of single pebbles; `K` is any board, with any number of pairs.
    Suppose `K` with all of `l` but any one site still wins (`avoid`; for `LossLaw` this holds from eight
    pairs on). If there are no two wins, then
    `no_third`: no pair of `K` is joined to `l` by single pebbles, and
    `needs_spare`: `K` puts two pebbles on some empty site off the path, which is not next to the root.
    Any graph, any distance. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- Ports at any two sites of the path. -/
theorem ports_at {A B : Board V} {l : List V} (link : Linked G r A B l) {v w : V} (vl : v ∈ l)
    (wl : w ∈ l) (vw : v ≠ w) : ∃ A' B', Port G r A' v ∧ Port G r B' w ∧
      ∀ x, A' x + B' x + single v 1 x + single w 1 x ≤ A x + B x + sg l x := by
  have ordered : ∀ l1 p l3 q l4, l = l1 ++ p :: (l3 ++ q :: l4) →
      Port G r (addBoard A (sg l1)) p ∧ Port G r (addBoard B (sg l4)) q ∧
        ∀ x, sg l1 x + sg l4 x + single p 1 x + single q 1 x ≤ sg l x := by
    intro l1 p l3 q l4 e
    refine ⟨(link l1 p _ e).1,(link (l1 ++ p :: l3) q l4 (by rw [e]; simp)).2,fun x => ?_⟩
    have c1 := sg_split l1 (l3 ++ q :: l4) p x
    have c2 := sg_split l3 l4 q x
    rw [e]; omega
  obtain ⟨l1,l2,e⟩ := List.append_of_mem vl
  rw [e] at wl
  rcases List.mem_append.1 wl with h | h
  · obtain ⟨l3,l4,e'⟩ := List.append_of_mem h
    obtain ⟨a,b,c⟩ := ordered l3 w l4 v l2 (by rw [e,e']; simp)
    exact ⟨_,_,b,a,fun x => by have := c x; simp only [addBoard]; omega⟩
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm vw
    · obtain ⟨l3,l4,e'⟩ := List.append_of_mem h
      obtain ⟨a,b,c⟩ := ordered l1 v l3 w l4 (by rw [e,e'])
      exact ⟨_,_,a,b,fun x => by have := c x; simp only [addBoard]; omega⟩

/-- If no single site of the path is needed, two different sites are each enough. -/
theorem two_crossings {A B K : Board V} {l : List V} (link : Linked G r A B l) (nd : l.Nodup)
    (rl : r ∉ l) (ne : l ≠ []) (avoid : ∀ v ∈ l, Solves G (addBoard K (drop (sg l) v)) r)
    (fail : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2) :
    ¬ Solves G K r ∧ ∃ v ∈ l, ∃ w ∈ l, v ≠ w ∧ Solves G (addBoard K (single v 1)) r ∧
      Solves G (addBoard K (single w 1)) r := by
  have lose : ¬ Solves G K r := fun h => fail (two_of h (linked_win link ne) (fun x => by
    simp only [addBoard]; omega))
  refine ⟨lose,?_⟩
  obtain ⟨v0,m0⟩ := List.exists_mem_of_ne_nil l ne
  rcases one_site link nd rl lose _ (sg l) rfl (fun _ => Nat.le_refl _)
    (dmono (fun x => by have := drop_le (C := sg l) (v := v0) x; simp only [addBoard]; omega)
      (avoid v0 m0)) with h | ⟨v,vl,_,wv⟩
  · exact absurd h fail
  rcases one_site link nd rl lose _ (drop (sg l) v) rfl drop_le (avoid v vl) with h | ⟨w,wl,mw,ww⟩
  · exact absurd h fail
  refine ⟨v,vl,w,wl,?_,wv,ww⟩
  rintro rfl
  have : (sg l) v ≤ 1 := List.nodup_iff_count.1 nd v
  simp only [drop,if_true] at mw; omega

/-- **No third pair.** No pair of `K` is joined to the path by a line of single pebbles of `K`. -/
theorem no_third {A B K P : Board V} {l : List V} {q x : V} (link : Linked G r A B l) (nd : l.Nodup)
    (rl : r ∉ l) (ne : l ≠ []) (avoid : ∀ v ∈ l, Solves G (addBoard K (drop (sg l) v)) r)
    (fail : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2)
    (ql : q ∈ l) (line : Line G P q x) (le : leBoard (addBoard P (single x 2)) K) : False := by
  obtain ⟨lose,v,vl,w,wl,vw,wv,ww⟩ := two_crossings link nd rl ne avoid fail
  -- another site of the path that is enough
  obtain ⟨t,tl,tq,wt⟩ : ∃ t ∈ l, q ≠ t ∧ Solves G (addBoard K (single t 1)) r := by
    by_cases h : q = v
    · exact ⟨w,wl,h ▸ vw,ww⟩
    · exact ⟨v,vl,h,wv⟩
  have tr : t ≠ r := fun h => rl (h ▸ tl)
  have qr : q ≠ r := fun h => rl (h ▸ ql)
  obtain ⟨A',B',a,b,c⟩ := ports_at link ql tl tq
  have up : leBoard (addBoard (addBoard (addBoard K (single t 1)) (single q 1)) (addBoard A' B'))
      (addBoard (addBoard K (sg l)) (addBoard A B)) := fun y => by
    have := c y; simp only [addBoard]; omega
  by_cases kt : 1 ≤ K t
  · -- a pebble of `K` on `t` meets the port there; the pair on `x` reaches the other one
    have cross : ∀ {P : Board V} {q x : V}, Line G P q x → Delivers G (addBoard P (single x 2)) q 1 := by
      intro P q x h
      induction h with
      | edge a z => exact dmono (fun y => by simp only [addBoard]; omega) (move_one (k := 1) (G.symm a) (lone _ 2))
      | @cons P Q v y x a _ e ih =>
        refine dmono (fun z => ?_) (move_one (k := 1) (G.symm a) (delivers_plus (i := 1) (j := 1) ih (lone y 1)))
        simp only [addBoard,e]; omega
    have x1 := b.absorb (lone (G := G) t 1)
    by_cases h : addBoard P (single x 2) t ≤ K t - 1
    · refine fail (dmono up (two_of (a.absorb (cross line)) x1 (fun y => ?_)))
      have := le y
      by_cases e : y = t
      · subst e; simp only [addBoard,single,if_true] at *; omega
      · simp only [addBoard,single,if_neg e] at *; omega
    · -- otherwise work on `K` without that pebble: `t` itself is a port for the pair
      have k := le t
      by_cases again : Solves G (addBoard K (single q 1)) r
      · refine fail (dmono (fun y => ?_) (settled qr lose again a b kt))
        exact up y
      · obtain ⟨u,ul,uq,ut,wu⟩ : ∃ u ∈ l, u ≠ q ∧ u ≠ t ∧ Solves G (addBoard K (single u 1)) r := by
          have hq : ∀ z, Solves G (addBoard K (single z 1)) r → z ≠ q := fun z h e => again (e ▸ h)
          by_cases h : v = t
          · exact ⟨w,wl,hq w ww,fun e => vw (h.trans e.symm),ww⟩
          · exact ⟨v,vl,hq v wv,h,wv⟩
        obtain ⟨A2,B2,a2,b2,c2⟩ := ports_at link ul tl ut
        refine fail (dmono (fun y => ?_) (settled (fun h => rl (h ▸ ul)) lose wu a2 b2 kt))
        have := c2 y; simp only [addBoard]; omega
  · refine fail (dmono (fun y => ?_) (in_leg tr b line A' K le (by omega) lose wt a))
    have := c y; simp only [addBoard]; omega

/-- Distance to a pair of `K` along single pebbles. -/
def lev (G : Graph V) (K : Board V) : Nat → V → Prop
  | 0, v => ∃ x, 2 ≤ K x ∧ G.adj v x
  | n + 1, v => ∃ y, K y = 1 ∧ G.adj v y ∧ lev G K n y

theorem line_of_lev {K : Board V} : ∀ n v, lev G K n v → (∀ m, m < n → ¬ lev G K m v) →
    ∃ x P, Line G P v x ∧ leBoard (addBoard P (single x 2)) K ∧
      ∀ u, 1 ≤ P u → K u = 1 ∧ ∃ m, m < n ∧ lev G K m u := by
  intro n
  induction n with
  | zero =>
    intro v ⟨x,two,a⟩ _
    refine ⟨x,fun _ => 0,.edge a (fun _ => rfl),fun y => ?_,fun u h => by simp at h⟩
    by_cases e : y = x
    · subst e; simp only [addBoard,single,if_true]; omega
    · simp only [addBoard,single,if_neg e]; omega
  | succ n ih =>
    intro v ⟨y,one,a,h⟩ first
    have min : ∀ m, m < n → ¬ lev G K m y := fun m lt q => first (m+1) (by omega) ⟨y,one,a,q⟩
    obtain ⟨x,P,line,le,sup⟩ := ih y h min
    have py : P y = 0 := by
      apply Classical.byContradiction
      intro p
      obtain ⟨_,m,lt,q⟩ := sup y (by omega)
      exact min m lt q
    have yx : y ≠ x := by
      rintro rfl
      have := le y; simp only [addBoard,single,if_true] at this; omega
    refine ⟨x,fun u => single y 1 u + P u,.cons a line (fun _ => rfl),fun u => ?_,fun u hu => ?_⟩
    · have := le u
      by_cases e : u = y
      · subst e; simp only [addBoard,single,if_true,if_neg yx]; omega
      · simp only [addBoard,single,if_neg e] at this ⊢; omega
    · by_cases e : u = y
      · subst e; exact ⟨one,n,by omega,h⟩
      · simp only [single,if_neg e] at hu
        obtain ⟨a,m,lt,q⟩ := sup u (by omega)
        exact ⟨a,m,by omega,q⟩

/-- Without a doubled empty site every new pebble has come along single pebbles. If one is doubled, the
    first of them was reached along single pebbles. -/
theorem lev_of_reach {K E : Board V} (w : Reach G K E) :
    (∃ z, K z = 0 ∧ Delivers G K z 2 ∧ ∃ n, lev G K n z) ∨ ∀ z, K z < E z → ∃ n, lev G K n z := by
  induction w with
  | refl => exact Or.inr (fun z h => absurd h (Nat.lt_irrefl _))
  | @tail E F w s ih =>
    rcases ih with h | ih
    · exact Or.inl h
    obtain ⟨u,v,a,two,h1,h2,h3⟩ := s
    by_cases ku : K u = 0
    · exact Or.inl ⟨u,ku,⟨E,w,two⟩,ih u (by omega)⟩
    refine Or.inr (fun z hz => ?_)
    by_cases zv : z = v
    · subst zv
      by_cases big : 2 ≤ K u
      · exact ⟨0,u,big,G.symm a⟩
      · obtain ⟨n,h⟩ := ih u (by omega)
        exact ⟨n+1,u,by omega,G.symm a,h⟩
    · by_cases zu : z = u
      · subst zu; exact ih z (by omega)
      · exact ih z (by rw [h3 z zu zv] at hz; exact hz)

theorem line_of_some {K : Board V} {v : V} (h : ∃ n, lev G K n v) :
    ∃ x P, Line G P v x ∧ leBoard (addBoard P (single x 2)) K := by
  have main : ∀ n, lev G K n v → ∃ x P, Line G P v x ∧ leBoard (addBoard P (single x 2)) K := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h
      by_cases c : ∃ m, m < n ∧ lev G K m v
      · obtain ⟨m,lt,q⟩ := c; exact ih m lt q
      · obtain ⟨x,P,a,b,_⟩ := line_of_lev n v h (fun m lt q => c ⟨m,lt,q⟩)
        exact ⟨x,P,a,b⟩
  obtain ⟨n,h⟩ := h
  exact main n h

/-- **A doubled spare site is necessary.** Without two wins, `K` puts two pebbles on an empty site that
    is neither on the path nor next to the root. -/
theorem needs_spare {A B K : Board V} {l : List V} (link : Linked G r A B l) (nd : l.Nodup)
    (rl : r ∉ l) (ne : l ≠ []) (avoid : ∀ v ∈ l, Solves G (addBoard K (drop (sg l) v)) r)
    (fail : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2) (off : ∀ v ∈ l, K v = 0) :
    ∃ z, K z = 0 ∧ z ∉ l ∧ z ≠ r ∧ ¬ G.adj z r ∧ Delivers G K z 2 := by
  obtain ⟨lose,v,vl,_,_,_,wv,_⟩ := two_crossings link nd rl ne avoid fail
  have none : ∀ q ∈ l, ¬ ∃ n, lev G K n q := by
    intro q ql h
    obtain ⟨x,P,line,le⟩ := line_of_some h
    exact no_third link nd rl ne avoid fail ql line le
  obtain ⟨U,D,y,le,⟨E,w,g⟩,_,_⟩ := split (show v ≠ r from fun h => rl (h ▸ vl)) lose wv
  obtain ⟨F,w',l'⟩ := reach_mono G (B := K) (fun x => by have := le x; simp only [addBoard] at this; omega) w
  rcases lev_of_reach w' with ⟨z,z0,two,h⟩ | h
  · refine ⟨z,z0,fun zl => none z zl h,?_,fun a => lose (near_two a two),two⟩
    rintro rfl
    obtain ⟨E,a,b⟩ := two
    exact lose ⟨E,a,by omega⟩
  · exact absurd (h v (by have := off v vl; have := l' v; omega)) (none v vl)

/-- **For `LossLaw`.** `C` is a counterexample and contains, apart from each other, two ports `A`, `B`
    joined by a path `l` of single pebbles, and a board `K`. If `K` and `l` have at least
    `odd sites + pairs` pebbles together, no pair of `K` is joined to `l`, and `K` doubles a spare site. -/
theorem alone {C A B K : Board V} {l : List V} (all : Priced G r C) (fail : ¬ Delivers G C r 2)
    (link : Linked G r A B l) (nd : l.Nodup) (rl : r ∉ l) (ne : l ≠ []) (off : ∀ v ∈ l, K v = 0)
    (le : leBoard (addBoard (addBoard K (sg l)) (addBoard A B)) C)
    (big : oddCount G C + pairSum G C ≤ mass G K + mass G (sg l)) :
    (∀ q ∈ l, ∀ x P, Line G P q x → ¬ leBoard (addBoard P (single x 2)) K) ∧
      ∃ z, K z = 0 ∧ z ∉ l ∧ z ≠ r ∧ ¬ G.adj z r ∧ Delivers G K z 2 := by
  have fail' : ¬ Delivers G (addBoard (addBoard K (sg l)) (addBoard A B)) r 2 := fun h => fail (dmono le h)
  have avoid : ∀ v ∈ l, Solves G (addBoard K (drop (sg l) v)) r := by
    intro v vl
    refine all _ ?_
    have p : 1 ≤ sg l v := List.one_le_count_iff.2 vl
    have e := congrArg (mass G) (drop_add p)
    rw [mass_add,mass_single] at e
    rw [mass_add]; omega
  exact ⟨fun q ql x P line le => no_third link nd rl ne avoid fail' ql line le,
    needs_spare link nd rl ne avoid fail' off⟩
end Seven
#print axioms Seven.no_third
#print axioms Seven.needs_spare
#print axioms Seven.alone
