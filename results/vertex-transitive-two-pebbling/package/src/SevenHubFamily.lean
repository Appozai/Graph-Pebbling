import SevenHub
import SevenGroups

/-! # Families of hubs
    * `closed_wins`: a set of sites in which every arrival wins and which holds at most two pebbles per site on average
      cannot exist in a loss (contraction with the induction hypothesis, in the form used here).
    * `Hub.only_door`: the zone of a hub is next to no other empty root neighbour.
    * `Hub.doors_ne`: different zones, different doors.
    * `hubs_touch_more`: every family of hubs with different zones touches more empty sites away from the root than it has
      members, if every member touches at least two.
    Losses of mass at least `2p` with the induction hypothesis; any number of pairs, any `p`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

open Classical in
/-- Pebbles on a set of sites. -/
noncomputable def heldOn (G : Graph V) (A B : Board V) (S : V → Prop) : Nat :=
  total G.verts fun v => if S v then A v + B v else 0

open Classical in
theorem heldOn_le {A B : Board V} {S : V → Prop} {a b : V → Nat} (on : ∀ v, S v → A v + B v + a v ≤ 2 + b v)
    (off : ∀ v, ¬ S v → a v ≤ b v) : heldOn G A B S + total G.verts a ≤ 2 * sites G S + total G.verts b := by
  unfold heldOn sites
  rw [← total_scale_left,← total_add,← total_add]
  refine total_le_total fun v _ => ?_
  by_cases s : S v
  · rw [if_pos s,if_pos s]; have := on v s; omega
  · rw [if_neg s,if_neg s]; have := off v s; omega

open Classical in
/-- **No cold closed set.** Every arrival in `S` wins with the pebbles of `S`; `S` holds at most `2|S|` pebbles. -/
theorem closed_wins {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B) (S : V → Prop) (sr : ¬ S r) (some : ∃ s, S s)
    (arrive : ∀ A' B' : Board V, Over S A B A' B' → ∀ s, S s → (A s + 1 ≤ A' s ∨ B s + 1 ≤ B' s) →
      Solves (Cart G K2Graph) (two A' B') (r,0))
    (cold : heldOn G A B S ≤ 2 * sites G S) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  obtain ⟨s,hs⟩ := some
  refine minimal_subset_contract_wins hd hk below big S (fun _ => False) hs
    (protectedAbsorb_of_single sr id (fun _ _ h => h) (fun _ h => h.elim) (fun _ _ _ ⟨_,h,_⟩ => h.elim) ?_ ?_) ?_
  · intro A' B' s hs o _
    refine arrive _ _ (fun v sv => ?_) s hs (.inl ?_)
    · have := o v sv; simp only [addBoard]; omega
    · have := o s hs; simp only [addBoard,single,if_true]; omega
  · intro A' B' s hs o _
    refine arrive _ _ (fun v sv => ?_) s hs (.inr ?_)
    · have := o v sv; simp only [addBoard]; omega
    · have := o s hs; simp only [addBoard,single,if_true]; omega
  · have e : countPred G S = sites G S := by unfold countPred sites; exact total_congr fun v _ => by split <;> rfl
    rw [e]; exact cold

/-- No pebble on the site. -/
def Clear (A B : Board V) (r y : V) : Prop := y ≠ r ∧ A y = 0 ∧ B y = 0

/-- `y` is next to the zone of `z`. -/
def Meets (G : Graph V) (r : V) (A B : Board V) (z y : V) : Prop := ∃ u, Zone G r A B z u ∧ G.adj u y

open Classical in
/-- How often `v` is a value of `g` on `J`. -/
noncomputable def times (G : Graph V) (J : V → Prop) (g : V → V) (v : V) : Nat :=
  total G.verts fun j => if J j ∧ v = g j then 1 else 0

open Classical in
theorem times_sum (J : V → Prop) (g : V → V) : total G.verts (times G J g) = sites G J := by
  unfold times sites
  rw [total_swap]
  refine total_congr fun j _ => ?_
  by_cases h : J j
  · simp only [h,true_and,if_true]
    exact total_ite_eq G.nodup (G.complete (g j)) 1
  · simp only [h,false_and,if_false]
    exact total_zero_of_all_zero fun _ _ => rfl

open Classical in
theorem times_pos {J : V → Prop} {g : V → V} {j : V} (h : J j) : 1 ≤ times G J g (g j) := by
  have := le_total_of_mem (f := fun i => if J i ∧ g j = g i then 1 else 0) (G.complete j)
  simp only [h,true_and,if_true] at this
  exact this

open Classical in
theorem times_le {J : V → Prop} {g : V → V} {v : V} (one : ∀ i j, J i → J j → v = g i → v = g j → i = j) :
    times G J g v ≤ 1 := by
  by_cases h : ∃ j, J j ∧ v = g j
  · obtain ⟨j,hj,e⟩ := h
    have : times G J g v ≤ total G.verts (fun i => if i = j then 1 else 0) := by
      refine total_le_total fun i _ => ?_
      by_cases q : J i ∧ v = g i
      · rw [if_pos q,if_pos (one i j q.1 hj q.2 e)]; exact Nat.le_refl _
      · rw [if_neg q]; exact Nat.zero_le _
    rw [total_ite_eq G.nodup (G.complete j)] at this
    exact this
  · have : times G J g v = 0 := total_zero_of_all_zero fun i _ => if_neg fun q => h ⟨i,q⟩
    omega

open Classical in
theorem times_zero {J : V → Prop} {g : V → V} {v : V} (no : ∀ j, J j → v ≠ g j) : times G J g v = 0 :=
  total_zero_of_all_zero fun i _ => if_neg fun q => no i q.1 q.2

namespace Hub
variable {A B : Board V} {z x x' w : V}

/-- A zone next to a second empty root neighbour: a pebble there wins too. -/
theorem onOther (h : Hub G r A B z x x' w) {d : V} (dr : G.adj d r) (cd : Clear A B r d) (m : Meets G r A B z d)
    {A' B' : Board V} (o : Over (Zone G r A B z) A B A' B') (more : 1 ≤ A' d ∨ 1 ≤ B' d) :
    Solves (Cart G K2Graph) (two A' B') (r,0) := by
  obtain ⟨u,zu,ud⟩ := m
  have solid : ∀ v, Zone G r A B z v → v ≠ r ∧ v ≠ d ∧ 1 ≤ A v ∧ 1 ≤ B v ∧ A v ≤ A' v ∧ B v ≤ B' v := fun v k =>
    ⟨k.1.1,fun e => by have := k.1.2.1; have := cd.2.1; rw [e] at *; omega,k.1.2.1,k.1.2.2,(o v k).1,(o v k).2⟩
  have h2 := solid x h.zone_x
  have h3 := solid x' h.zone_x'
  have nr : ¬ Zone G r A B z r := fun k => (solid r k).1 rfl
  have b1 := h.bx
  have b2 := h.bx'
  have ne := h.ne
  have way : ∀ {y}, Zone G r A B z y → Way G (Zone G r A B z) d y := fun {y} zy => by
    by_cases q : y = u
    · exact .edge (q ▸ ud)
    · exact (Zone.walk zy zu h.sz q).snoc zu ud
  refine lanes_any (L0:=[(x,d,Zone G r A B z),(d,r,fun _ => False)]) (L1:=[(x',d,Zone G r A B z)])
    (.cons (way h.zone_x) h2.2.1 h2.1 nr <| .move dr cd.1 .nil) (.cons (way h.zone_x') h3.2.1 h3.1 nr .nil)
    (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
  have := solid c
  have := h.zone_x
  have := h.zone_x'
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  grind

/-- Two hubs with different zones have different doors. -/
theorem doors_ne (h : Hub G r A B z x x' w) {t y y' : V} (k : Hub G r A B t y y' w)
    (apart : ∀ v, Zone G r A B z v → ¬ Zone G r A B t v) : Solves (Cart G K2Graph) (two A B) (r,0) := by
  have wn := adj_ne h.wr
  have n1 := h.not_door; have n2 := h.sz; have n3 := h.sx; have n4 := k.sz; have n5 := k.sx
  have a1 := apart z h.zone_z; have a2 := apart x h.zone_x
  have b1 := h.bx; have b2 := k.bx
  have e3 := adj_ne h.zw; have e4 := adj_ne k.zw
  have c1 := k.zone_z; have c2 := k.zone_x
  refine lanes_any (L0:=hopTo x z ++ (hopTo y t ++ [(z,w,fun _ => False),(t,w,fun _ => False),
      (w,r,fun _ => False)])) (L1:=[])
    (.hopTo h.xz n3.1 <| .hopTo k.xz n5.1 <| .move h.zw n2.1 <| .move k.zw n4.1 <| .move h.wr wn .nil) .nil
    (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
  simp only [uses_hopTo,gots_hopTo]
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  unfold Solid at *
  grind
end Hub

/-- Different zones have no common site. -/
theorem zones_apart {A B : Board V} {i j : V} (si : Solid A B r i) (sj : Solid A B r j) (no : ¬ Zone G r A B i j) :
    ∀ v, Zone G r A B i v → ¬ Zone G r A B j v := fun v a b => no ⟨sj,a.2.trans a.1 b.2.symm⟩

open Classical in
/-- **A hub has one door.** Its zone is next to no other empty root neighbour. -/
theorem Hub.only_door {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {z x x' w d : V} (h : Hub G r A B z x x' w) (dr : G.adj d r)
    (cd : Clear A B r d) (m : Meets G r A B z d) : d = w := by
  apply Classical.byContradiction
  intro dw
  have wn := adj_ne h.wr
  let S : V → Prop := fun v => Zone G r A B z v ∨ v = w ∨ v = d
  have zS : ∀ v, Zone G r A B z v → S v := fun v => .inl
  have nzw : ¬ Zone G r A B z w := fun k => h.not_door k.1
  have nzd : ¬ Zone G r A B z d := fun k => by have := k.1.2.1; have := cd.2.1; omega
  refine bad (closed_wins hd hk below big S ?_ ⟨w,.inr (.inl rfl)⟩ ?_ ?_)
  · rintro (k | e | e)
    · exact k.1.1 rfl
    · exact wn e.symm
    · exact cd.1 e.symm
  · intro A' B' o s hs more
    rcases hs with k | e | e
    · exact h.third (o.mono zS) k more
    · subst e; exact h.onDoor (o.mono zS) (by omega)
    · subst e; exact h.onOther dr cd m (o.mono zS) (by omega)
  · have e := heldOn_le (G:=G) (A:=A) (B:=B) (S:=S) (a:=fun v => (if v = w then 2 else 0) + if v = d then 2 else 0)
      (b:=fun v => (if v = x then 2 else 0) + if v = x' then 2 else 0) (fun v sv => by
        rcases sv with k | e | e
        · have q := h.exact bad k
          have : v ≠ w := fun e => nzw (e ▸ k)
          have : v ≠ d := fun e => nzd (e ▸ k)
          have := h.ne
          grind
        · have := h.aw; have := h.bw
          grind
        · have := cd.2
          grind) (fun v sv => by
        have : v ≠ w := fun e => sv (.inr (.inl e))
        have : v ≠ d := fun e => sv (.inr (.inr e))
        grind)
    rw [total_add,total_add,total_ite_eq G.nodup (G.complete w),total_ite_eq G.nodup (G.complete d),
      total_ite_eq G.nodup (G.complete x),total_ite_eq G.nodup (G.complete x')] at e
    omega

/-- Empty sites away from the root that a family of hubs touches. -/
def Reached (G : Graph V) (r : V) (A B : Board V) (J : V → Prop) (y : V) : Prop :=
  Clear A B r y ∧ ¬ G.adj y r ∧ ∃ j, J j ∧ Meets G r A B j y

open Classical in
/-- **Families of hubs.** If every member touches two empty sites away from the root, the family touches more such sites
    than it has members. -/
theorem hubs_touch_more {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    ∀ (n : Nat) (J : V → Prop), sites G J = n → (∃ j, J j) → (∀ j, J j → ∃ x x' w, Hub G r A B j x x' w) →
      (∀ i j, J i → J j → i ≠ j → ¬ Zone G r A B i j) →
      (∀ j, J j → 2 ≤ sites G (Reached G r A B fun i => i = j)) → n + 1 ≤ sites G (Reached G r A B J) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro J size some hub apart two
    apply Classical.byContradiction
    intro few
    have sub : ∀ {J' : V → Prop}, (∀ j, J' j → J j) → ∀ y, Reached G r A B J' y → Reached G r A B J y :=
      fun h y ⟨a,b,j,hj,m⟩ => ⟨a,b,j,h j hj,m⟩
    -- every reached site is touched by a member other than a given one
    have again : ∀ j, J j → (∀ y, Reached G r A B J y → ∃ i, J i ∧ i ≠ j ∧ Meets G r A B i y) ∧
        n ≤ sites G (Reached G r A B J) := by
      intro j hj
      have d := sites_drop (G:=G) (p:=J) (a:=j) hj
      have t := two j hj
      have t' := sites_mono (G:=G) (sub (J':=fun i => i = j) fun i e => e ▸ hj)
      obtain ⟨i,hi⟩ : ∃ i, J i ∧ i ≠ j := sites_some (G:=G) (by omega)
      have q := ih (sites G fun v => J v ∧ v ≠ j) (by omega) (fun v => J v ∧ v ≠ j) rfl ⟨i,hi⟩ (fun i h => hub i h.1)
        (fun a b ha hb => apart a b ha.1 hb.1) (fun i h => two i h.1)
      have m := sites_mono (G:=G) (sub (J':=fun v => J v ∧ v ≠ j) fun i h => h.1)
      have full := sites_full (G:=G) (sub (J':=fun v => J v ∧ v ≠ j) fun i h => h.1) (by omega)
      exact ⟨fun y hy => by obtain ⟨_,_,i,h,m⟩ := full y hy; exact ⟨i,h.1,h.2,m⟩,by omega⟩
    have ex : ∀ j, ∃ t : V × V × V, J j → Hub G r A B j t.1 t.2.1 t.2.2 := fun j => by
      by_cases h : J j
      · obtain ⟨x,x',w,q⟩ := hub j h; exact ⟨(x,x',w),fun _ => q⟩
      · exact ⟨(j,j,j),fun q => absurd q h⟩
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice ex
    have far : ∀ i j, J i → J j → i ≠ j → ∀ v, Zone G r A B i v → ¬ Zone G r A B j v := fun i j hi hj ne =>
      zones_apart (hf i hi).sz (hf j hj).sz (apart i j hi hj ne)
    let N := Reached G r A B J
    let S : V → Prop := fun v => (∃ j, J j ∧ (Zone G r A B j v ∨ v = (f j).2.2)) ∨ N v
    have zS : ∀ j, J j → ∀ v, Zone G r A B j v → S v := fun j hj v z => .inl ⟨j,hj,.inl z⟩
    obtain ⟨j₀,hj₀⟩ := some
    refine bad (closed_wins hd hk below big S ?_ ⟨_,.inl ⟨j₀,hj₀,.inr rfl⟩⟩ ?_ ?_)
    · rintro (⟨j,hj,z | e⟩ | h)
      · exact z.1.1 rfl
      · exact adj_ne (hf j hj).wr e.symm
      · exact h.1.1 rfl
    · intro A' B' o s hs more
      rcases hs with ⟨j,hj,z | e⟩ | h
      · exact (hf j hj).third (o.mono (zS j hj)) z more
      · subst e; exact (hf j hj).onDoor (o.mono (zS j hj)) (by omega)
      · obtain ⟨a,b,j,hj,u,zu,us⟩ := h
        obtain ⟨i,hi,ij,v,zv,vs⟩ := (again j hj).1 s ⟨a,b,j,hj,u,zu,us⟩
        exact (hf j hj).between (hf i hi) (far j i hj hi (Ne.symm ij)) b a.1 a.2.1 zu us zv vs (o.mono (zS j hj))
          (o.mono (zS i hi)) (by omega)
    · have big' := (again j₀ hj₀).2
      have e := heldOn_le (G:=G) (A:=A) (B:=B) (S:=S)
        (a:=fun v => 2 * times G J (fun j => (f j).2.2) v + 2 * if N v then 1 else 0)
        (b:=fun v => 2 * times G J (fun j => (f j).1) v + 2 * times G J (fun j => (f j).2.1) v) (fun v sv => by
          rcases sv with ⟨j,hj,z | e⟩ | h
          · have q := (hf j hj).exact bad z
            have t0 : times G J (fun j => (f j).2.2) v = 0 := times_zero fun i hi e => by
              have := z.1.2.1; have := (hf i hi).aw; rw [e] at *; omega
            have nn : ¬ N v := fun h => by have := z.1.2.1; have := h.1.2.1; omega
            simp only [if_neg nn,t0]
            by_cases vx : v = (f j).1
            · have := times_pos (G:=G) (J:=J) (g:=fun j => (f j).1) hj
              simp only [← vx] at this; rw [if_pos (.inl vx)] at q; omega
            by_cases vx' : v = (f j).2.1
            · have := times_pos (G:=G) (J:=J) (g:=fun j => (f j).2.1) hj
              simp only [← vx'] at this; rw [if_pos (.inr vx')] at q; omega
            · rw [if_neg (by grind)] at q; omega
          · have a := (hf j hj).aw; have b := (hf j hj).bw; have wr := (hf j hj).wr
            rw [← e] at a b wr
            have nn : ¬ N v := fun h => h.2.1 wr
            have t1 : times G J (fun j => (f j).2.2) v ≤ 1 := times_le fun i k hi hk ei ek => by
              apply Classical.byContradiction; intro ne
              have h1 := hf i hi; have h2 := hf k hk
              rw [← ei] at h1; rw [← ek] at h2
              exact bad (h1.doors_ne h2 (far i k hi hk ne))
            simp only [if_neg nn]; omega
          · have t0 : times G J (fun j => (f j).2.2) v = 0 := times_zero fun i hi e => h.2.1 (e ▸ (hf i hi).wr)
            have := h.1.2
            simp only [if_pos h,t0]; omega) (fun v sv => by
          have t0 : times G J (fun j => (f j).2.2) v = 0 := times_zero fun i hi e => sv (.inl ⟨i,hi,.inr e⟩)
          have nn : ¬ N v := fun h => sv (.inr h)
          simp only [if_neg nn,t0]; omega)
      rw [total_add,total_add,total_scale_left,total_scale_left,total_scale_left,total_scale_left,
        times_sum,times_sum,times_sum] at e
      have q : total G.verts (fun v => if N v then 1 else 0) = sites G N := by unfold sites; rfl
      rw [q] at e
      have : n ≤ sites G N := big'
      omega
end Seven
#print axioms Seven.closed_wins
#print axioms Seven.Hub.only_door
#print axioms Seven.hubs_touch_more
