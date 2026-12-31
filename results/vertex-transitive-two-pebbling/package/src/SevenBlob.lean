import SevenLanes
import SevenContract

/-! # One component of doubly occupied sites and an empty root neighbour
    A site is solid if both layers hold a pebble on it. `Kin G K x v`: `v` is `x` or is joined to `x` by a walk whose
    inner sites lie in `K`.
    * `lanes_any`: lanes that are paid for win. Crossings need not be named, and the root may collect two donor pebbles.
    * `two_exits`: two tokens in one component of solid sites win if a root neighbour has two neighbours there.
    * `one_neighbour`: with the induction hypothesis (`GoalBelow`) one pair is enough: in a loss of mass at least `2p`
      an empty root neighbour has at most one neighbour in the component of a solid site with a donor pair.
    Any number of pairs, holes and even sites; no price beyond `2p`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- **Lanes that are paid for win**, with free crossings. The weights are those of `BiFlow`. -/
theorem lanes_any {A B : Board V} {L0 L1 : Run V} (h0 : Runs G r L0) (h1 : Runs G r L1)
    (hit : 2 ≤ 2 * A r + B r + 2 * gots L0 r + gots L1 r)
    (pay : ∀ v, v ≠ r →
      2 * uses L0 v + uses L1 v ≤ 2 * A v + B v + 2 * gots L0 v + gots L1 v ∧
      uses L0 v + 2 * uses L1 v ≤ A v + 2 * B v + gots L0 v + 2 * gots L1 v) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  obtain ⟨m0,a0,o0,g0,b0⟩ := arcs_of_run h0
  obtain ⟨m1,a1,o1,g1,b1⟩ := arcs_of_run h1
  refine solves_of_biFlow (m0:=m0) (m1:=m1) ⟨a0,a1,fun b => ?_,fun b => ?_,by omega,fun v vr => ?_,fun v vr => ?_⟩
  · have := le_out (G:=G) m0 r b; omega
  · have := le_out (G:=G) m1 r b; omega
  · have := b0 v; have := b1 v; have := pay v vr; omega
  · have := b0 v; have := b1 v; have := pay v vr; omega

/-- `v` is `x`, or a walk with inner sites in `K` joins them. -/
def Kin (G : Graph V) (K : V → Prop) (x v : V) : Prop := v = x ∨ Way G K v x

theorem Kin.refl {K : V → Prop} (x : V) : Kin G K x x := .inl rfl

theorem Kin.symm {K : V → Prop} {x v : V} (h : Kin G K x v) : Kin G K v x :=
  h.elim (fun e => .inl e.symm) fun w => .inr w.rev

theorem Kin.trans {K : V → Prop} {x y z : V} (p : Kin G K x y) (k : K y) (q : Kin G K y z) : Kin G K x z := by
  rcases p with e | p
  · subst e; exact q
  rcases q with e | q
  · subst e; exact .inr p
  · exact .inr ((p.append k q).mono fun _ h => h.elim id id)

/-- The component of `x`, for a set `K` that contains `x`. -/
def Of (G : Graph V) (K : V → Prop) (x v : V) : Prop := K v ∧ Kin G K x v

/-- Inside a component walks stay in the component. -/
theorem Of.way {K : V → Prop} {x a b : V} (ha : Of G K x a) (w : Way G K b a) : Way G (Of G K x) b a :=
  w.rev.keep.rev.mono fun _ h => ⟨h.1,ha.2.trans ha.1 (.inr h.2.rev)⟩

theorem Of.kin {K : V → Prop} {x a b : V} (kx : K x) (ha : Of G K x a) (hb : Of G K x b) : Kin G (Of G K x) a b :=
  (ha.2.symm.trans kx hb.2).elim .inl fun w => .inr (ha.way w)

/-- One of two neighbours of `w` is left free by a walk to `w`. -/
theorem free_exit {K : V → Prop} {s u u' w : V} (uw : G.adj u w) (uw' : G.adj u' w) (ne : u ≠ u') (ku : K u) (ku' : K u')
    (ks : Kin G K s u) (ks' : Kin G K s u') :
    ∃ v, v ≠ s ∧ G.adj v w ∧ K v ∧ Way G (fun c => K c ∧ c ≠ v) w s ∧ Kin G K s v := by
  have k1 := ks
  have k2 := ks'
  rcases ks with e | p
  · subst e; exact ⟨u',ne.symm,uw',ku',.edge uw,k2⟩
  rcases ks' with e | _
  · subst e; exact ⟨u,ne,uw,ku,.edge uw',k1⟩
  by_cases su : s = u
  · subst su; exact ⟨u',ne.symm,uw',ku',.edge uw,k2⟩
  by_cases su' : s = u'
  · subst su'; exact ⟨u,ne,uw,ku,.edge uw',k1⟩
  rcases p.meet (P:=fun c => c = u') with q | ⟨y,e,q⟩
  · exact ⟨u',fun e => su' e.symm,uw',ku',(q.snoc ⟨ku,ne⟩ uw),k2⟩
  · subst e
    rcases q.meet (P:=fun c => c = u) with t | ⟨z,e,t⟩
    · exact ⟨u,fun e => su e.symm,uw,ku,(t.mono fun c h => ⟨h.1.1,h.2⟩).snoc ⟨ku',ne.symm⟩ uw',k1⟩
    · subst e
      exact ⟨y,fun e => su' e.symm,uw',ku',(t.mono fun c h => h.1).snoc ⟨ku,ne⟩ uw,k2⟩

/-- **Two tokens and two exits.** `s` can send a pebble in the root layer, `t` one in the donor layer. -/
theorem two_exits {A B : Board V} {K : V → Prop} {s t u u' w : V} (wr : G.adj w r)
    (solid : ∀ v, K v → v ≠ r ∧ v ≠ w ∧ 1 ≤ A v ∧ 1 ≤ B v)
    (ks : K s) (kt : K t) (uw : G.adj u w) (uw' : G.adj u' w) (ne : u ≠ u') (ku : K u) (ku' : K u')
    (su : Kin G K s u) (su' : Kin G K s u') (st : Kin G K s t)
    (pay : (s ≠ t ∧ (2 ≤ A s ∨ 3 ≤ B s) ∧ 2 ≤ B t) ∨ (s = t ∧ (2 ≤ A s ∧ 3 ≤ B s ∨ 4 ≤ B s))) :
    Solves (Cart G K2Graph) (two A B) (r,0) := by
  have wn : w ≠ r := adj_ne wr
  obtain ⟨v,vs,vw,kv,p,sv⟩ := free_exit uw uw' ne ku ku' su su'
  have hs := solid s ks
  have ht := solid t kt
  have hv := solid v kv
  have nr : ¬ K r := fun h => (solid r h).1 rfl
  have nw : ¬ K w := fun h => (solid w h).2.1 rfl
  by_cases tv : t = v
  · subst tv
    refine lanes_any (L0:=[(s,w,fun c => K c ∧ c ≠ t),(t,w,fun _ => False),(w,r,fun _ => False)]) (L1:=[])
      (.cons p hs.2.1 hs.1 (fun h => nr h.1) <| .move vw ht.1 <| .move wr wn .nil) .nil
      (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
    have := solid c
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind
  · have q : Way G K v t := (st.symm.trans ks sv).elim (fun e => absurd e.symm tv) id
    refine lanes_any (L0:=[(s,w,fun c => K c ∧ c ≠ v),(v,w,fun _ => False),(w,r,fun _ => False)]) (L1:=[(t,v,K)])
      (.cons p hs.2.1 hs.1 (fun h => nr h.1) <| .move vw hv.1 <| .move wr wn .nil)
      (.cons q tv ht.1 nr .nil)
      (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
    have := solid c
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind

/-- The number of pebbles on a set of sites. -/
theorem budget {A B : Board V} (S : V → Prop) [DecidablePred S] {x w : V} (xw : x ≠ w)
    (pay : ∀ v, S v → A v + B v + (if v = w then 2 else 0) ≤ 2 + if v = x then 2 else 0) (sw : S w) :
    total G.verts (fun v => if S v then A v + B v else 0) ≤ 2 * countPred G S := by
  unfold countPred
  have e : total G.verts (fun v => if S v then A v + B v else 0) + total G.verts (fun v => if v = w then 2 else 0) ≤
      2 * total G.verts (fun v => if S v then 1 else 0) + total G.verts (fun v => if v = x then 2 else 0) := by
    rw [← total_scale_left,← total_add,← total_add]
    refine total_le_total fun v _ => ?_
    have := pay v
    by_cases sv : S v
    · have := this sv
      simp only [if_pos sv]; omega
    · have : v ≠ w := fun e => sv (e ▸ sw)
      simp only [if_neg sv,if_neg this]; omega
  rw [total_ite_eq G.nodup (G.complete w),total_ite_eq G.nodup (G.complete x)] at e
  omega

/-- Both layers hold a pebble. -/
def Solid (A B : Board V) (r v : V) : Prop := v ≠ r ∧ 1 ≤ A v ∧ 1 ≤ B v

/-- **An empty root neighbour has at most one neighbour in the component of a pair.** Loss of mass at least `2p`,
    induction hypothesis, any other sites. The component is that of solid sites. -/
theorem one_neighbour {c : Connected G} (hd : Within G r) (hk : IsKConnected G 2) (below : GoalBelow G.order)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {x u u' w : V} (wr : G.adj w r) (aw : A w = 0) (bw : B w = 0)
    (sx : Solid A B r x) (bx : 3 ≤ B x) (hu : Of G (Solid A B r) x u) (hu' : Of G (Solid A B r) x u')
    (uw : G.adj u w) (uw' : G.adj u' w) : u = u' := by
  classical
  apply Classical.byContradiction
  intro ne
  let K := Of G (Solid A B r) x
  have wn : w ≠ r := adj_ne wr
  have solid : ∀ {A' B' : Board V}, (∀ v, K v → A v ≤ A' v ∧ B v ≤ B' v) →
      ∀ v, K v → v ≠ r ∧ v ≠ w ∧ 1 ≤ A' v ∧ 1 ≤ B' v := by
    intro A' B' le v kv
    have := le v kv
    have h := kv.1
    refine ⟨h.1,fun e => ?_,by have := h.2.1; omega,by have := h.2.2; omega⟩
    have := h.2.1; rw [e] at this; omega
  have kx : K x := ⟨sx,.refl x⟩
  have xw : x ≠ w := (solid (A':=A) (B':=B) (fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩) x kx).2.1
  have kin : ∀ {a b}, K a → K b → Kin G K a b := fun ha hb => Of.kin sx ha hb
  have win : ∀ {A' B' : Board V}, (∀ v, K v → A v ≤ A' v ∧ B v ≤ B' v) → ∀ {s t}, K s → K t →
      ((s ≠ t ∧ (2 ≤ A' s ∨ 3 ≤ B' s) ∧ 2 ≤ B' t) ∨ (s = t ∧ (2 ≤ A' s ∧ 3 ≤ B' s ∨ 4 ≤ B' s))) →
      Solves (Cart G K2Graph) (two A' B') (r,0) := by
    intro A' B' le s t ks kt pay
    exact two_exits wr (solid le) ks kt uw uw' ne hu hu' (kin ks hu) (kin ks hu') (kin ks kt) pay
  have same : ∀ v, K v → A v ≤ A v ∧ B v ≤ B v := fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩
  -- a second token
  have one : ∀ t, K t → (t ≠ x → A t = 1 ∧ B t = 1) ∧ (t = x → A t = 1 ∧ B t = 3) := by
    intro t kt
    have h := kt.1
    refine ⟨fun e => ?_,fun e => ?_⟩
    · have a : ¬ 2 ≤ A t := fun a => bad (win same kt kx (.inl ⟨e,.inl a,by omega⟩))
      have b : ¬ 2 ≤ B t := fun b => bad (win same kx kt (.inl ⟨Ne.symm e,.inr bx,b⟩))
      have := h.2; omega
    · subst e
      have a : ¬ 2 ≤ A t := fun a => bad (win same kt kt (.inr ⟨rfl,.inl ⟨a,bx⟩⟩))
      have b : ¬ 4 ≤ B t := fun b => bad (win same kt kt (.inr ⟨rfl,.inr b⟩))
      have := h.2; omega
  let S : V → Prop := fun v => v = w ∨ K v
  have way : Way G K w x := by
    rcases kin kx hu with e | q
    · exact .edge (e ▸ uw)
    · exact q.snoc hu uw
  have nr : ¬ K r := fun h => h.1.1 rfl
  have nw : ¬ K w := fun h => (solid same w h).2.1 rfl
  -- an arrival inside the component
  have arr0 : ∀ (A' B' : Board V), (∀ v, S v → A v ≤ A' v ∧ B v ≤ B' v) → ∀ s, K s →
      Solves (Cart G K2Graph) (two (addBoard A' (single s 1)) B') (r,0) := by
    intro A' B' le s ks
    have hs := le s (.inr ks)
    have hx := le x (.inr kx)
    have := ks.1.2
    refine win (fun v kv => ?_) ks kx ?_
    · have := le v (.inr kv); simp only [addBoard]; omega
    · by_cases e : s = x
      · subst e; exact .inr ⟨rfl,.inl ⟨by simp only [addBoard,single,if_true]; omega,by omega⟩⟩
      · exact .inl ⟨e,.inl (by simp only [addBoard,single,if_true]; omega),by omega⟩
  have arr1 : ∀ (A' B' : Board V), (∀ v, S v → A v ≤ A' v ∧ B v ≤ B' v) → ∀ s, K s →
      Solves (Cart G K2Graph) (two A' (addBoard B' (single s 1))) (r,0) := by
    intro A' B' le s ks
    have hs := le s (.inr ks)
    have hx := le x (.inr kx)
    have := ks.1.2
    refine win (fun v kv => ?_) kx ks ?_
    · have := le v (.inr kv); simp only [addBoard]; omega
    · by_cases e : s = x
      · subst e; exact .inr ⟨rfl,.inr (by simp only [addBoard,single,if_true]; omega)⟩
      · refine .inl ⟨Ne.symm e,.inr ?_,?_⟩
        · simp only [addBoard]; omega
        · simp only [addBoard,single,if_true]; omega
  -- pebbles on `w`
  have door : ∀ (A' B' : Board V), (∀ v, K v → A v ≤ A' v ∧ B v ≤ B' v) →
      (1 ≤ A' w ∨ 2 ≤ B' w ∨ 1 ≤ B' w ∧ 1 ≤ B' r) → Solves (Cart G K2Graph) (two A' B') (r,0) := by
    intro A' B' le h
    have hx := le x kx
    by_cases d : 1 ≤ A' w ∨ 2 ≤ B' w
    · refine lanes_any (L0:=[(x,w,K),(w,r,fun _ => False)]) (L1:=[])
        (.cons way xw sx.1 nr <| .move wr wn .nil) .nil
        (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
      have := solid le c
      have := sx.2
      simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
      grind
    · refine lanes_any (L0:=[]) (L1:=[(x,w,K),(w,r,fun _ => False)]) .nil
        (.cons way xw sx.1 nr <| .move wr wn .nil)
        (by simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
      have := solid le c
      have := sx.2
      simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
      grind
  have absorb : ProtectedAbsorb G r S (fun _ => False) A B := by
    refine ⟨fun h => h.elim (fun e => wn e.symm) nr,id,fun _ _ h => h,fun _ h => h.elim,fun _ _ _ ⟨_,h,_⟩ => h.elim,?_,?_,?_⟩
    · intro A' B' s hs le _
      rcases hs with e | ks
      · subst e
        refine door _ _ (fun v kv => ?_) (.inl (by simp [addBoard,single]))
        have := le v (.inr kv); simp only [addBoard]; omega
      · exact arr0 A' B' le s ks
    · intro A' B' s hs le _ br
      rcases hs with e | ks
      · subst e
        refine door _ _ (fun v kv => ?_) (.inr (.inr ⟨by simp [addBoard,single],by simp only [addBoard]; omega⟩))
        have := le v (.inr kv); simp only [addBoard]; omega
      · exact arr1 A' B' le s ks
    · intro A' B' s t hs ht le _
      have lift : ∀ (b : V), ∀ v, S v → A v ≤ A' v ∧ B v ≤ addBoard B' (single b 1) v := fun b v sv => by
        have := le v sv; simp only [addBoard]; omega
      rcases ht with e | kt
      · rcases hs with e' | ks
        · subst e; subst e'
          refine door _ _ (fun v kv => ?_) (.inr (.inl (by simp only [addBoard,single,if_true]; omega)))
          have := le v (.inr kv); simp only [addBoard]; omega
        · have h := arr1 A' (addBoard B' (single t 1)) (lift t) s ks
          have q : addBoard (addBoard B' (single t 1)) (single s 1) = addBoard (addBoard B' (single s 1)) (single t 1) := by
            funext v; simp only [addBoard]; omega
          rwa [q] at h
      · exact arr1 A' (addBoard B' (single s 1)) (lift s) t kt
  refine bad (minimal_subset_contract_wins hd hk below big S (fun _ => False) (s₀:=w) (.inl rfl) absorb
    (budget S xw (fun v sv => ?_) (.inl rfl)))
  rcases sv with e | kv
  · subst e; rw [aw,bw]; simp [Ne.symm xw]
  · have := one v kv
    have nv : v ≠ w := fun e => nw (e ▸ kv)
    by_cases e : v = x
    · have := this.2 e; simp only [if_neg nv,if_pos e]; omega
    · have := this.1 e; simp only [if_neg nv,if_neg e]; omega
end Seven
#print axioms Seven.lanes_any
#print axioms Seven.two_exits
#print axioms Seven.one_neighbour
