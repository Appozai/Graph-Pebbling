import SevenBlob

/-! # Hubs
    `Hub z x x' w`: two pairs `x`, `x'` on or next to a solid site `z`, which is next to an empty root neighbour `w` (the
    door).
    `Zone` is the component of solid sites around `z`.
    * `hit`: one more pebble anywhere in the zone or on the door, in either layer, wins.
    * `exact`: in a loss the zone holds the two pairs and nothing else.
    * `leave`: the zone brings one pebble to each layer of any site next to it.
    Every graph, root, order and number of pairs; no price in this file. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A move from `a` to `b`, or nothing if they are the same site. -/
def hopTo (a b : V) : Run V := if a = b then [] else [(a,b,fun _ => False)]

theorem Runs.hopTo {a b : V} {L : Run V} (w : a = b ∨ G.adj a b) (ar : a ≠ r) (h : Runs G r L) :
    Runs G r (hopTo a b ++ L) := by
  unfold Seven.hopTo
  by_cases e : a = b
  · rw [if_pos e]; exact h
  · rw [if_neg e]; exact .move (w.resolve_left e) ar h

theorem uses_hopTo (a b : V) (L : Run V) (v : V) :
    uses (hopTo a b ++ L) v = (if a ≠ b ∧ v = a then 2 else 0) + uses L v := by
  unfold hopTo uses
  by_cases e : a = b
  · simp [e]
  · simp [e]

theorem gots_hopTo (a b : V) (L : Run V) (v : V) :
    gots (hopTo a b ++ L) v = (if a ≠ b ∧ v = b then 1 else 0) + gots L v := by
  unfold hopTo gots
  by_cases e : a = b
  · simp [e]
  · simp [e]

/-- Two pairs on or next to a solid site that is next to an empty root neighbour. -/
structure Hub (G : Graph V) (r : V) (A B : Board V) (z x x' w : V) : Prop where
  wr : G.adj w r
  aw : A w = 0
  bw : B w = 0
  zw : G.adj z w
  xz : x = z ∨ G.adj x z
  xz' : x' = z ∨ G.adj x' z
  ne : x ≠ x'
  sz : Solid A B r z
  sx : Solid A B r x
  sx' : Solid A B r x'
  bx : 3 ≤ B x
  bx' : 3 ≤ B x'

/-- The component of solid sites around `z`. -/
def Zone (G : Graph V) (r : V) (A B : Board V) (z v : V) : Prop := Of G (Solid A B r) z v

/-- `B'` has at least the pebbles of `B` on `S`. -/
def Over (S : V → Prop) (A B A' B' : Board V) : Prop := ∀ v, S v → A v ≤ A' v ∧ B v ≤ B' v

theorem Over.refl (S : V → Prop) (A B : Board V) : Over S A B A B := fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩
theorem Over.mono {S T : V → Prop} {A B A' B' : Board V} (h : ∀ v, T v → S v) (o : Over S A B A' B') : Over T A B A' B' :=
  fun v t => o v (h v t)
theorem Over.add {S : V → Prop} {A B A' B' C D : Board V} (o : Over S A B A' B') :
    Over S A B (addBoard A' C) (addBoard B' D) := fun v s => by have := o v s; simp only [addBoard]; omega

namespace Hub
variable {A B : Board V} {z x x' w : V}

theorem swap (h : Hub G r A B z x x' w) : Hub G r A B z x' x w :=
  ⟨h.wr,h.aw,h.bw,h.zw,h.xz',h.xz,h.ne.symm,h.sz,h.sx',h.sx,h.bx',h.bx⟩

theorem zone_z (h : Hub G r A B z x x' w) : Zone G r A B z z := ⟨h.sz,.refl z⟩
theorem zone_x (h : Hub G r A B z x x' w) : Zone G r A B z x := ⟨h.sx,h.xz.imp id fun a => .edge (G.symm a)⟩
theorem zone_x' (h : Hub G r A B z x x' w) : Zone G r A B z x' := h.swap.zone_x
theorem not_door (h : Hub G r A B z x x' w) : ¬ Solid A B r w := fun s => by have := s.2.1; have := h.aw; omega

/-- **One more pebble wins.** The extra pebble is at `(s,0)` or at `(s,1)`, `s` in the zone. -/
theorem third (h : Hub G r A B z x x' w) {A' B' : Board V} (o : Over (Zone G r A B z) A B A' B') {s : V}
    (zs : Zone G r A B z s) (more : A s + 1 ≤ A' s ∨ B s + 1 ≤ B' s) : Solves (Cart G K2Graph) (two A' B') (r,0) := by
  have wn := adj_ne h.wr
  have zw := adj_ne h.zw
  have ne := h.ne
  have solid : ∀ v, Zone G r A B z v → v ≠ r ∧ v ≠ w ∧ 1 ≤ A v ∧ 1 ≤ B v ∧ A v ≤ A' v ∧ B v ≤ B' v := fun v k =>
    ⟨k.1.1,fun e => h.not_door (e ▸ k.1),k.1.2.1,k.1.2.2,(o v k).1,(o v k).2⟩
  have h1 := solid z h.zone_z
  have h2 := solid x h.zone_x
  have h3 := solid x' h.zone_x'
  have h4 := solid s zs
  have b1 := h.bx
  have b2 := h.bx'
  have nr : ¬ Zone G r A B z r := fun k => (solid r k).1 rfl
  by_cases sz : s = z
  · subst sz
    refine lanes_any (L0:=hopTo x s ++ (hopTo x' s ++ [(s,w,fun _ => False),(s,w,fun _ => False),
        (w,r,fun _ => False)])) (L1:=[])
      (.hopTo h.xz h2.1 <| .hopTo h.xz' h3.1 <| .move h.zw h1.1 <| .move h.zw h1.1 <| .move h.wr wn .nil) .nil
      (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
    simp only [uses_hopTo,gots_hopTo]
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind
  · have q : Way G (Zone G r A B z) z s := zs.2.elim (fun e => absurd e sz) fun w =>
      Of.way (G:=G) (K:=Solid A B r) (x:=z) zs w.rev
    refine lanes_any (L0:=hopTo x z ++ (hopTo x' z ++ [(z,w,fun _ => False),(z,w,fun _ => False),
        (w,r,fun _ => False)])) (L1:=[(s,z,Zone G r A B z)])
      (.hopTo h.xz h2.1 <| .hopTo h.xz' h3.1 <| .move h.zw h1.1 <| .move h.zw h1.1 <| .move h.wr wn .nil)
      (.cons q sz h4.1 nr .nil)
      (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
    have := solid c
    simp only [uses_hopTo,gots_hopTo]
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind

/-- **A pebble on the door wins**, in either layer. -/
theorem onDoor (h : Hub G r A B z x x' w) {A' B' : Board V} (o : Over (Zone G r A B z) A B A' B')
    (more : 1 ≤ A' w ∨ 1 ≤ B' w) : Solves (Cart G K2Graph) (two A' B') (r,0) := by
  have wn := adj_ne h.wr
  have zw := adj_ne h.zw
  have ne := h.ne
  have solid : ∀ v, Zone G r A B z v → v ≠ r ∧ v ≠ w ∧ 1 ≤ A v ∧ 1 ≤ B v ∧ A v ≤ A' v ∧ B v ≤ B' v := fun v k =>
    ⟨k.1.1,fun e => h.not_door (e ▸ k.1),k.1.2.1,k.1.2.2,(o v k).1,(o v k).2⟩
  have h1 := solid z h.zone_z
  have h2 := solid x h.zone_x
  have h3 := solid x' h.zone_x'
  have b1 := h.bx
  have b2 := h.bx'
  refine lanes_any (L0:=hopTo x z ++ [(z,w,fun _ => False),(w,r,fun _ => False)])
      (L1:=hopTo x' z ++ [(z,w,fun _ => False)])
      (.hopTo h.xz h2.1 <| .move h.zw h1.1 <| .move h.wr wn .nil) (.hopTo h.xz' h3.1 <| .move h.zw h1.1 .nil)
      (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
  simp only [uses_hopTo,gots_hopTo]
  simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
  grind

/-- **The zone of a hub in a loss** holds the two pairs and one pebble per layer everywhere else. -/
theorem exact (h : Hub G r A B z x x' w) (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) {v : V}
    (zv : Zone G r A B z v) : A v = 1 ∧ B v = if v = x ∨ v = x' then 3 else 1 := by
  have wn := adj_ne h.wr
  have zw := adj_ne h.zw
  have ne := h.ne
  have solid : ∀ v, Zone G r A B z v → v ≠ r ∧ v ≠ w ∧ 1 ≤ A v ∧ 1 ≤ B v := fun v k =>
    ⟨k.1.1,fun e => h.not_door (e ▸ k.1),k.1.2.1,k.1.2.2⟩
  have h1 := solid z h.zone_z
  have h2 := solid x h.zone_x
  have h3 := solid x' h.zone_x'
  have h4 := solid v zv
  have b1 := h.bx
  have b2 := h.bx'
  have nr : ¬ Zone G r A B z r := fun k => (solid r k).1 rfl
  -- otherwise one pebble fewer on `v` is enough for the board of `third`
  apply Classical.byContradiction
  intro no
  apply bad
  by_cases vz : v = z
  · subst vz
    refine lanes_any (L0:=hopTo x v ++ (hopTo x' v ++ [(v,w,fun _ => False),(v,w,fun _ => False),
        (w,r,fun _ => False)])) (L1:=[])
      (.hopTo h.xz h2.1 <| .hopTo h.xz' h3.1 <| .move h.zw h1.1 <| .move h.zw h1.1 <| .move h.wr wn .nil) .nil
      (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
    simp only [uses_hopTo,gots_hopTo]
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind
  · have q : Way G (Zone G r A B z) z v := zv.2.elim (fun e => absurd e vz) fun w =>
      Of.way (G:=G) (K:=Solid A B r) (x:=z) zv w.rev
    refine lanes_any (L0:=hopTo x z ++ (hopTo x' z ++ [(z,w,fun _ => False),(z,w,fun _ => False),
        (w,r,fun _ => False)])) (L1:=[(v,z,Zone G r A B z)])
      (.hopTo h.xz h2.1 <| .hopTo h.xz' h3.1 <| .move h.zw h1.1 <| .move h.zw h1.1 <| .move h.wr wn .nil)
      (.cons q vz h4.1 nr .nil)
      (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
    have := solid c
    simp only [uses_hopTo,gots_hopTo]
    simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
    grind

/-- Walks inside a zone. -/
theorem _root_.Seven.Zone.walk {a b : V} (ha : Zone G r A B z a) (hb : Zone G r A B z b) (sz : Solid A B r z)
    (ne : a ≠ b) : Way G (Zone G r A B z) b a :=
  (Of.kin (G:=G) (K:=Solid A B r) (x:=z) sz ha hb).elim (fun e => absurd e.symm ne) id

/-- **A pebble on a site between two zones wins**, in either layer. -/
theorem between (h : Hub G r A B z x x' w) {t y y' d : V} (k : Hub G r A B t y y' d)
    (apart : ∀ v, Zone G r A B z v → ¬ Zone G r A B t v) {e u v : V} (er : ¬ G.adj e r) (en : e ≠ r) (ae : A e = 0)
    (zu : Zone G r A B z u) (ue : G.adj u e) (tv : Zone G r A B t v) (ve : G.adj v e) {A' B' : Board V}
    (o : Over (Zone G r A B z) A B A' B') (o' : Over (Zone G r A B t) A B A' B') (more : 1 ≤ A' e ∨ 1 ≤ B' e) :
    Solves (Cart G K2Graph) (two A' B') (r,0) := by
  have wn := adj_ne k.wr
  have zw := adj_ne k.zw
  have ne := k.ne
  have eu := adj_ne ue
  have ev := adj_ne ve
  have ed : e ≠ d := fun q => er (q ▸ k.wr)
  have solid : ∀ v, Zone G r A B z v → v ≠ r ∧ v ≠ d ∧ v ≠ e ∧ 1 ≤ A v ∧ 1 ≤ B v ∧ A v ≤ A' v ∧ B v ≤ B' v :=
    fun v q => ⟨q.1.1,fun e => k.not_door (e ▸ q.1),fun e => by have := q.1.2.1; rw [e] at this; omega,
      q.1.2.1,q.1.2.2,(o v q).1,(o v q).2⟩
  have solid' : ∀ v, Zone G r A B t v → v ≠ r ∧ v ≠ d ∧ v ≠ e ∧ 1 ≤ A v ∧ 1 ≤ B v ∧ A v ≤ A' v ∧ B v ≤ B' v :=
    fun v q => ⟨q.1.1,fun e => k.not_door (e ▸ q.1),fun e => by have := q.1.2.1; rw [e] at this; omega,
      q.1.2.1,q.1.2.2,(o' v q).1,(o' v q).2⟩
  have h1 := solid' t k.zone_z
  have h2 := solid' y k.zone_x
  have h3 := solid' y' k.zone_x'
  have h4 := solid x h.zone_x
  have h5 := solid' v tv
  have b1 := k.bx
  have b2 := k.bx'
  have b3 := h.bx
  have nr : ¬ Zone G r A B z r := fun q => (solid r q).1 rfl
  have nr' : ¬ Zone G r A B t r := fun q => (solid' r q).1 rfl
  have p : Way G (Zone G r A B z) e x := by
    by_cases q : x = u
    · exact .edge (q ▸ ue)
    · exact (Zone.walk h.zone_x zu h.sz q).snoc zu ue
  have a1 := apart t; have a2 := apart y; have a3 := apart y'; have a4 := apart v; have a5 := apart x h.zone_x
  have t1 := k.zone_z; have t2 := k.zone_x; have t3 := k.zone_x'; have t4 := h.zone_x
  by_cases vt : v = t
  · subst vt
    rcases more with m | m
    · refine lanes_any (L0:=hopTo y v ++ (hopTo y' v ++ [(x,e,Zone G r A B z),(e,v,fun _ => False),
          (v,d,fun _ => False),(v,d,fun _ => False),(d,r,fun _ => False)])) (L1:=[])
        (.hopTo k.xz h2.1 <| .hopTo k.xz' h3.1 <| .cons p h4.2.2.1 h4.1 nr <| .move (G.symm ve) en <|
          .move k.zw h1.1 <| .move k.zw h1.1 <| .move k.wr wn .nil) .nil
        (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
      have := solid c
      have := apart c
      clear p o o' solid solid' apart
      simp only [uses_hopTo,gots_hopTo]
      simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
      grind (splits := 30)
    · refine lanes_any (L0:=hopTo y v ++ (hopTo y' v ++ [
          (v,d,fun _ => False),(v,d,fun _ => False),(d,r,fun _ => False)]))
        (L1:=[(x,e,Zone G r A B z),(e,v,fun _ => False)])
        (.hopTo k.xz h2.1 <| .hopTo k.xz' h3.1 <| .move k.zw h1.1 <| .move k.zw h1.1 <| .move k.wr wn .nil)
        (.cons p h4.2.2.1 h4.1 nr <| .move (G.symm ve) en .nil)
        (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
      have := solid c
      have := apart c
      clear p o o' solid solid' apart
      simp only [uses_hopTo,gots_hopTo]
      simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
      grind (splits := 30)
  · have q := Zone.walk tv k.zone_z k.sz vt
    rcases more with m | m
    · refine lanes_any (L0:=hopTo y t ++ (hopTo y' t ++ [(x,e,Zone G r A B z),(e,v,fun _ => False),
          (t,d,fun _ => False),(t,d,fun _ => False),(d,r,fun _ => False)])) (L1:=[(v,t,Zone G r A B t)])
        (.hopTo k.xz h2.1 <| .hopTo k.xz' h3.1 <| .cons p h4.2.2.1 h4.1 nr <| .move (G.symm ve) en <|
          .move k.zw h1.1 <| .move k.zw h1.1 <| .move k.wr wn .nil) (.cons q vt h5.1 nr' .nil)
        (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
      have := solid c
      have := solid' c
      have := apart c
      clear p q o o' solid solid' apart
      simp only [uses_hopTo,gots_hopTo]
      simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
      grind (splits := 30)
    · refine lanes_any (L0:=hopTo y t ++ (hopTo y' t ++ [
          (t,d,fun _ => False),(t,d,fun _ => False),(d,r,fun _ => False)]))
        (L1:=[(x,e,Zone G r A B z),(e,v,fun _ => False),(v,t,Zone G r A B t)])
        (.hopTo k.xz h2.1 <| .hopTo k.xz' h3.1 <| .move k.zw h1.1 <| .move k.zw h1.1 <| .move k.wr wn .nil)
        (.cons p h4.2.2.1 h4.1 nr <| .move (G.symm ve) en <| .cons q vt h5.1 nr' .nil)
        (by simp only [gots_hopTo]; simp only [gots,List.map,List.sum_cons,List.sum_nil]; grind) fun c cr => ?_
      have := solid c
      have := solid' c
      have := apart c
      clear p q o o' solid solid' apart
      simp only [uses_hopTo,gots_hopTo]
      simp only [uses,gots,List.map,List.sum_cons,List.sum_nil]
      grind (splits := 30)
end Hub
end Seven
#print axioms Seven.Hub.third
#print axioms Seven.Hub.onDoor
#print axioms Seven.Hub.exact
#print axioms Seven.Hub.between
