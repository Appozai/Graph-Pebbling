import SevenShared

/-! # No rigid board fails two
    `fork`: in a 2-connected graph, a full group sends one pebble along single pebbles off its hub to an empty
    site, and at the same time one pebble through its hub.
    `Stage.none`: in a 2-connected graph in which every vertex is within distance three of the root, there is
    no board as in `SevenRules` with seven or more pairs and `pairs ≤ empty + 5`. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}
open Ports

/-- A walk that leaves a set has a first step out of it. -/
theorem walk_exit {L : List V} {P : V → Prop} {u v : V} (w : WalkAvoid G L u v) :
    P u → ¬ P v → ∃ a y, P a ∧ G.adj a y ∧ ¬ P y ∧ y ∉ L := by
  induction w with
  | refl _ => exact fun a b => absurd a b
  | @step a b c ha e w ih =>
    intro pa nc
    by_cases pb : P b
    · exact ih pb nc
    · exact ⟨a,b,pa,e,pb,by cases w <;> assumption⟩

namespace Stage
variable {C : Board V} {q : V → V × V} {hb : V → V} (s : Stage G r C q hb)
include s

/-- **Fork.** -/
theorem fork (conn : IsKConnected G 2) {j : V} (f : Fu G C q j) : ∃ P : V → Prop,
    (∀ v, P v → Comp G C (hb j) v) ∧ (∃ a y, P a ∧ G.adj a y ∧ C y = 0) ∧
    (∀ a t t', P a → G.adj a t → G.adj (hb j) t' →
      Gives G C (Comp G C (hb j)) (addBoard (single t 1) (single t' 1))) ∧
    ∀ a t t' u, P a → G.adj a t → G.adj (hb j) t' → 1 ≤ C u → ¬ P u → u ≠ hb j →
      Gives G C (fun v => Comp G C (hb j) v ∨ v = u)
        (addBoard (addBoard (single t 1) (single t' 1)) (single u 1)) := by
  classical
  have F := s.full j f
  have m2 : mass G (load C q j) = 2 := f
  obtain ⟨x,hx⟩ := some_site (G := G) (U := load C q j) (by omega)
  have md := mass_drop (G := G) hx
  obtain ⟨x',hx'⟩ := some_site (G := G) (U := drop (load C q j) x) (by omega)
  have ld := drop_add hx
  have two : ∀ v, single x 1 v + single x' 1 v ≤ load C q j v := fun v => by
    have a := congrFun ld v
    simp only [addBoard] at a
    by_cases e : v = x'
    · subst e; simp only [single,if_true] at a ⊢; omega
    · simp only [single,if_neg e] at a ⊢; omega
  have hx2 : 1 ≤ load C q j x' := Nat.le_trans hx' (drop_le x')
  have adj : ∀ {x}, 1 ≤ load C q j x → G.adj x (hb j) := fun {x} h => F.near x (by show 1 ≤ 2 * _; omega)
  have inK : ∀ {x}, 1 ≤ load C q j x → Comp G C (hb j) x := fun {x} h => by
    obtain ⟨e,p⟩ := load_at h
    exact s.small_in f p e x (.inl rfl)
  let D : Board V := cut C fun v => v ≠ hb j
  have dle : ∀ v, 1 ≤ D v → 1 ≤ C v := fun v h => by simp only [D,cut] at h; split at h <;> omega
  have dne : ∀ v, 1 ≤ D v → v ≠ hb j := fun v h e => by
    simp only [D,cut] at h; rw [if_neg fun n => n e] at h; omega
  have dpos : ∀ v, 1 ≤ C v → v ≠ hb j → 1 ≤ D v := fun v h e => by simp only [D,cut]; rw [if_pos e]; exact h
  have xh : x ≠ hb j := fun e => G.irrefl _ (e ▸ adj hx)
  have cx : 1 ≤ C x := by have := (load_at hx).2; omega
  let P : V → Prop := Comp G D x
  have PK : ∀ v, P v → Comp G C (hb j) v := fun v h => (inK hx).trans (h.mono dle)
  have main : ∀ a t t' (U : Board V), P a → G.adj a t → G.adj (hb j) t' →
      (∀ v, U v ≤ 1) → (∀ v, 1 ≤ U v → 1 ≤ C v ∧ ¬ P v ∧ v ≠ hb j) →
      Gives G C (fun v => Comp G C (hb j) v ∨ 1 ≤ U v) (addBoard (addBoard (single t 1) (single t' 1)) U) := by
    intro a t t' U pa e e' u1 up
    obtain ⟨l,p,nd,on⟩ := pa.path
    have onP : ∀ v ∈ l, P v := fun v h => pa.trans (on v h).symm
    have one : ∀ v, sg l v ≤ 1 := fun v => List.nodup_iff_count.1 nd v
    have d1 : Delivers G (addBoard (single x 2) (sg l)) t 1 := move_one (k := 1) e p.pair
    have d2 : Delivers G (addBoard (single x' 2) (single (hb j) 1)) t' 1 := move_one (k := 1) e'
      (delivers_plus (i := 1) (j := 1) (move_one (k := 1) (adj hx2) (lone x' 2)) (lone (hb j) 1))
    obtain ⟨E1,w1,l1⟩ := d1
    obtain ⟨E2,w2,l2⟩ := d2
    have comm : ∀ X Y : Board V, addBoard X Y = addBoard Y X := fun X Y => by
      funext v; simp only [addBoard]; omega
    refine ⟨addBoard (addBoard (addBoard (single x 2) (sg l)) (addBoard (single x' 2) (single (hb j) 1))) U,
      addBoard (addBoard E1 E2) U,fun v => ?_,fun v hv => ?_,?_,fun v => ?_⟩
    · have a := two v
      have ll := load_le (C := C) (q := q) (w := j) v
      have o := s.odd v
      have loose : sg l v + single (hb j) 1 v + U v ≤ 1 ∧ (1 ≤ sg l v + single (hb j) 1 v + U v → 1 ≤ C v) := by
        by_cases h : v ∈ l
        · have pv := onP v h
          have n1 : v ≠ hb j := dne v pv.right
          have u0 : U v = 0 := Classical.byContradiction fun n => (up v (by omega)).2.1 pv
          have := one v
          simp only [single,if_neg n1,u0]; exact ⟨by omega,fun _ => dle v pv.right⟩
        · rw [sg_zero h]
          by_cases e : v = hb j
          · have u0 : U v = 0 := Classical.byContradiction fun n => (up v (by omega)).2.2 e
            simp only [single,if_pos e,u0]; exact ⟨by omega,fun _ => by rw [e,F.hub]; omega⟩
          · have := u1 v
            simp only [single,if_neg e]; exact ⟨by omega,fun h => (up v (by omega)).1⟩
      have s2 : ∀ y, single y 2 v = 2 * single y 1 v := fun y => by simp only [single]; split <;> omega
      simp only [addBoard,s2]; omega
    · by_cases u0 : 1 ≤ U v
      · exact .inr u0
      · left
        by_cases h1 : v = x
        · exact h1 ▸ inK hx
        · by_cases h2 : v = x'
          · exact h2 ▸ inK hx2
          · by_cases h3 : v = hb j
            · rw [h3]; exact .refl (by rw [F.hub]; exact Nat.le_refl _)
            · by_cases h4 : v ∈ l
              · exact PK v (onP v h4)
              · simp only [addBoard,single,if_neg h1,if_neg h2,if_neg h3,sg_zero h4] at hv; omega
    · rw [comm _ U,comm _ U]
      refine reach_add_left G U (reach_trans (reach_add_left G _ w2) ?_)
      rw [comm _ E2,comm E1 E2]
      exact reach_add_left G E2 w1
    · have : single t 1 v ≤ E1 v := by
        by_cases e : v = t
        · subst e; simp only [single,if_true]; omega
        · simp only [single,if_neg e]; omega
      have : single t' 1 v ≤ E2 v := by
        by_cases e : v = t'
        · subst e; simp only [single,if_true]; omega
        · simp only [single,if_neg e]; omega
      simp only [addBoard]; omega
  refine ⟨P,PK,?_,fun a t t' pa e e' => ?_,fun a t t' u pa e e' cu nu ne => ?_⟩
  · have w := conn.2 [hb j] (by simp) x r (by simpa using xh)
      (by simp only [List.mem_singleton]; intro e; have := F.hub; rw [← e,s.root] at this; omega)
    obtain ⟨a,y,pa,e,ny,yl⟩ := walk_exit (P := P) w (.refl (dpos x cx xh))
      (fun h => by have := dle r h.right; rw [s.root] at this; omega)
    refine ⟨a,y,pa,e,Classical.byContradiction fun h => ny ?_⟩
    exact pa.trans (.step pa.right e (.refl (dpos y (by omega) (by simpa using yl))))
  · exact (main a t t' (fun _ => 0) pa e e' (fun _ => by omega) (fun v h => by omega)).mono
      (fun v h => h.elim id fun h => by omega) fun v => by simp only [addBoard]; omega
  · exact (main a t t' (single u 1) pa e e' (fun v => by simp only [single]; split <;> omega)
      (fun v h => by
        by_cases e : v = u
        · subst e; exact ⟨cu,nu,ne⟩
        · simp only [single,if_neg e] at h; omega)).mono
      (fun v h => h.elim .inl fun h => .inr (by
        by_cases e : v = u
        · exact e
        · simp only [single,if_neg e] at h; omega)) fun v => Nat.le_refl _

theorem pairs_three {a b c : V} (fa : Fu G C q a) (fb : Fu G C q b) (fc : Fu G C q c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (n : ∀ i, Fu G C q i → ¬ Gives G C (Comp G C (hb i)) (single r 1)) :
    pairsOn G C (fun v => Comp G C (hb a) v ∨ Comp G C (hb b) v ∨ Comp G C (hb c) v) ≤ 6 := by
  classical
  have x := s.pairs fa (n a fa); have y := s.pairs_two fb fc bc (n b fb) (n c fc)
  have : pairsOn G C (fun v => Comp G C (hb a) v ∨ Comp G C (hb b) v ∨ Comp G C (hb c) v) ≤
      pairsOn G C (Comp G C (hb a)) + pairsOn G C (fun v => Comp G C (hb b) v ∨ Comp G C (hb c) v) := by
    unfold pairsOn
    rw [← total_add]
    refine total_le_total fun v _ => ?_
    by_cases p : Comp G C (hb a) v
    · rw [if_pos (.inl p),if_pos p]; omega
    · by_cases p' : Comp G C (hb b) v ∨ Comp G C (hb c) v
      · rw [if_pos (.inr p'),if_pos p']; omega
      · rw [if_neg fun h => h.elim p p']; omega
  omega

/-- **No such board.** -/
theorem none {k : Nat} (small : k ≤ 3) (hk : pairSum G C = sites G (fun v => v ≠ r ∧ C v = 0) + 2 + k)
    (seven : 7 ≤ pairSum G C) (conn : IsKConnected G 2) (d : Within G r) : False := by
  classical
  have self := fun {j} (f : Fu G C q j) => s.no_self small hk f
  have sp := fun {i z} (f : Fu G C q i) (t : Tt G C hb i z) => s.spare small hk seven f t
  have np := fun {i j} (f : Fu G C q i) (g : Fu G C q j) (ne : i ≠ j) => s.no_pair small hk seven f g ne
  obtain ⟨a,b,c,u,v,z,fa,fb,fc,fu,fv,nd,ta,la,eb,ec,eu,ev⟩ := s.five small hk seven
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  by_cases el : 11 ≤ pairSum G C
  · refine three_groups s.all s.root s.odd s.fail el (s.host fa) (s.host fb) (s.host fc)
      (s.sep a b fa fb (by grind)) (s.sep a c fa fc (by grind)) (s.sep b c fb fc (by grind))
      (s.pairs_three fa fb fc (by grind) (by grind) (by grind) fun i f => self f)
      ⟨s.root_off fa (self fa),s.root_off fb (self fb),s.root_off fc (self fc)⟩ (S := Tt G C hb a)
      (fun t ct rt => ?_) (fun t st => ⟨st.1,((eb t).1 st).1,((ec t).1 st).1⟩) ta
    by_cases e1 : t = a
    · exact .inl (e1 ▸ (s.full a fa).door.1)
    · by_cases e2 : t = b
      · exact .inl (e2 ▸ (s.full b fb).door.1)
      · by_cases e3 : t = c
        · exact .inl (e3 ▸ (s.full c fc).door.1)
        · rcases rt with rt | rt | rt
          · exact .inr ⟨rt,ct,e1⟩
          · exact .inr ((eb t).2 ⟨rt,ct,e2⟩)
          · exact .inr ((ec t).2 ⟨rt,ct,e3⟩)
  -- ten pairs: the five groups are everything
  have d1 := sites_drop (G := G) fa
  have d2 := sites_drop (G := G) (p := fun x => Fu G C q x ∧ x ≠ a) (a := b) ⟨fb,by grind⟩
  have d3 := sites_drop (G := G) (p := fun x => (Fu G C q x ∧ x ≠ a) ∧ x ≠ b) (a := c) ⟨⟨fc,by grind⟩,by grind⟩
  have d4 := sites_drop (G := G) (p := fun x => ((Fu G C q x ∧ x ≠ a) ∧ x ≠ b) ∧ x ≠ c) (a := u)
    ⟨⟨⟨fu,by grind⟩,by grind⟩,by grind⟩
  have d5 := sites_drop (G := G) (p := fun x => (((Fu G C q x ∧ x ≠ a) ∧ x ≠ b) ∧ x ≠ c) ∧ x ≠ u) (a := v)
    ⟨⟨⟨⟨fv,by grind⟩,by grind⟩,by grind⟩,by grind⟩
  have sum := total_sort (G := G) (fun x => C x / 2) (fun x => (q x).2) G.verts
  have low : sites G (Loaded C q) + sites G (Fu G C q) ≤ pairSum G C := by
    unfold pairSum sites
    rw [sum,← total_add]
    refine total_le_total fun w _ => ?_
    show _ ≤ mass G (load C q w)
    by_cases c : Fu G C q w
    · have : mass G (load C q w) = 2 := c
      rw [if_pos (s.loaded c),if_pos c]; omega
    · rw [if_neg c]
      by_cases l : Loaded C q w
      · obtain ⟨x,p,e⟩ := l
        have : load C q w x ≤ mass G (load C q w) := by
          have h : mass G (single x (load C q w x)) ≤ mass G (load C q w) := total_le_total fun y _ => by
            by_cases e : y = x
            · subst e; simp only [single,if_true]; omega
            · simp only [single,if_neg e]; omega
          rw [mass_single] at h; exact h
        have : load C q w x = C x / 2 := by simp only [load,if_pos e]
        rw [if_pos (show Loaded C q w from ⟨x,p,e⟩)]; omega
      · rw [if_neg l]; omega
  have cnt := s.many hk
  have hl : sites G (Fu G C q) ≤ sites G (Loaded C q) := sites_mono fun y f => s.loaded f
  have onlyFull : ∀ y, Loaded C q y → Fu G C q y := sites_full (G := G) (fun y f => s.loaded f) (by omega)
  have big : 5 ≤ sites G (Fu G C q) := by omega
  -- every group touches every spare site
  have full : ∀ {i y}, Fu G C q i → Sp r C q y → Tt G C hb i y := by
    intro i y fi hy
    -- no group is double
    have nd : ∀ j, Fu G C q j → ¬ ∃ y, Dd G C hb j y := by
      have nda : ∀ x x', Fu G C q x → Fu G C q x' → x ≠ x' → (∀ y, Tt G C hb x y → Tt G C hb x' y) →
          ¬ ∃ y, Dd G C hb x y := fun x x' fx fx' ne h ⟨y,d⟩ =>
        np fx fx' ne (s.wi2 fx fx' (s.at_double fx fx' ne d (h y d.1).1))
      intro j fj
      have : j = a ∨ j = b ∨ j = c ∨ j = u ∨ j = v := by
        apply Classical.byContradiction
        intro no
        have := sites_drop (G := G) (p := fun x => ((((Fu G C q x ∧ x ≠ a) ∧ x ≠ b) ∧ x ≠ c) ∧ x ≠ u) ∧ x ≠ v)
          (a := j) (by grind)
        omega
      rcases this with e | e | e | e | e <;> rw [e]
      · exact nda a b fa fb (by grind) fun y => (eb y).1
      · exact nda b a fb fa (by grind) fun y => (eb y).2
      · exact nda c a fc fa (by grind) fun y => (ec y).2
      · exact nda u a fu fa (by grind) fun y => (eu y).2
      · exact nda v a fv fa (by grind) fun y => (ev y).2
    have l := s.law_one fi (self fi) (nd i fi) hk
    exact sites_full (G := G) (p := Tt G C hb i) (q := Sp r C q) (fun y t => sp fi t) (by omega) y hy
  have rim := fun {i y} (f : Fu G C q i) (h : Sp r C q y) => (full f h).1
  -- four more groups
  have others : ∀ j, ∃ p1 p2 p3 p4, (Fu G C q p1 ∧ Fu G C q p2 ∧ Fu G C q p3 ∧ Fu G C q p4) ∧
      (p1 ≠ j ∧ p2 ≠ j ∧ p3 ≠ j ∧ p4 ≠ j) ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 := by
    intro j
    have x0 : 4 ≤ sites G (fun x => Fu G C q x ∧ x ≠ j) := by
      by_cases h : Fu G C q j
      · have := sites_drop (G := G) h; omega
      · have : sites G (Fu G C q) ≤ sites G (fun x => Fu G C q x ∧ x ≠ j) :=
          sites_mono fun x f => ⟨f,fun e => h (e ▸ f)⟩
        omega
    obtain ⟨p1,h1⟩ := sites_some (G := G) (p := fun x => Fu G C q x ∧ x ≠ j) (by omega)
    have x1 := sites_drop (G := G) (p := fun x => Fu G C q x ∧ x ≠ j) h1
    obtain ⟨p2,h2⟩ := sites_some (G := G) (p := fun x => (Fu G C q x ∧ x ≠ j) ∧ x ≠ p1) (by omega)
    have x2 := sites_drop (G := G) (p := fun x => (Fu G C q x ∧ x ≠ j) ∧ x ≠ p1) h2
    obtain ⟨p3,h3⟩ := sites_some (G := G) (p := fun x => ((Fu G C q x ∧ x ≠ j) ∧ x ≠ p1) ∧ x ≠ p2) (by omega)
    have x3 := sites_drop (G := G) (p := fun x => ((Fu G C q x ∧ x ≠ j) ∧ x ≠ p1) ∧ x ≠ p2) h3
    obtain ⟨p4,h4⟩ := sites_some (G := G)
      (p := fun x => (((Fu G C q x ∧ x ≠ j) ∧ x ≠ p1) ∧ x ≠ p2) ∧ x ≠ p3) (by omega)
    exact ⟨p1,p2,p3,p4,⟨h1.1,h2.1.1,h3.1.1.1,h4.1.1.1.1⟩,⟨h1.2,h2.1.2,h3.1.1.2,h4.1.1.1.2⟩,h2.2.symm,
      h3.1.2.symm,h4.1.1.2.symm,h3.2.symm,h4.1.2.symm,h4.2.symm⟩
  -- two groups put two pebbles on a spare site
  have pairAt : ∀ {i j y}, Fu G C q i → Fu G C q j → i ≠ j → Sp r C q y →
      Gives G C (fun v => Comp G C (hb i) v ∨ Comp G C (hb j) v) (single y 2) := fun {i j y} fi fj ne hy =>
    (((s.host fi).send s.odd (rim fi hy)).add ((s.host fj).send s.odd (rim fj hy)) (s.apart fi fj ne)).mono
      (fun _ h => h) fun v => by simp only [addBoard,single]; split <;> omega
  -- a win off three groups is one too many
  have off3 : ∀ {p1 p2 : V} {P : V → Prop} {y}, Sp r C q y → Fu G C q p1 → Fu G C q p2 → p1 ≠ p2 →
      Gives G C (fun v => (Comp G C (hb p1) v ∨ Comp G C (hb p2) v) ∨ P v) (single r 1) →
      (∀ i, Fu G C q i → ∀ v, P v → ¬ Comp G C (hb i) v) → False := by
    intro p1 p2 P y hy f1 f2 ne w out
    obtain ⟨m1,h1⟩ := sites_some (G := G) (p := fun x => (Fu G C q x ∧ x ≠ p1) ∧ x ≠ p2) (by
      have := sites_drop (G := G) f1
      have := sites_drop (G := G) (p := fun x => Fu G C q x ∧ x ≠ p1) (a := p2) ⟨f2,ne.symm⟩
      omega)
    have y1 := sites_drop (G := G) f1
    have y2 := sites_drop (G := G) (p := fun x => Fu G C q x ∧ x ≠ p1) (a := p2) ⟨f2,ne.symm⟩
    have y3 := sites_drop (G := G) (p := fun x => (Fu G C q x ∧ x ≠ p1) ∧ x ≠ p2) h1
    obtain ⟨m2,h2⟩ := sites_some (G := G) (p := fun x => ((Fu G C q x ∧ x ≠ p1) ∧ x ≠ p2) ∧ x ≠ m1) (by omega)
    have y4 := sites_drop (G := G) (p := fun x => ((Fu G C q x ∧ x ≠ p1) ∧ x ≠ p2) ∧ x ≠ m1) h2
    obtain ⟨m3,h3⟩ := sites_some (G := G)
      (p := fun x => (((Fu G C q x ∧ x ≠ p1) ∧ x ≠ p2) ∧ x ≠ m1) ∧ x ≠ m2) (by omega)
    have g1 := h1.1.1; have g2 := h2.1.1.1; have g3 := h3.1.1.1.1
    refine s.no w (s.at_three g1 g2 g3 (by grind) (by grind) (by grind) (rim g1 hy) (rim g2 hy) (rim g3 hy)) ?_
    rintro v ((h | h) | h) ((h' | h') | h')
    · exact s.apart f1 g1 (by grind) v h h'
    · exact s.apart f1 g2 (by grind) v h h'
    · exact s.apart f1 g3 (by grind) v h h'
    · exact s.apart f2 g1 (by grind) v h h'
    · exact s.apart f2 g2 (by grind) v h h'
    · exact s.apart f2 g3 (by grind) v h h'
    · exact out _ g1 v h h'
    · exact out _ g2 v h h'
    · exact out _ g3 v h h'
  -- two pebbles on spare sites from one group are one too many
  have noTwo : ∀ {j y y'}, Fu G C q j → Sp r C q y → Sp r C q y' →
      Gives G C (Comp G C (hb j)) (addBoard (single y 1) (single y' 1)) → False := by
    intro j y y' fj hy hy' g
    obtain ⟨p1,p2,p3,p4,⟨f1,f2,f3,f4⟩,⟨n1,n2,n3,n4⟩,n12,n13,n14,n23,n24,n34⟩ := others j
    obtain ⟨A2,F2⟩ := (s.host f2).ex
    obtain ⟨A4,F4⟩ := (s.host f4).ex
    obtain ⟨t2,c2,e2⟩ := rim f2 hy
    obtain ⟨t4,c4,e4⟩ := rim f4 hy'
    obtain ⟨W2,i2,w2⟩ := Seven.home s.odd F2 c2
    obtain ⟨W4,i4,w4⟩ := Seven.home s.odd F4 c4
    have g1 := (s.host f1).send s.odd (rim f1 hy)
    have g3 := (s.host f3).send s.odd (rim f3 hy')
    have g2 : Gives G C (Comp G C (hb p2)) W2 := ⟨W2,W2,i2.le,i2.on,.refl _,fun _ => Nat.le_refl _⟩
    have g4 : Gives G C (Comp G C (hb p4)) W4 := ⟨W4,W4,i4.le,i4.on,.refl _,fun _ => Nat.le_refl _⟩
    have all := (g.add ((g1.add g2 (s.apart f1 f2 n12)).add (g3.add g4 (s.apart f3 f4 n34)) (by
      rintro v (h | h) (h' | h')
      · exact s.apart f1 f3 n13 v h h'
      · exact s.apart f1 f4 n14 v h h'
      · exact s.apart f2 f3 n23 v h h'
      · exact s.apart f2 f4 n24 v h h')) (by
      rintro v h ((h' | h') | (h' | h'))
      · exact s.apart fj f1 n1.symm v h h'
      · exact s.apart fj f2 n2.symm v h h'
      · exact s.apart fj f3 n3.symm v h h'
      · exact s.apart fj f4 n4.symm v h h'))
    refine s.fail (Gives.out (all.deliver (dmono (fun v => ?_) (delivers_plus (i := 1) (j := 1)
      (w2 _ (move_one (k := 1) (G.symm e2) (delivers_plus (i := 1) (j := 1) (lone y 1) (lone y 1))))
      (w4 _ (move_one (k := 1) (G.symm e4) (delivers_plus (i := 1) (j := 1) (lone y' 1) (lone y' 1))))))))
    simp only [addBoard]; omega
  -- a group with a pebble on its door and one on a spare site, and a second pebble for the door
  have finish : ∀ {j y y1 : V} {Q : V → Prop} {T : Board V}, Fu G C q j → Sp r C q y → Sp r C q y1 →
      Gives G C Q T → (∀ i, Fu G C q i → i ≠ j → ∀ v, Q v → Comp G C (hb i) v → False) →
      (∃ T' : Board V, (∀ w, T w = T' w + single y1 1 w) ∧ Delivers G (addBoard T' (single y 2)) j 2) → False := by
    intro j y y1 Q T fj hy hy1 g out ⟨T',eT,win⟩
    obtain ⟨p1,p2,p3,p4,⟨f1,f2,f3,f4⟩,⟨n1,n2,n3,n4⟩,n12,n13,n14,n23,n24,n34⟩ := others j
    obtain ⟨A4,F4⟩ := (s.host f4).ex
    obtain ⟨t4,c4,e4⟩ := rim f4 hy1
    obtain ⟨W4,i4,w4⟩ := Seven.home s.odd F4 c4
    have g3 := (s.host f3).send s.odd (rim f3 hy1)
    have g4 : Gives G C (Comp G C (hb p4)) W4 := ⟨W4,W4,i4.le,i4.on,.refl _,fun _ => Nat.le_refl _⟩
    have all := (g.add ((pairAt f1 f2 n12 hy).add (g3.add g4 (s.apart f3 f4 n34)) (by
      rintro v (h | h) (h' | h')
      · exact s.apart f1 f3 n13 v h h'
      · exact s.apart f1 f4 n14 v h h'
      · exact s.apart f2 f3 n23 v h h'
      · exact s.apart f2 f4 n24 v h h')) (by
      rintro v h ((h' | h') | (h' | h'))
      · exact out _ f1 n1 v h h'
      · exact out _ f2 n2 v h h'
      · exact out _ f3 n3 v h h'
      · exact out _ f4 n4 v h h'))
    refine s.fail (Gives.out (all.deliver (dmono (fun v => ?_) (delivers_plus (i := 1) (j := 1)
      (near_two (s.full j fj).door.1 win)
      (w4 _ (move_one (k := 1) (G.symm e4) (delivers_plus (i := 1) (j := 1) (lone y1 1) (lone y1 1))))))))
    have := eT v
    simp only [addBoard]; omega
  -- the fork of a group ends on a spare site
  have forks : ∀ {j}, Fu G C q j → ∃ P : V → Prop, (∀ v, P v → Comp G C (hb j) v) ∧ ∃ a y1, P a ∧ G.adj a y1 ∧
      Sp r C q y1 ∧ (∀ a t t', P a → G.adj a t → G.adj (hb j) t' →
        Gives G C (Comp G C (hb j)) (addBoard (single t 1) (single t' 1))) ∧
      ∀ a t t' u, P a → G.adj a t → G.adj (hb j) t' → 1 ≤ C u → ¬ P u → u ≠ hb j →
        Gives G C (fun v => Comp G C (hb j) v ∨ v = u)
          (addBoard (addBoard (single t 1) (single t' 1)) (single u 1)) := by
    intro j fj
    obtain ⟨P,PK,⟨a,y,pa,e,cy⟩,f1,f2⟩ := s.fork conn fj
    have ry : Rim G C (hb j) y := ⟨a,PK a pa,e⟩
    have yj : y ≠ j := by
      intro h
      subst h
      exact self fj ((f1 a y y pa e (s.full y fj).hw).two_at (t := y) (by simp [addBoard,single])
        (s.full y fj).door.1)
    exact ⟨P,PK,a,y,pa,e,sp fj ⟨ry,cy,yj⟩,f1,f2⟩
  -- distance one
  have dist1 : ∀ {y}, Sp r C q y → ¬ G.adj y r := fun {y} hy e =>
    np fa fb (by grind) (s.wi2 fa fb (s.same_door fa fb (by grind) (rim fa hy) (rim fb hy) e))
  have empties : ∀ {y}, C y = 0 → y ≠ r → Sp r C q y ∨ Fu G C q y := fun {y} h ne => by
    by_cases l : Loaded C q y
    · exact .inr (onlyFull y l)
    · exact .inl ⟨⟨h,ne⟩,l⟩
  have outer : ∀ {w}, G.adj w r → 1 ≤ C w → ∀ i, Fu G C q i → ¬ Comp G C (hb i) w := fun e _ i fi h =>
    s.root_off fi (self fi) ⟨_,h,e⟩
  -- distance two
  have dist2 : ∀ {y w}, Sp r C q y → G.adj y w → G.adj w r → False := by
    intro y w hy e e'
    have wr : w ≠ r := fun h => G.irrefl _ (h ▸ e')
    by_cases cw : C w = 0
    · rcases empties cw wr with h | fj
      · exact dist1 h e'
      · obtain ⟨P,PK,a,y1,pa,ea,hy1,f1,_⟩ := forks fj
        have g := f1 a y1 w pa ea (s.full w fj).hw
        have win : Delivers G (addBoard (single w 1) (single y 2)) w 2 :=
          delivers_plus (i := 1) (j := 1) (lone w 1) (move_one (k := 1) e (lone y 2))
        exact finish fj hy hy1 g (fun i fi ne v a b => s.apart fj fi ne.symm v a b)
          ⟨single w 1,fun v => by simp only [addBoard]; omega,win⟩
    · have g := (pairAt fa fb (by grind) hy).add (Q := fun v => v = w) (T' := single w 1)
        ⟨_,_,fun v => by
          by_cases h : v = w
          · subst h; simp only [single,if_true]; omega
          · simp only [single,if_neg h]; omega,fun v h => by
          by_cases h' : v = w
          · exact h'
          · simp only [single,if_neg h'] at h; omega,.refl _,fun _ => Nat.le_refl _⟩
        (fun v h h' => by
          subst h'
          exact h.elim (outer e' (by omega) _ fa) (outer e' (by omega) _ fb))
      refine off3 hy fa fb (by grind) (g.deliver (near_two e'
        (delivers_plus (i := 1) (j := 1) (move_one (k := 1) e (lone y 2)) (lone w 1)))) ?_
      intro i fi v h; subst h; exact outer e' (by omega) i fi
  -- distance three
  have dist3 : ∀ {y w x}, Sp r C q y → G.adj y w → G.adj w x → G.adj x r → False := by
    intro y w x hy e e' e''
    have wr : w ≠ r := fun h => dist1 hy (h ▸ e)
    have xr : x ≠ r := fun h => G.irrefl _ (h ▸ e'')
    have wx : w ≠ x := fun h => G.irrefl _ (h ▸ e')
    by_cases cw : C w = 0
    · rcases empties cw wr with h | fj
      · exact dist2 h e' e''
      · exact dist2 hy e (s.full w fj).door.1
    · by_cases cx : C x = 0
      · rcases empties cx xr with h | fj
        · exact dist1 h e''
        · obtain ⟨P,PK,a,y1,pa,ea,hy1,f1,f2⟩ := forks fj
          have F := s.full x fj
          by_cases h1 : w = hb x
          · exact noTwo fj hy1 hy (f1 a y1 y pa ea (G.symm (h1 ▸ e)))
          · by_cases h2 : P w
            · exact self fj ((f1 w x x h2 e' F.hw).two_at (t := x) (by simp [addBoard,single]) F.door.1)
            · have g := f2 a y1 x w pa ea F.hw (by omega) h2 h1
              have win : Delivers G (addBoard (addBoard (single x 1) (single w 1)) (single y 2)) x 2 := by
                refine dmono (fun v => ?_) (delivers_plus (i := 1) (j := 1) (lone x 1) (move_one (k := 1) e'
                  (delivers_plus (i := 1) (j := 1) (lone w 1) (move_one (k := 1) e (lone y 2)))))
                simp only [addBoard]; omega
              refine finish fj hy hy1 g (fun i fi ne v h h' => ?_)
                ⟨_,fun v => by simp only [addBoard]; omega,win⟩
              rcases h with h | h
              · exact s.apart fj fi ne.symm v h h'
              · subst h
                exact s.no_arc small hk seven fi fj ⟨⟨v,h',e'⟩,cx,ne.symm⟩
      · have ow : ∀ i, Fu G C q i → ¬ Comp G C (hb i) w := fun i fi h =>
          outer e'' (by omega) i fi (h.trans (.step h.right e' (.refl (by omega))))
        have ox := outer e'' (by omega : 1 ≤ C x)
        have g := (pairAt fa fb (by grind) hy).add (Q := fun v => v = w ∨ v = x)
          (T' := addBoard (single w 1) (single x 1))
          ⟨_,_,fun v => by
            by_cases h : v = w
            · subst h; simp only [addBoard,single,if_true,if_neg wx]; omega
            · by_cases h' : v = x
              · subst h'; simp only [addBoard,single,if_true,if_neg h]; omega
              · simp only [addBoard,single,if_neg h,if_neg h']; omega,fun v h => by
            by_cases h' : v = w
            · exact .inl h'
            · by_cases h'' : v = x
              · exact .inr h''
              · simp only [addBoard,single,if_neg h',if_neg h''] at h; omega,.refl _,fun _ => Nat.le_refl _⟩
          (fun v h h' => by
            rcases h' with h' | h' <;> subst h'
            · exact h.elim (ow _ fa) (ow _ fb)
            · exact h.elim (ox _ fa) (ox _ fb))
        refine off3 hy fa fb (by grind) (g.deliver ?_) ?_
        · refine dmono (fun v => ?_) (near_two e'' (delivers_plus (i := 1) (j := 1) (move_one (k := 1) e'
            (delivers_plus (i := 1) (j := 1) (move_one (k := 1) e (lone y 2)) (lone w 1))) (lone x 1)))
          simp only [addBoard]; omega
        · intro i fi v h
          rcases h with h | h <;> subst h
          · exact ow i fi
          · exact ox i fi
  -- a path from a spare site to the root
  have hz := sp fa ta
  obtain ⟨n,n3,w⟩ := d z
  cases w with
  | refl => exact hz.1.2 rfl
  | step e w =>
    cases w with
    | refl => exact dist1 hz e
    | step e' w =>
      cases w with
      | refl => exact dist2 hz e e'
      | step e'' w =>
        cases w with
        | refl => exact dist3 hz e e' e''
        | step _ _ => omega
end Stage
end Seven
#print axioms Seven.Stage.none
