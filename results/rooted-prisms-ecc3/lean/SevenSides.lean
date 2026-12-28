import SevenTwoLeft

/-! # Two centres: the sides, with weights
    Pairs may be stacks, bare or even piles; a pile of `B x` pebbles weighs `B x / 2`. The six pairs weigh six.
    `Heavy e`: four donor pebbles from pairs next to `e` (or on `e`) bring two pebbles to `e`.
    `heavy_or`: `e` is heavy, unless there is one centre only or `f` carries a pile.
    `Cost8.heavy_near`, `Cost8.heavy_door`: a heavy centre is not next to the root, and its doors are even.
    `close_one`: one of the two centres is within two steps of the root.
    `far_two`: if `e` is and `f` is not, then `e` is heavy and the pairs that are not next to `e` weigh at most two. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.Prism PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {A B : Board V}

/-- Two pebbles reach `e` for four, from pairs next to `e` or on `e`. -/
def Heavy (G : Graph V) (B : Board V) (e : V) : Prop :=
  ∃ W, leBoard W B ∧ mass G W ≤ 4 ∧ Delivers G W e 2 ∧ ∀ v, 0 < W v → 2 ≤ B v ∧ (G.adj v e ∨ v = e)

theorem Heavy.big {x e : V} (h : 4 ≤ B x) (a : G.adj x e) : Heavy G B e :=
  ⟨single x 4,fun v => by unfold single; split <;> simp_all,by rw [mass_single]; omega,pass_two a (lone x 4),
    fun v q => by unfold single at q; split at q <;> simp_all; omega⟩

theorem Heavy.pile {e : V} (h : 2 ≤ B e) : Heavy G B e :=
  ⟨single e 2,fun v => by unfold single; split <;> simp_all,by rw [mass_single]; omega,lone e 2,
    fun v q => by unfold single at q; split at q <;> simp_all⟩

theorem Heavy.pair {x y e : V} (n : x ≠ y) (hx : 2 ≤ B x) (hy : 2 ≤ B y) (a : G.adj x e) (b : G.adj y e) : Heavy G B e :=
  ⟨addBoard (single x 2) (single y 2),fun v => by simp only [addBoard,single]; grind,by simp only [mass_add,mass_single]; omega,
    plus_two (pass_one a (lone x 2)) (pass_one b (lone y 2)),fun v q => by simp only [addBoard,single] at q; grind⟩

/-- Only one light pair next to `e`. -/
theorem light_of {e a : V} (no : ¬ Heavy G B e) (pa : 2 ≤ B a) (ae : G.adj a e) :
    B e ≤ 1 ∧ B a ≤ 3 ∧ ∀ x, 2 ≤ B x → G.adj x e → x = a := by
  refine ⟨?_,?_,fun x h q => ?_⟩
  · apply Classical.byContradiction; intro k; exact no (.pile (by omega))
  · apply Classical.byContradiction; intro k; exact no (.big (by omega) ae)
  · apply Classical.byContradiction; intro k; exact no (.pair k h pa q ae)

theorem SixLoss.heavy_or {c : Connected G} (L : SixLoss G c r A B) {e f : V} (C : TwoCentres G r B e f)
    (none : ¬ ∃ e x0, OneCentre G r B e x0) : Heavy G B e ∨ 2 ≤ B f := by
  apply Classical.byContradiction; intro no
  obtain ⟨a,pa,ae⟩ := C.one
  obtain ⟨be,ba,only⟩ := light_of (fun h => no (.inl h)) pa ae
  have bf : ¬ 2 ≤ B f := fun h => no (.inr h)
  refine none ⟨f,a,C.fr,C.ef,⟨pa,ba⟩,⟨e,C.ne,C.er,pa,C.ee,.inr ae⟩,fun x n h => ⟨?_,?_⟩,fun x w n h q o => ?_⟩
  · apply Classical.byContradiction; intro o
    rcases C.pile x h (by omega) with k | k <;> rw [k] at h <;> omega
  · obtain ⟨y,q,ey⟩ := fill_needed L.s.up L.s.bad L.s.size h
    rcases C.only x y h q ey with k | k
    · exact (n (only x h (k ▸ q))).elim
    · exact k ▸ q
  · exact (C.only x w h q o).resolve_left fun k => n (only x h (k ▸ q))

theorem Cost8.heavy_near (co : Cost8 G r B) {e : V} (h : Heavy G B e) : ¬ G.adj e r := fun er => by
  obtain ⟨W,le,m,d,_⟩ := h
  exact co.two le er d (by omega)

theorem Cost8.heavy_door (co : Cost8 G r B) {e w : V} (h : Heavy G B e) (ew : G.adj e w) (wr : G.adj w r) : B w % 2 = 0 := by
  obtain ⟨W,le,m,d,s⟩ := h
  apply Classical.byContradiction; intro o
  refine co.two (W:=addBoard W (single w 1)) (fun v => ?_) wr (plus_two (pass_one ew d) (lone w 1)) (by rw [mass_add,mass_single]; omega)
  have z := le v
  have : v = w → W v = 0 := fun q => Nat.eq_zero_of_not_pos fun k => co.off (s v k).1 (q ▸ wr)
  simp only [addBoard,single]; grind

/-- A heavy centre does not share its door with a pair that is not next to it. -/
theorem Cost8.heavy_single (co : Cost8 G r B) {e x d : V} (h : Heavy G B e) (px : 2 ≤ B x) (xe : ¬ G.adj x e) (ne : x ≠ e)
    (ed : G.adj e d) (nd : ∀ v, 2 ≤ B v → ¬ G.adj v d) (k : Door1 G r B x d) : False := by
  obtain ⟨W,le,m,q,s⟩ := h
  obtain ⟨dr,k⟩ := k
  rcases k with a | ⟨y,oy,a,b⟩
  · exact nd x px a
  · have xy := adj_ne a
    have wx : W x = 0 := Nat.eq_zero_of_not_pos fun k => (s x k).2.elim xe ne
    have wy : W y = 0 := Nat.eq_zero_of_not_pos fun k => nd y (s y k).1 b
    refine co.two (W:=addBoard W (addBoard (single x 2) (single y 1))) (fun v => ?_) dr
      (plus_two (pass_one ed q) (pass_one b (plus_two (pass_one a (lone x 2)) (lone y 1))))
      (by simp only [mass_add,mass_single]; omega)
    have z := le v
    simp only [addBoard,single]; grind

/-- A pair, not next to a centre within two steps of the root, reaches a door. -/
theorem SixLoss.reach_door {c : Connected G} (L : SixLoss G c r A B) (d : Within G r) {e f x : V} (C : TwoCentres G r B e f)
    (px : 2 ≤ B x) (he : G.adj x e → ¬ Close G r e) (hf : G.adj x f → ¬ Close G r f) : ∃ w, Door1 G r B x w := by
  have br := L.s.br
  rcases Within.cases d x with q | q | ⟨w,a,b⟩ | ⟨y,w,a,b,k⟩
  · rw [q,br] at px; omega
  · exact (L.cost.off px q).elim
  · exact ⟨w,b,.inl a⟩
  · by_cases o : B y % 2 = 1
    · exact ⟨w,k,.inr ⟨y,o,a,b⟩⟩
    · rcases C.only x y px a (by omega) with q | q
      · rw [q] at a b; exact (he a (.inr ⟨w,b,k⟩)).elim
      · rw [q] at a b; exact (hf a (.inr ⟨w,b,k⟩)).elim

/-- The even sites besides the root and the centres. -/
theorem SixLoss.two_more {c : Connected G} (L : SixLoss G c r A B) {e f : V} (C : TwoCentres G r B e f) :
    sites G (fun w => ((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) = 2 := by
  have five : sites G (fun v => B v % 2 = 0) = 5 := (sites_evens (G:=G) B).trans L.five
  have k1 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0) (a:=r) (by rw [L.s.br])
  have k2 := sites_drop (G:=G) (p:=fun v => B v % 2 = 0 ∧ v ≠ r) (a:=e) ⟨C.ee,C.er⟩
  have k3 := sites_drop (G:=G) (p:=fun v => (B v % 2 = 0 ∧ v ≠ r) ∧ v ≠ e) (a:=f) ⟨⟨C.ef,C.fr⟩,C.ne.symm⟩
  omega

open Classical in
theorem weight_all (B : Board V) : total G.verts (fun x => if 2 ≤ B x then B x / 2 else 0) = pairSum G B :=
  total_congr fun x _ => by by_cases h : 2 ≤ B x <;> simp [h]; omega

/-- **One centre is within two steps of the root.** Pairs of any kind. -/
theorem SixLoss.close_one {c : Connected G} (L : SixLoss G c r A B) (d : Within G r) {e f : V} (C : TwoCentres G r B e f) :
    Close G r e ∨ Close G r f := by
  classical
  apply Classical.byContradiction; intro no
  have ce : ¬ Close G r e := fun h => no (.inl h)
  have cf : ¬ Close G r f := fun h => no (.inr h)
  have few := L.cost.doors_weight (T:=fun x => 2 ≤ B x) (D:=fun w => ((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) fun x px => by
    obtain ⟨w,h⟩ := L.reach_door d C px (fun _ => ce) (fun _ => cf)
    exact ⟨px,w,⟨⟨⟨L.cost.door_even px h,adj_ne h.1⟩,fun q => ce (.inl (q ▸ h.1))⟩,fun q => cf (.inl (q ▸ h.1))⟩,h⟩
  rw [L.two_more C] at few
  have w := (weight_all (G:=G) B).trans L.six
  have : total G.verts (fun x => if 2 ≤ B x then B x / 2 else 0) ≤ 2 * 2 :=
    Nat.le_trans (Nat.le_of_eq (total_congr fun x _ => by by_cases h : 2 ≤ B x <;> simp [h])) few
  omega

open Classical in
/-- **One centre near, one far.** The near centre is heavy, and all pairs but two units are next to it. -/
theorem SixLoss.far_two {c : Connected G} (L : SixLoss G c r A B) (d : Within G r) {e f : V} (C : TwoCentres G r B e f)
    (ce : Close G r e) (cf : ¬ Close G r f) :
    Heavy G B e ∧ total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) ≤ 2 := by
  have co := L.cost
  obtain ⟨a,pa,ae⟩ := C.one
  have door : ∀ x, 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e → ∃ w, (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ Door1 G r B x w := fun x h => by
    obtain ⟨w,k⟩ := L.reach_door d C h.1 (fun q => (h.2.1 q).elim) (fun _ => cf)
    refine ⟨w,⟨⟨⟨co.door_even h.1 k,adj_ne k.1⟩,fun q => ?_⟩,fun q => cf (.inl (q ▸ k.1))⟩,k⟩
    exact co.door_direct (fun j : a = x => h.2.1 (j ▸ ae)) pa h.1 ae (q ▸ k.1) (q ▸ k)
  have rest : ∀ {D : V → Prop}, (∀ x, 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e → ∃ w, D w ∧ Door1 G r B x w) →
      total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) ≤ 2 * sites G D := fun h =>
    Nat.le_trans (Nat.le_of_eq (total_congr fun x _ => by by_cases h : 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e <;> simp [h]))
      (co.doors_weight (T:=fun x => 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e) fun x k => ⟨k.1,h x k⟩)
  have heavy : Heavy G B e := by
    apply Classical.byContradiction; intro no
    obtain ⟨be,ba,only⟩ := light_of no pa ae
    have four := rest door
    rw [L.two_more C] at four
    have all := pair_rest (G:=G) a B
    have same : total G.verts (fun x => if 2 ≤ B x ∧ x ≠ a then B x / 2 else 0) =
        total G.verts (fun x => if 2 ≤ B x ∧ ¬ G.adj x e ∧ x ≠ e then B x / 2 else 0) := total_congr fun x _ => by
      by_cases h : 2 ≤ B x
      · by_cases q : x = a
        · subst q; simp [ae]
        · have n1 : ¬ G.adj x e := fun k => q (only x h k)
          have n2 : x ≠ e := fun k => by rw [k] at h; omega
          simp [h,q,n1,n2]
      · simp [h]
    have := L.six
    omega
  refine ⟨heavy,?_⟩
  obtain ⟨g,eg,gr⟩ := ce.resolve_left (co.heavy_near heavy)
  have og := co.heavy_door heavy eg gr
  have gf : g ≠ f := fun q => cf (.inl (q ▸ gr))
  have ge : g ≠ e := (adj_ne eg).symm
  have nd : ∀ v, 2 ≤ B v → ¬ G.adj v g := fun v h q => (C.only v g h q og).elim ge gf
  have two' := rest (D:=fun w => (((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) ∧ w ≠ g) fun x h => by
    obtain ⟨w,q,k⟩ := door x h
    exact ⟨w,⟨q,fun j => co.heavy_single heavy h.1 h.2.1 h.2.2 eg nd (j ▸ k)⟩,k⟩
  have k4 := sites_drop (G:=G) (p:=fun w => ((B w % 2 = 0 ∧ w ≠ r) ∧ w ≠ e) ∧ w ≠ f) (a:=g) ⟨⟨⟨og,adj_ne gr⟩,ge⟩,gf⟩
  rw [L.two_more C] at k4
  omega
end Seven
#print axioms Seven.SixLoss.heavy_or
#print axioms Seven.SixLoss.close_one
#print axioms Seven.SixLoss.far_two
