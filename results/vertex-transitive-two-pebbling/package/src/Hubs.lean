import Root
/- Hub trees. Sort the vertices other than the root into cells arranged as a rooted tree of depth
   at most k+1. If every cell has 2^k numbered hubs, each adjacent to all vertices of its child
   cells, then price at the root is at most the order and two-pebbling holds there.
   No symmetry. Consequence: every connected graph, once thickened enough, is closed. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain Root
namespace Hubs
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V X : Type} [DecidableEq V] {H : Graph V}

open Classical in
/-- Number of vertices in a set. -/
noncomputable def count (H : Graph V) (S : V → Prop) : Nat := total H.verts fun v => if S v then 1 else 0

theorem count_or {P Q : V → Prop} (d : ∀ v, P v → Q v → False) :
    count H (fun v => P v ∨ Q v) = count H P + count H Q := by
  unfold count; rw [← total_add]
  apply total_congr; intro v _
  by_cases p : P v
  · have q : ¬ Q v := fun q => d v p q
    simp [p, q]
  · by_cases q : Q v <;> simp [p, q]

theorem count_one (r : V) : count H (fun v => v = r) = 1 := by
  unfold count
  refine Eq.trans (total_congr fun v _ => ?_) (total_ite_eq H.nodup (H.complete r) 1)
  by_cases i : v = r <;> simp [i]

theorem count_all : count H (fun _ => True) = H.order := by
  unfold count; simp only [ite_true]; exact Seven.total_one

/-- Ready at a cost of at most one per vertex. -/
def Tight (H : Graph V) (S : V → Prop) (r : V) : Prop := ∃ f, f ≤ count H S ∧ Ready H S r f

theorem Tight.congr {S S' : V → Prop} {r : V} (h : Tight H S r) (e : ∀ v, S v ↔ S' v) : Tight H S' r := by
  have : S = S' := funext fun v => propext (e v)
  rwa [← this]

/-- Attach a list of disjoint pieces, each rooted at a neighbour of the root. -/
theorem attach {P : V → Prop} {r : V} (p : Tight H P r) (Q : V → V → Prop)
    (off : ∀ q v, P v → Q q v → False) (sep : ∀ q q' v, Q q v → Q q' v → q = q')
    (link : ∀ q v, Q q v → ∃ w, P w ∧ H.adj v w)
    (ok : ∀ q, (∀ v, ¬ Q q v) ∨ (H.adj q r ∧ Tight H (Q q) q)) :
    ∀ l : List V, l.Nodup → Tight H (fun v => P v ∨ ∃ q, q ∈ l ∧ Q q v) r := by
  intro l
  induction l with
  | nil => intro _; exact p.congr fun v => by simp
  | cons q l ih =>
    intro n
    have ⟨nq, nl⟩ := List.nodup_cons.mp n
    have old := ih nl
    rcases ok q with e | ⟨a, t⟩
    · refine old.congr fun v => ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | ⟨u, m, h⟩
        · exact .inl h
        · exact .inr ⟨u, List.mem_cons_of_mem _ m, h⟩
      · rcases h with h | ⟨u, m, h⟩
        · exact .inl h
        · rcases List.mem_cons.mp m with i | m
          · subst i; exact absurd h (e v)
          · exact .inr ⟨u, m, h⟩
    · obtain ⟨f, fl, F⟩ := old
      obtain ⟨g, gl, G⟩ := t
      have J := Root.join F G a fun v h => by
        obtain ⟨w, pw, aw⟩ := link q v h; exact ⟨w, .inl pw, aw⟩
      have c := count_or (H := H) (P := fun v => P v ∨ ∃ u, u ∈ l ∧ Q u v) (Q := Q q) fun v h h' => by
        rcases h with h | ⟨u, m, h⟩
        · exact off q v h h'
        · exact nq (sep q u v h' h ▸ m)
      refine Tight.congr ⟨f + g, by rw [c]; omega, J⟩ fun v => ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with (h | ⟨u, m, h⟩) | h
        · exact .inl h
        · exact .inr ⟨u, List.mem_cons_of_mem _ m, h⟩
        · exact .inr ⟨q, List.mem_cons_self, h⟩
      · rcases h with h | ⟨u, m, h⟩
        · exact .inl (.inl h)
        · rcases List.mem_cons.mp m with i | m
          · subst i; exact .inr h
          · exact .inl (.inr ⟨u, m, h⟩)

/-- Hubs numbered `a, …, a + 2^k - 1` serve the part `S`, whose cells lie at levels `l+1, …, l+k+1`. -/
structure Fed (H : Graph V) (cell : V → X) (par : X → X) (lev : X → Nat) (hub : X → Nat → V) (idx : V → Nat)
    (S : V → Prop) (r : V) (l a k : Nat) : Prop where
  root : S r
  low : ∀ v, S v → v ≠ r → l < lev (cell v)
  high : ∀ v, S v → v ≠ r → lev (cell v) ≤ l + k + 1
  first : ∀ v, S v → v ≠ r → lev (cell v) = l + 1 → H.adj v r
  up : ∀ v, S v → v ≠ r → l + 2 ≤ lev (cell v) → lev (par (cell v)) + 1 = lev (cell v)
  hubs : ∀ v, S v → v ≠ r → l + 2 ≤ lev (cell v) → ∀ c, a ≤ c → c < a + 2 ^ k →
    S (hub (par (cell v)) c) ∧ hub (par (cell v)) c ≠ r ∧ cell (hub (par (cell v)) c) = par (cell v) ∧
      idx (hub (par (cell v)) c) = c ∧ H.adj v (hub (par (cell v)) c)

variable {cell : V → X} {par : X → X} {lev : X → Nat} {hub : X → Nat → V} {idx : V → Nat}

/-- The ancestor `n` steps up. -/
def anc (par : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => anc par n (par x)

theorem fed : ∀ k S r l a, Fed H cell par lev hub idx S r l a k → Tight H S r := by
  classical
  intro k
  induction k with
  | zero =>
    intro S r l a F
    have t := attach (H := H) (P := fun v => v = r) (r := r) ⟨1, by rw [count_one]; omega, Root.point r⟩
      (fun q v => v = q ∧ S q ∧ q ≠ r) (fun q v p h => h.2.2 (h.1 ▸ p)) (fun q q' v h h' => h.1.symm.trans h'.1)
      (fun q v h => ⟨r, rfl, by
        have := F.low q h.2.1 h.2.2; have := F.high q h.2.1 h.2.2
        rw [h.1]; exact F.first q h.2.1 h.2.2 (by omega)⟩)
      (fun q => by
        by_cases s : S q ∧ q ≠ r
        · have := F.low q s.1 s.2; have := F.high q s.1 s.2
          refine .inr ⟨F.first q s.1 s.2 (by omega), ?_⟩
          exact Tight.congr ⟨1, by rw [count_one]; omega, Root.point q⟩ fun v => by simp [s.1, s.2]
        · exact .inl fun v h => s h.2)
      H.verts H.nodup
    refine t.congr fun v => ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | ⟨q, _, h, s, _⟩
      · rw [h]; exact F.root
      · rw [h]; exact s
    · by_cases i : v = r
      · exact .inl i
      · exact .inr ⟨v, H.complete v, rfl, h, i⟩
  | succ k ih =>
    intro S r l a F
    have pow : 2 ^ (k+1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    let P : V → Prop := fun v => S v ∧ (v = r ∨ (idx v < a + 2 ^ k ∧ lev (cell v) ≤ l + k + 1))
    let U : V → Prop := fun v => S v ∧ v ≠ r ∧ ¬ (idx v < a + 2 ^ k ∧ lev (cell v) ≤ l + k + 1)
    let top : V → V := fun v => hub (anc par (lev (cell v) - (l+1)) (cell v)) (a + 2 ^ k)
    let Q : V → V → Prop := fun q v => (S q ∧ U q ∧ lev (cell q) = l + 1) ∧ (v = q ∨ (U v ∧ l + 2 ≤ lev (cell v) ∧ top v = q))
    -- hubs in the lower half stay with the root
    have low : ∀ v, S v → v ≠ r → l + 2 ≤ lev (cell v) → ∀ c, a ≤ c → c < a + 2 ^ k → P (hub (par (cell v)) c) := by
      intro v s n h c h1 h2
      obtain ⟨x, _, z, i, _⟩ := F.hubs v s n h c h1 (by omega)
      refine ⟨x, .inr ⟨by omega, ?_⟩⟩
      rw [z]; have := F.up v s n h; have := F.high v s n; omega
    -- hubs in the upper half go with the pieces
    have upp : ∀ v, S v → v ≠ r → l + 2 ≤ lev (cell v) → ∀ c, a + 2 ^ k ≤ c → c < a + 2 ^ (k+1) → U (hub (par (cell v)) c) := by
      intro v s n h c h1 h2
      obtain ⟨x, y, _, i, _⟩ := F.hubs v s n h c (by omega) h2
      exact ⟨x, y, fun t => by omega⟩
    have ancUp : ∀ v w, l + 2 ≤ lev (cell v) → cell w = par (cell v) → lev (par (cell v)) + 1 = lev (cell v) →
        top v = top w := by
      intro v w h e u
      show hub (anc par _ _) _ = hub (anc par _ _) _
      have : lev (cell v) - (l+1) = (lev (cell w) - (l+1)) + 1 := by rw [e]; omega
      rw [this]; show hub (anc par _ (par (cell v))) _ = _; rw [e]
    have topOk : ∀ n v, lev (cell v) = l + 2 + n → S v → v ≠ r → U (top v) ∧ lev (cell (top v)) = l + 1 := by
      intro n
      induction n with
      | zero =>
        intro v h s m
        have e : top v = hub (par (cell v)) (a + 2 ^ k) := by
          show hub (anc par _ _) _ = _
          have : lev (cell v) - (l+1) = 0 + 1 := by omega
          rw [this]; rfl
        rw [e]
        have := F.up v s m (by omega)
        obtain ⟨_, _, z, _, _⟩ := F.hubs v s m (by omega) (a + 2 ^ k) (by omega) (by omega)
        exact ⟨upp v s m (by omega) _ (by omega) (by omega), by rw [z]; omega⟩
      | succ n ihn =>
        intro v h s m
        have u := F.up v s m (by omega)
        obtain ⟨x, y, z, _, _⟩ := F.hubs v s m (by omega) (a + 2 ^ k) (by omega) (by omega)
        rw [ancUp v _ (by omega) z u]
        exact ihn _ (by rw [z]; omega) x y
    have base : Tight H P r := by
      refine ih P r l a ⟨⟨F.root, .inl rfl⟩, fun v p n => F.low v p.1 n, fun v p n => ?_, fun v p n => F.first v p.1 n,
        fun v p n => F.up v p.1 n, fun v p n h c h1 h2 => ?_⟩
      · rcases p.2 with i | i
        · exact absurd i n
        · exact i.2
      · obtain ⟨_, y, z, i, d⟩ := F.hubs v p.1 n h c h1 (by omega)
        exact ⟨low v p.1 n h c h1 h2, y, z, i, d⟩
    have t := attach base Q
      (fun q v p h => by
        have u : U v := by
          rcases h.2 with i | i
          · rw [i]; exact h.1.2.1
          · exact i.1
        rcases p.2 with i | i
        · exact u.2.1 i
        · exact u.2.2 i)
      (fun q q' v h h' => by
        rcases h.2 with i | i <;> rcases h'.2 with j | j
        · exact i.symm.trans j
        · have := h.1.2.2; rw [← i] at this; omega
        · have := h'.1.2.2; rw [← j] at this; omega
        · exact i.2.2.symm.trans j.2.2)
      (fun q v h => by
        rcases h.2 with i | i
        · rw [i]; exact ⟨r, ⟨F.root, .inl rfl⟩, F.first q h.1.1 h.1.2.1.2.1 h.1.2.2⟩
        · obtain ⟨_, _, _, _, d⟩ := F.hubs v i.1.1 i.1.2.1 i.2.1 a (by omega) (by omega)
          exact ⟨_, low v i.1.1 i.1.2.1 i.2.1 a (by omega) (by omega), d⟩)
      (fun q => by
        by_cases s : S q ∧ U q ∧ lev (cell q) = l + 1
        case neg => exact .inl fun v h => s h.1
        refine .inr ⟨F.first q s.1 s.2.1.2.1 s.2.2, ih (Q q) q (l+1) (a + 2 ^ k)
          ⟨⟨s, .inl rfl⟩, fun v h n => ?_, fun v h n => ?_, fun v h n e => ?_, fun v h n e => ?_, fun v h n e c h1 h2 => ?_⟩⟩
        all_goals have i := h.2.resolve_left n
        · have := i.2.1; omega
        · have := F.high v i.1.1 i.1.2.1; omega
        · obtain ⟨_, _, _, _, d⟩ := F.hubs v i.1.1 i.1.2.1 i.2.1 (a + 2 ^ k) (by omega) (by omega)
          have e' : top v = hub (par (cell v)) (a + 2 ^ k) := by
            show hub (anc par _ _) _ = _
            have : lev (cell v) - (l+1) = 0 + 1 := by omega
            rw [this]; rfl
          rw [← i.2.2, e']; exact d
        · exact F.up v i.1.1 i.1.2.1 (by omega)
        · have u := F.up v i.1.1 i.1.2.1 i.2.1
          obtain ⟨_, _, z, j, d⟩ := F.hubs v i.1.1 i.1.2.1 i.2.1 c (by omega) (by omega)
          have big : l + 2 ≤ lev (cell (hub (par (cell v)) c)) := by rw [z]; omega
          refine ⟨⟨s, .inr ⟨upp v i.1.1 i.1.2.1 i.2.1 c h1 (by omega), big, ?_⟩⟩, fun t => ?_, z, j, d⟩
          · rw [← ancUp v _ i.2.1 z u]; exact i.2.2
          · rw [t] at big; have := s.2.2; omega)
      H.verts H.nodup
    refine t.congr fun v => ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | ⟨q, _, ⟨s, _, _⟩, h⟩
      · exact h.1
      · rcases h with h | h
        · rw [h]; exact s
        · exact h.1.1
    · by_cases i : v = r
      · exact .inl ⟨h, .inl i⟩
      by_cases j : idx v < a + 2 ^ k ∧ lev (cell v) ≤ l + k + 1
      · exact .inl ⟨h, .inr j⟩
      have u : U v := ⟨h, i, j⟩
      have lo := F.low v h i
      by_cases e : lev (cell v) = l + 1
      · exact .inr ⟨v, H.complete v, ⟨h, u, e⟩, .inl rfl⟩
      · obtain ⟨x, y⟩ := topOk (lev (cell v) - (l+2)) v (by omega) h i
        exact .inr ⟨top v, H.complete _, ⟨x.1, x, y⟩, .inr ⟨u, by omega, rfl⟩⟩

/-- Ready at every root: price equals order, and two-pebbling, with no symmetry assumed. -/
theorem full_of_all (hc : Connected H) (r : V) (all : ∀ r, Tight H (fun _ => True) r) : Full H hc := by
  have on : ∀ B : Board V, On (fun _ => True) B := fun _ _ _ => trivial
  have price : piK H hc 1 = H.order := by
    refine Nat.le_antisymm (piK_le_of_upper H hc 1 fun t B m => ?_) (order_le H hc r)
    obtain ⟨f, le, R⟩ := all t
    rw [count_all] at le
    exact R.one B (on B) (Nat.le_trans le m)
  refine ⟨price, fun t B m => ?_⟩
  obtain ⟨f, le, R⟩ := all t
  rw [count_all] at le
  have e : score H B = mass H B + supportSize H B := rfl
  exact R.two B (on B) (by rw [price] at m; omega)

/-! ### Thickened graphs -/
section
variable {U W : Type} [DecidableEq U] [DecidableEq W]

/-- Replace every vertex of `G` by a copy of `F`, and join neighbouring copies completely. -/
def Thick (G : Graph U) (F : Graph W) : Graph (U × W) where
  verts := (Cart G F).verts
  nodup := (Cart G F).nodup
  complete := (Cart G F).complete
  adj := fun p q => G.adj p.1 q.1 ∨ (p.1 = q.1 ∧ F.adj p.2 q.2)
  irrefl := fun _ h => h.elim (G.irrefl _) fun h => F.irrefl _ h.2
  symm := fun h => h.imp G.symm fun h => ⟨h.1.symm, F.symm h.2⟩

theorem lift {G : Graph U} {F : Graph W} {x y : U} {n : Nat} (w : WalkLen G x y n) :
    0 < n → ∀ i j, WalkLen (Thick G F) (x, i) (y, j) n := by
  induction w with
  | refl => intro h; omega
  | @step u v z d a w ih =>
    intro _ i j
    cases d with
    | zero => cases w; exact .step (.inl a) (.refl _)
    | succ d => exact .step (v := (v, j)) (.inl a) (ih (by omega) j j)

/-- Thickening keeps vertex-transitivity. -/
theorem thick_transitive {G : Graph U} {F : Graph W} {x : U} {j : W} (g : TransitiveAt G x) (f : TransitiveAt F j) :
    TransitiveAt (Thick G F) (x, j) := by
  rintro ⟨y, i⟩
  obtain ⟨a, ha⟩ := g y
  obtain ⟨b, hb⟩ := f i
  exact ⟨{ toFun := fun p => (a.toFun p.1, b.toFun p.2)
           invFun := fun p => (a.invFun p.1, b.invFun p.2)
           left_inv := fun p => by rw [a.left_inv, b.left_inv]
           right_inv := fun p => by rw [a.right_inv, b.right_inv]
           map_adj := fun h => h.imp a.map_adj fun h => ⟨congrArg a.toFun h.1, b.map_adj h.2⟩
           inv_adj := fun h => h.imp a.inv_adj fun h => ⟨congrArg a.invFun h.1, b.inv_adj h.2⟩ }, by
    show (a.toFun y, b.toFun i) = _; rw [ha, hb]⟩

/-- **Thickening theorem.** `G` any connected graph with an edge at every vertex and all distances at
most `k+2`, `F` any graph with at least `2^(k+1)` vertices. Then the thickened graph has price equal
to its order, and two-pebbling. -/
theorem thick (G : Graph U) (F : Graph W) (k : Nat) (dist : ∀ x y, ∃ n, n ≤ k + 2 ∧ WalkLen G x y n)
    (edge : ∀ x, ∃ y, G.adj x y) (big : 2 ^ (k+1) ≤ F.order) (hc : Connected (Thick G F)) (r : U × W) :
    Full (Thick G F) hc := by
  classical
  refine full_of_all hc r fun r => ?_
  obtain ⟨x0, j0⟩ := r
  obtain ⟨y0, a0⟩ := edge x0
  have ex : ∀ x, ∃ n, WalkLen G x x0 n ∧ n ≤ k + 2 ∧ ∀ m, m < n → ¬ WalkLen G x x0 m := fun x => by
    obtain ⟨b, le, w⟩ := dist x x0
    obtain ⟨n, h, m⟩ := nat_least (fun n => WalkLen G x x0 n) ⟨b, w⟩
    refine ⟨n, h, ?_, fun i l => m i l⟩
    apply Classical.byContradiction; intro t; exact m b (by omega) w
  let d := fun x => Classical.choose (ex x)
  have dw : ∀ x, WalkLen G x x0 (d x) := fun x => (Classical.choose_spec (ex x)).1
  have dk : ∀ x, d x ≤ k + 2 := fun x => (Classical.choose_spec (ex x)).2.1
  have dm : ∀ x n, WalkLen G x x0 n → d x ≤ n := fun x n w => by
    apply Classical.byContradiction; intro t
    exact (Classical.choose_spec (ex x)).2.2 n (by show n < d x; omega) w
  have d0 : ∀ x, d x = 0 → x = x0 := fun x h => by
    have := dw x; rw [h] at this; cases this; rfl
  have d1 : ∀ x, x ≠ x0 → 0 < d x := fun x n => by
    apply Classical.byContradiction; intro t; exact n (d0 x (by omega))
  have down : ∀ x, x ≠ x0 → ∃ y, G.adj x y ∧ d y + 1 = d x := fun x n => by
    have w := dw x
    have p := d1 x n
    obtain ⟨m, hm⟩ : ∃ m, d x = m + 1 := ⟨d x - 1, by omega⟩
    rw [hm] at w
    cases w with
    | @step _ y _ _ a w =>
      have := dm y m w
      have := dm x _ (.step a (dw y))
      exact ⟨y, a, by omega⟩
  let par := fun x => if h : x = x0 then y0 else Classical.choose (down x h)
  have p0 : par x0 = y0 := by simp [par]
  have p1 : ∀ x, x ≠ x0 → G.adj x (par x) ∧ d (par x) + 1 = d x := fun x h => by
    simp only [par, h, dite_false]; exact Classical.choose_spec (down x h)
  have ny : y0 ≠ x0 := fun h => G.irrefl x0 (h ▸ a0)
  have dy : d y0 = 1 := by
    have := d1 y0 ny; have := dm y0 1 (.step (G.symm a0) (.refl _)); omega
  let lev := fun x => if x = x0 then 2 else d x
  have l0 : lev x0 = 2 := by simp [lev]
  have l1 : ∀ x, x ≠ x0 → lev x = d x := fun x h => by simp [lev, h]
  have step : ∀ x, 2 ≤ lev x → par x ≠ x0 ∧ G.adj x (par x) ∧ lev (par x) + 1 = lev x := fun x h => by
    by_cases i : x = x0
    · subst i; rw [p0, l0, l1 _ ny, dy]; exact ⟨ny, a0, rfl⟩
    · obtain ⟨a, e⟩ := p1 x i
      rw [l1 x i] at h
      have n : par x ≠ x0 := fun t => by
        have := dm (par x) 0 (t ▸ .refl _); omega
      exact ⟨n, a, by rw [l1 x i, l1 _ n]; exact e⟩
  refine fed (H := Thick G F) (cell := Prod.fst) (par := par) (lev := lev)
    (hub := fun x c => (x, F.verts.getD c j0)) (idx := fun v => F.verts.idxOf v.2) (k+1) _ _ 0 0
    ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, j⟩ _ _
    show 0 < lev x
    by_cases i : x = x0
    · subst i; omega
    · rw [l1 x i]; exact d1 x i
  · rintro ⟨x, j⟩ _ _
    show lev x ≤ _
    by_cases i : x = x0
    · subst i; omega
    · rw [l1 x i]; have := dk x; omega
  · rintro ⟨x, j⟩ _ _ h
    have h : lev x = 1 := h
    have i : x ≠ x0 := fun t => by subst t; omega
    have w := dw x
    rw [← l1 x i, h] at w
    cases w with
    | step a w => cases w; exact .inl a
  · rintro ⟨x, j⟩ _ _ h
    exact (step x h).2.2
  · rintro ⟨x, j⟩ _ _ h c _ hcq
    obtain ⟨n, a, _⟩ := step x h
    have len : c < F.verts.length := by
      have : F.order = F.verts.length := rfl
      omega
    refine ⟨trivial, fun t => n (congrArg Prod.fst t), rfl, ?_, .inl a⟩
    show F.verts.idxOf (F.verts.getD c j0) = c
    have e : F.verts.getD c j0 = F.verts[c] := by simp [List.getD, len]
    rw [e]
    exact F.nodup.idxOf_getElem c len
end
end Hubs
#print axioms Hubs.fed
#print axioms Hubs.full_of_all
#print axioms Hubs.lift
#print axioms Hubs.thick_transitive
#print axioms Hubs.thick
