import GuardedBiclique

/-! Exact single-articulation composition of guarded biclique responses on a
supplied biclique block tree, exact max-plus losing capacities as `Option ℕ`
(distinguishing `none` from `some 0`), explicit finite pullback bounds, and
spanning-subgraph upper bounds. -/

namespace PaperY2.BicliqueBlockTree

open PaperY2
open PaperY2.CompleteBipartiteExact
open PaperY2.GuardedBiclique

/-! ### Finite `Option ℕ` maximum helpers -/

noncomputable def optMax (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (max x y)

def optAdd (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

theorem optAdd_eq_some_iff {a b : Option ℕ} {m : ℕ} :
    optAdd a b = some m ↔ ∃ x y, a = some x ∧ b = some y ∧ x + y = m := by
  cases a <;> cases b <;> simp [optAdd]

theorem optAdd_eq_none_iff {a b : Option ℕ} :
    optAdd a b = none ↔ a = none ∨ b = none := by
  cases a <;> cases b <;> simp [optAdd]

noncomputable def finiteOptionMax {α : Type*} (s : Finset α) (score : α → ℕ) : Option ℕ := by
  classical
  exact if s.Nonempty then some (s.sup score) else none

theorem finiteOptionMax_none_iff {α : Type*} (s : Finset α) (score : α → ℕ) :
    finiteOptionMax s score = none ↔ s = ∅ := by
  classical
  unfold finiteOptionMax
  by_cases h : s.Nonempty
  · simp [h, Finset.Nonempty.ne_empty h]
  · exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp h, fun _ => by simp [h]⟩

theorem finiteOptionMax_upper {α : Type*} (s : Finset α) (score : α → ℕ)
    {x : α} (hx : x ∈ s) {m : ℕ} (h : finiteOptionMax s score = some m) :
    score x ≤ m := by
  classical
  unfold finiteOptionMax at h
  have hne : s.Nonempty := ⟨x, hx⟩
  simp only [hne, ite_true, Option.some.injEq] at h
  rw [← h]; exact Finset.le_sup hx

theorem finiteOptionMax_attains {α : Type*} (s : Finset α) (score : α → ℕ)
    {m : ℕ} (h : finiteOptionMax s score = some m) :
    ∃ x ∈ s, score x = m := by
  classical
  unfold finiteOptionMax at h
  by_cases hne : s.Nonempty
  · simp only [hne, ite_true, Option.some.injEq] at h
    rw [← h]
    obtain ⟨x, hx, hEq⟩ := Finset.exists_mem_eq_sup s hne score
    exact ⟨x, hx, hEq.symm⟩
  · simp [hne] at h

/-- Maximize `f : ℕ → Option ℕ` over `x ∈ Finset.range n`. -/
noncomputable def optMaxRange (n : ℕ) (f : ℕ → Option ℕ) : Option ℕ :=
  match n with
  | 0 => none
  | k + 1 => optMax (optMaxRange k f) (f k)

theorem optMaxRange_none_iff {n : ℕ} {f : ℕ → Option ℕ} :
    optMaxRange n f = none ↔ ∀ x < n, f x = none := by
  constructor
  · intro hnone x hx
    cases hfx : f x with
    | none => rfl
    | some y =>
      exfalso
      have hex : ∃ m, optMaxRange n f = some m := by
        clear hnone
        induction n with
        | zero => omega
        | succ k ih =>
          unfold optMaxRange optMax
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
          · obtain ⟨m, hm⟩ := ih hlt; rw [hm]; cases f k <;> simp
          · rw [hfx]; cases optMaxRange x f <;> simp
      rcases hex with ⟨m, hm⟩; rw [hnone] at hm; cases hm
  · intro hall
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold optMaxRange optMax
      rw [ih (fun x hx => hall x (Nat.lt_trans hx (Nat.lt_succ_self k))),
          hall k (Nat.lt_succ_self k)]

theorem optMaxRange_some_iff {n : ℕ} {f : ℕ → Option ℕ} {m : ℕ} :
    optMaxRange n f = some m ↔
      (∃ x < n, f x = some m) ∧ (∀ x < n, ∀ y, f x = some y → y ≤ m) := by
  induction n generalizing m with
  | zero => simp [optMaxRange]
  | succ k ih =>
    unfold optMaxRange optMax
    cases h1 : optMaxRange k f with
    | none =>
      have hnone := optMaxRange_none_iff.mp h1
      simp only
      constructor
      · intro hfk
        refine ⟨⟨k, Nat.lt_succ_self k, hfk⟩, fun x hx y hfy => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
        · rw [hnone x hlt] at hfy; cases hfy
        · rw [hfk] at hfy; exact Nat.le_of_eq (Option.some.inj hfy).symm
      · rintro ⟨⟨x, hx, hfx⟩, _⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
        · rw [hnone x hlt] at hfx; cases hfx
        · exact hfx
    | some m1 =>
      obtain ⟨⟨x1, hx1, hfx1⟩, hup1⟩ := ih.mp h1
      cases hfk : f k with
      | none =>
        simp only
        constructor
        · intro heq; cases heq
          refine ⟨⟨x1, Nat.lt_trans hx1 (Nat.lt_succ_self k), hfx1⟩, fun x hx y hfy => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
          · exact hup1 x hlt y hfy
          · rw [hfk] at hfy; cases hfy
        · rintro ⟨⟨x, hx, hfx⟩, hup⟩
          have hle1 := hup x1 (Nat.lt_trans hx1 (Nat.lt_succ_self k)) m1 hfx1
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
          · exact congrArg some (Nat.le_antisymm hle1 (hup1 x hlt m hfx))
          · rw [hfk] at hfx; cases hfx
      | some m2 =>
        simp only
        constructor
        · intro heq; cases heq
          constructor
          · by_cases hle : m1 ≤ m2
            · exact ⟨k, Nat.lt_succ_self k, by rw [Nat.max_eq_right hle]; exact hfk⟩
            · exact ⟨x1, Nat.lt_trans hx1 (Nat.lt_succ_self k), by rw [Nat.max_eq_left (by omega)]; exact hfx1⟩
          · intro x hx y hfy
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
            · exact le_trans (hup1 x hlt y hfy) (le_max_left _ _)
            · rw [hfk] at hfy; rw [Option.some.inj hfy]; exact le_max_right _ _
        · rintro ⟨⟨x, hx, hfx⟩, hup⟩
          have hle1 := hup x1 (Nat.lt_trans hx1 (Nat.lt_succ_self k)) m1 hfx1
          have hle2 := hup k (Nat.lt_succ_self k) m2 hfk
          apply congrArg some
          apply Nat.le_antisymm (max_le hle1 hle2)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
          · exact le_trans (hup1 x hlt m hfx) (le_max_left _ _)
          · rw [hfk] at hfx; rw [Option.some.inj hfx]; exact le_max_right _ _

theorem optMaxRange_eq_some_of_mem {n x y : ℕ} {f : ℕ → Option ℕ}
    (hx : x < n) (hfx : f x = some y) : ∃ m, optMaxRange n f = some m := by
  cases h : optMaxRange n f with
  | none => exact absurd (optMaxRange_none_iff.mp h x hx) (by simp [hfx])
  | some m => exact ⟨m, rfl⟩

/-! ### Supplied rooted biclique block trees -/

universe u

mutual
  /-- A rooted tree of complete-bipartite blocks. Each `vertex r children` owns
  its articulation vertex `r` once and collects increments from `children`. -/
  inductive IncTree (V : Type u) : Type u
    | vertex (root : V) (children : List (IncBlock V)) : IncTree V

  /-- A child biclique block attached to its parent vertex (excluded from
  `middle` and `far`). `middle` is the neighbor side (must be nonempty); `far`
  is the remaining vertices on the attachment's own side (may be empty, so
  `K_{1,m}` stars and `K_{1,1}` bridges are included). -/
  inductive IncBlock (V : Type u) : Type u
    | block (middle far : List (IncTree V)) : IncBlock V
end

def IncTree.root {V : Type*} : IncTree V → V
  | .vertex r _ => r

def rootsList {V : Type*} (ts : List (IncTree V)) : List V :=
  ts.map IncTree.root

mutual
  def IncTree.verts {V : Type*} : IncTree V → List V
    | .vertex r cs => r :: IncBlock.vertsList cs

  def IncBlock.verts {V : Type*} : IncBlock V → List V
    | .block mid far => IncTree.vertsList mid ++ IncTree.vertsList far

  def IncTree.vertsList {V : Type*} : List (IncTree V) → List V
    | [] => []
    | t :: ts => t.verts ++ IncTree.vertsList ts

  def IncBlock.vertsList {V : Type*} : List (IncBlock V) → List V
    | [] => []
    | b :: bs => b.verts ++ IncBlock.vertsList bs
end

mutual
  def IncTree.Valid {V : Type*} : IncTree V → Prop
    | .vertex r cs =>
      r ∉ IncBlock.vertsList cs ∧
      IncBlock.ValidList cs ∧
      (IncBlock.vertsList cs).Nodup

  def IncBlock.Valid {V : Type*} : IncBlock V → Prop
    | .block mid far =>
      mid ≠ [] ∧
      IncTree.ValidList mid ∧
      IncTree.ValidList far ∧
      (IncTree.vertsList mid ++ IncTree.vertsList far).Nodup

  def IncTree.ValidList {V : Type*} : List (IncTree V) → Prop
    | [] => True
    | t :: ts => t.Valid ∧ IncTree.ValidList ts

  def IncBlock.ValidList {V : Type*} : List (IncBlock V) → Prop
    | [] => True
    | b :: bs => b.Valid ∧ IncBlock.ValidList bs
end

theorem IncTree.root_mem_verts {V : Type*} : ∀ (t : IncTree V), t.root ∈ t.verts
  | .vertex _ _ => List.mem_cons_self

theorem IncTree.mem_vertsList_of_mem {V : Type*} {t : IncTree V} :
    ∀ {ts : List (IncTree V)}, t ∈ ts → ∀ x ∈ t.verts, x ∈ IncTree.vertsList ts
  | [], h, _, _ => by cases h
  | _ :: ts, h, x, hx => by
    simp only [IncTree.vertsList, List.mem_append]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Or.inl hx
    · exact Or.inr (IncTree.mem_vertsList_of_mem ht x hx)

theorem mem_vertsList_of_mem_roots {V : Type*} {ts : List (IncTree V)} {v : V}
    (hv : v ∈ rootsList ts) : v ∈ IncTree.vertsList ts := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  exact IncTree.mem_vertsList_of_mem ht t.root t.root_mem_verts

private theorem nodup_append_disj {α : Type*} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) : ∀ x, x ∈ l₁ → x ∉ l₂ :=
  fun x h1 h2 => (List.nodup_append.mp h).2.2 x h1 x h2 rfl

private theorem rootsList_nodup {V : Type*} :
    ∀ {ts : List (IncTree V)}, (IncTree.vertsList ts).Nodup → (rootsList ts).Nodup
  | [], _ => List.nodup_nil
  | t :: ts, h => by
    have hdisj := nodup_append_disj h
    have ht_not : t.root ∉ rootsList ts := fun hm =>
      hdisj t.root t.root_mem_verts (mem_vertsList_of_mem_roots hm)
    exact List.nodup_cons.mpr ⟨ht_not, rootsList_nodup (List.nodup_append.mp h).2.1⟩

mutual
  def IncTree.adj {V : Type*} : IncTree V → V → V → Prop
    | .vertex r cs, u, v => IncBlock.adjList r cs u v

  def IncBlock.adj {V : Type*} (h : V) : IncBlock V → V → V → Prop
    | .block mid far, u, v =>
      (∃ t ∈ mid, (u = h ∧ v = t.root) ∨ (u = t.root ∧ v = h)) ∨
      (∃ tm ∈ mid, ∃ tf ∈ far,
        (u = tm.root ∧ v = tf.root) ∨ (u = tf.root ∧ v = tm.root)) ∨
      IncTree.adjList mid u v ∨
      IncTree.adjList far u v

  def IncTree.adjList {V : Type*} : List (IncTree V) → V → V → Prop
    | [], _, _ => False
    | t :: ts, u, v => t.adj u v ∨ IncTree.adjList ts u v

  def IncBlock.adjList {V : Type*} (h : V) : List (IncBlock V) → V → V → Prop
    | [], _, _ => False
    | b :: bs, u, v => b.adj h u v ∨ IncBlock.adjList h bs u v
end

theorem IncTree.adj_symm {V : Type*} : ∀ {t : IncTree V} {u v : V}, t.adj u v → t.adj v u
  | .vertex r cs, _, _, h => IncBlock.adjList_symm r cs h
where
  IncBlock.adj_symm (h : V) : ∀ {b : IncBlock V} {u v : V}, b.adj h u v → b.adj h v u
    | .block mid far, _, _, hadj => by
      rcases hadj with ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨tm, htm, tf, htf, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hmid | hfar
      · exact Or.inl ⟨t, ht, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨tm, htm, tf, htf, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨tm, htm, tf, htf, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr (Or.inl (IncTree.adjList_symm mid hmid)))
      · exact Or.inr (Or.inr (Or.inr (IncTree.adjList_symm far hfar)))
  IncTree.adjList_symm : ∀ (ts : List (IncTree V)) {u v : V},
      IncTree.adjList ts u v → IncTree.adjList ts v u
    | [], _, _, h => by cases h
    | _ :: ts, _, _, h => h.elim (fun ht => Or.inl (IncTree.adj_symm ht))
        (fun hts => Or.inr (IncTree.adjList_symm ts hts))
  IncBlock.adjList_symm (h : V) : ∀ (bs : List (IncBlock V)) {u v : V},
      IncBlock.adjList h bs u v → IncBlock.adjList h bs v u
    | [], _, _, h0 => by cases h0
    | _ :: bs, _, _, h0 => h0.elim (fun hb => Or.inl (IncBlock.adj_symm h hb))
        (fun hbs => Or.inr (IncBlock.adjList_symm h bs hbs))

theorem incTree_adj_mem_left {V : Type*} :
    ∀ {t : IncTree V} {u v : V}, t.adj u v → u ∈ t.verts
  | .vertex r cs, _, _, h =>
    (auxBlocks r cs h).elim (fun heq => heq ▸ List.mem_cons_self) (List.mem_cons_of_mem r)
where
  auxBlock (h : V) : ∀ {b : IncBlock V} {u v : V}, b.adj h u v → u = h ∨ u ∈ b.verts
    | .block mid far, _, _, hadj => by
      rcases hadj with ⟨t, ht, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ |
        ⟨tm, htm, tf, htf, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | hmid | hfar
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_left _ (IncTree.mem_vertsList_of_mem ht _ t.root_mem_verts))
      · exact Or.inr (List.mem_append_left _ (IncTree.mem_vertsList_of_mem htm _ tm.root_mem_verts))
      · exact Or.inr (List.mem_append_right _ (IncTree.mem_vertsList_of_mem htf _ tf.root_mem_verts))
      · exact Or.inr (List.mem_append_left _ (auxTrees mid hmid))
      · exact Or.inr (List.mem_append_right _ (auxTrees far hfar))
  auxTrees : ∀ (ts : List (IncTree V)) {u v : V},
      IncTree.adjList ts u v → u ∈ IncTree.vertsList ts
    | [], _, _, h => by cases h
    | _ :: ts, _, _, h => h.elim
        (fun ht => List.mem_append_left _ (incTree_adj_mem_left ht))
        (fun hts => List.mem_append_right _ (auxTrees ts hts))
  auxBlocks (h : V) : ∀ (bs : List (IncBlock V)) {u v : V},
      IncBlock.adjList h bs u v → u = h ∨ u ∈ IncBlock.vertsList bs
    | [], _, _, h0 => by cases h0
    | _ :: bs, _, _, h0 => h0.elim
        (fun hb => (auxBlock h hb).imp id (List.mem_append_left _))
        (fun hbs => (auxBlocks h bs hbs).imp id (List.mem_append_right _))

theorem incTree_adj_mem_right {V : Type*} {t : IncTree V} {u v : V} (h : t.adj u v) :
    v ∈ t.verts := incTree_adj_mem_left (IncTree.adj_symm h)

private theorem adjList_not_self_mem {V : Type*} (r : V) :
    ∀ (bs : List (IncBlock V)), r ∉ IncBlock.vertsList bs → ¬ IncBlock.adjList r bs r r
  | [], _, h0 => by cases h0
  | b :: bs, hnot, h0 => by
    rcases h0 with hb | hbs
    · cases b with
      | block mid far =>
        have hnm : r ∉ IncTree.vertsList mid := fun hm =>
          hnot (List.mem_append_left _ (List.mem_append_left _ hm))
        have hnf : r ∉ IncTree.vertsList far := fun hm =>
          hnot (List.mem_append_left _ (List.mem_append_right _ hm))
        rcases hb with ⟨t0, ht0, ⟨_, h2⟩ | ⟨h1, _⟩⟩ |
          ⟨tm, htm, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | hm | hf
        · exact hnm (h2 ▸ IncTree.mem_vertsList_of_mem ht0 _ t0.root_mem_verts)
        · exact hnm (h1 ▸ IncTree.mem_vertsList_of_mem ht0 _ t0.root_mem_verts)
        · exact hnm (h1 ▸ IncTree.mem_vertsList_of_mem htm _ tm.root_mem_verts)
        · exact hnm (h2 ▸ IncTree.mem_vertsList_of_mem htm _ tm.root_mem_verts)
        · exact hnm (incTree_adj_mem_left.auxTrees mid hm)
        · exact hnf (incTree_adj_mem_left.auxTrees far hf)
    · exact adjList_not_self_mem r bs (fun hm => hnot (List.mem_append_right _ hm)) hbs

private theorem adj_block_h_only_mid {V : Type*} (h : V) (mid far : List (IncTree V))
    (hnot : h ∉ (IncBlock.block mid far).verts) {u : V}
    (hadj : (IncBlock.block mid far).adj h u h) : u ∈ rootsList mid := by
  have hnm : h ∉ IncTree.vertsList mid := fun hm => hnot (List.mem_append_left _ hm)
  have hnf : h ∉ IncTree.vertsList far := fun hm => hnot (List.mem_append_right _ hm)
  rcases hadj with ⟨t, ht, ⟨h1, h2⟩ | ⟨rfl, _⟩⟩ |
    ⟨tm, htm, tf, htf, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | hm | hf
  · exact (hnm (h2 ▸ IncTree.mem_vertsList_of_mem ht _ t.root_mem_verts)).elim
  · exact List.mem_map.mpr ⟨t, ht, rfl⟩
  · exact (hnf (h2 ▸ IncTree.mem_vertsList_of_mem htf _ tf.root_mem_verts)).elim
  · exact (hnm (h2 ▸ IncTree.mem_vertsList_of_mem htm _ tm.root_mem_verts)).elim
  · exact (hnm (incTree_adj_mem_left.auxTrees mid (IncTree.adj_symm.IncTree.adjList_symm mid hm))).elim
  · exact (hnf (incTree_adj_mem_left.auxTrees far (IncTree.adj_symm.IncTree.adjList_symm far hf))).elim

/-- `T` realizes `G` rooted at `root` if `T` is valid, has root `root`, covers
all vertices of `V` (each exactly once by `Valid`), and induces the exact
adjacency relation of `G`. -/
def IncTree.Realizes {V : Type*} [Fintype V] (T : IncTree V) (G : SimpleGraph V) (root : V) : Prop :=
  T.root = root ∧ T.Valid ∧ (∀ v : V, v ∈ T.verts) ∧ (∀ u v : V, G.Adj u v ↔ T.adj u v)

/-! ### Exact bottom-up guarded response -/

mutual
  def IncTree.incOnly {V : Type*} : IncTree V → Config V → Config V → ℕ
    | .vertex _ cs, C, g => IncBlock.incrementList cs C g

  def IncTree.response {V : Type*} : IncTree V → Config V → Config V → ℕ
    | .vertex r cs, C, g => C r + IncBlock.incrementList cs C g

  def IncBlock.increment {V : Type*} : IncBlock V → Config V → Config V → ℕ
    | .block mid far, C, g =>
      IncTree.pairSumList mid C g + carry (IncTree.pairSumList far C g) (IncTree.oddSumList mid C g)

  def IncBlock.incrementList {V : Type*} : List (IncBlock V) → Config V → Config V → ℕ
    | [], _, _ => 0
    | b :: bs, C, g => b.increment C g + IncBlock.incrementList bs C g

  def IncTree.pairSumList {V : Type*} : List (IncTree V) → Config V → Config V → ℕ
    | [], _, _ => 0
    | t :: ts, C, g => (t.response C g - g t.root) / 2 + IncTree.pairSumList ts C g

  def IncTree.oddSumList {V : Type*} : List (IncTree V) → Config V → Config V → ℕ
    | [], _, _ => 0
    | t :: ts, C, g => (t.response C g - g t.root) % 2 + IncTree.oddSumList ts C g
end

theorem IncTree.response_eq_add_incOnly {V : Type*} (t : IncTree V) (C g : Config V) :
    t.response C g = C t.root + t.incOnly C g := by cases t; rfl

theorem IncTree.guard_le_response {V : Type*} (C g : Config V) (hguard : ∀ v, g v ≤ C v)
    (t : IncTree V) : g t.root ≤ t.response C g := by
  cases t with | vertex r _ =>
    change g r ≤ C r + IncBlock.incrementList _ C g
    have := hguard r; omega

theorem oddSumList_le_length {V : Type*} (C g : Config V) :
    ∀ (ts : List (IncTree V)), IncTree.oddSumList ts C g ≤ ts.length
  | [] => by simp [IncTree.oddSumList]
  | _ :: ts => by
    unfold IncTree.oddSumList
    have := oddSumList_le_length C g ts
    simp only [List.length_cons]; omega

/-! ### Exact pullback bounds -/

theorem vertex_pullback_bounds (base excess B : ℕ) (incs : List ℕ)
    (h : base + excess + incs.sum ≤ B) :
    base + excess ≤ B ∧ excess ≤ B ∧ ∀ p ∈ incs, p ≤ B :=
  ⟨by omega, by omega, fun p hp => by have := List.le_sum_of_mem hp; omega⟩

theorem block_pullback_bounds (S K O B : ℕ) (h : S + carry K O ≤ B) :
    S ≤ B ∧ K ≤ 2 * B + 1 := by
  have hcases := (carry_le_iff K O (B - S)).mp (by omega)
  exact ⟨by omega, by omega⟩

theorem child_stock_pullback_bounds (q g B : ℕ) (hg : g ≤ q) :
    ((q - g) / 2 ≤ B → q ≤ 2 * B + g + 1) ∧
    ((q - g) / 2 ≤ 2 * B + 1 → q ≤ 4 * B + g + 3) :=
  ⟨fun h => by omega, fun h => by omega⟩

/-! ### Flow-crossing helpers -/

def inFrom {V : Type*} [Fintype V] [DecidableEq V]
    (s : List V) (f : V → V → ℕ) (v : V) : ℕ :=
  ∑ u, if u ∈ s then f u v else 0

def outTo {V : Type*} [Fintype V] [DecidableEq V]
    (s : List V) (f : V → V → ℕ) (v : V) : ℕ :=
  ∑ w, if w ∈ s then f v w else 0

private theorem inFrom_append_disj {V : Type*} [Fintype V] [DecidableEq V]
    {l₁ l₂ : List V} (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) (f : V → V → ℕ) (v : V) :
    inFrom (l₁ ++ l₂) f v = inFrom l₁ f v + inFrom l₂ f v := by
  unfold inFrom; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : u ∈ l₁
  · simp [h1, hdisj u h1]
  · simp [h1]

private theorem outTo_append_disj {V : Type*} [Fintype V] [DecidableEq V]
    {l₁ l₂ : List V} (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) (f : V → V → ℕ) (v : V) :
    outTo (l₁ ++ l₂) f v = outTo l₁ f v + outTo l₂ f v := by
  unfold outTo; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : w ∈ l₁
  · simp [h1, hdisj w h1]
  · simp [h1]

private theorem inFrom_cons_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {r : V} {l : List V} (hnot : r ∉ l) (f : V → V → ℕ) (v : V) :
    inFrom (r :: l) f v = f r v + inFrom l f v := by
  unfold inFrom
  have : ∀ u, (if u ∈ r :: l then f u v else 0) =
      (if u = r then f u v else 0) + if u ∈ l then f u v else 0 := fun u => by
    by_cases hur : u = r
    · subst hur; simp [hnot]
    · simp [hur]
  rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_add_distrib]; simp

private theorem outTo_cons_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {r : V} {l : List V} (hnot : r ∉ l) (f : V → V → ℕ) (v : V) :
    outTo (r :: l) f v = f v r + outTo l f v := by
  unfold outTo
  have : ∀ w, (if w ∈ r :: l then f v w else 0) =
      (if w = r then f v w else 0) + if w ∈ l then f v w else 0 := fun w => by
    by_cases hwr : w = r
    · subst hwr; simp [hnot]
    · simp [hwr]
  rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_add_distrib]; simp

private theorem inFrom_roots_eq_map_sum {V : Type*} [Fintype V] [DecidableEq V]
    (ts : List (IncTree V)) (hnd : (rootsList ts).Nodup) (f : V → V → ℕ) (v : V) :
    inFrom (rootsList ts) f v = (ts.map fun t => f t.root v).sum := by
  have aux : ∀ ls : List V, ls.Nodup → inFrom ls f v = (ls.map fun a => f a v).sum := by
    intro ls; induction ls with
    | nil => intro _; simp [inFrom]
    | cons x xs ih =>
      intro h; rcases List.nodup_cons.mp h with ⟨hx, hxs⟩
      rw [inFrom_cons_not_mem hx, List.map_cons, List.sum_cons, ih hxs]
  rw [rootsList]
  exact aux (ts.map IncTree.root) hnd |> fun h => by
    simpa [List.map_map, Function.comp_def] using h

private theorem outTo_roots_eq_map_sum {V : Type*} [Fintype V] [DecidableEq V]
    (ts : List (IncTree V)) (hnd : (rootsList ts).Nodup) (f : V → V → ℕ) (v : V) :
    outTo (rootsList ts) f v = (ts.map fun t => f v t.root).sum := by
  have aux : ∀ ls : List V, ls.Nodup → outTo ls f v = (ls.map fun b => f v b).sum := by
    intro ls; induction ls with
    | nil => intro _; simp [outTo]
    | cons x xs ih =>
      intro h; rcases List.nodup_cons.mp h with ⟨hx, hxs⟩
      rw [outTo_cons_not_mem hx, List.map_cons, List.sum_cons, ih hxs]
  rw [rootsList]
  exact aux (ts.map IncTree.root) hnd |> fun h => by
    simpa [List.map_map, Function.comp_def] using h

private theorem swap_double_map_sum {α β : Type*} (l₁ : List α) (l₂ : List β)
    (g : α → β → ℕ) :
    (l₁.map fun a => (l₂.map fun b => g a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => g a b).sum).sum := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]; symm
    induction l₂ with
    | nil => rfl
    | cons _ _ ih2 => simp only [List.map_cons, List.sum_cons, zero_add]; exact ih2
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction l₂ with
    | nil => simp
    | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega

private theorem list_sum_half_add_le_carry {α : Type*} (l : List α)
    (r inc : α → ℕ) (hr : ∀ x ∈ l, r x ≤ 1) :
    (l.map fun x => (r x + inc x) / 2).sum ≤
      carry (l.map inc).sum (l.map r).sum := by
  induction l with
  | nil => simp [carry]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := hr a List.mem_cons_self
    have iht := ih (fun x hx => hr x (List.mem_cons_of_mem a hx))
    unfold carry at iht ⊢; omega

/-! ### Exact guarded response on any valid biclique block tree -/

private theorem list_sum_le_of_forall {α : Type*} (l : List α) (p q : α → ℕ)
    (h : ∀ x ∈ l, p x ≤ q x) : (l.map p).sum ≤ (l.map q).sum := by
  induction l with
  | nil => simp
  | cons a ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

private theorem list_map_add_sum {α : Type*} (l : List α) (p q : α → ℕ) :
    (l.map fun x => p x + q x).sum = (l.map p).sum + (l.map q).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem pairSumList_eq_map_sum {V : Type*} (ts : List (IncTree V)) (C g : Config V) :
    IncTree.pairSumList ts C g = (ts.map fun t => (t.response C g - g t.root) / 2).sum := by
  induction ts with
  | nil => simp [IncTree.pairSumList]
  | cons _ _ ih => simp only [IncTree.pairSumList, List.map_cons, List.sum_cons, ih]

private theorem oddSumList_eq_map_sum {V : Type*} (ts : List (IncTree V)) (C g : Config V) :
    IncTree.oddSumList ts C g = (ts.map fun t => (t.response C g - g t.root) % 2).sum := by
  induction ts with
  | nil => simp [IncTree.oddSumList]
  | cons _ _ ih => simp only [IncTree.oddSumList, List.map_cons, List.sum_cons, ih]

-- Helper: uniqueness of root inside a nodup list of trees.
private theorem uniq_root_in_list {V : Type*} {ts : List (IncTree V)}
    (hnd : (IncTree.vertsList ts).Nodup) {t t' : IncTree V} {u : V}
    (ht : t ∈ ts) (ht' : t' ∈ ts) (hu : u ∈ t.verts) (heq : u = t'.root) : t' = t := by
  induction ts with
  | nil => cases ht
  | cons a as ih =>
    have hd := nodup_append_disj hnd
    rcases List.mem_cons.mp ht with rfl | hta
    · rcases List.mem_cons.mp ht' with rfl | hta'
      · rfl
      · exact (hd u hu (heq ▸ IncTree.mem_vertsList_of_mem hta' _ t'.root_mem_verts)).elim
    · rcases List.mem_cons.mp ht' with rfl | hta'
      · exact (hd u (heq ▸ t'.root_mem_verts) (IncTree.mem_vertsList_of_mem hta u hu)).elim
      · exact ih (List.nodup_append.mp hnd).2.1 hta hta'

private theorem adj_block_root_mid {V : Type*} {h : V} {mid far : List (IncTree V)}
    (hnd : (IncTree.vertsList mid ++ IncTree.vertsList far).Nodup)
    (hnot : h ∉ IncTree.vertsList mid ++ IncTree.vertsList far)
    {t : IncTree V} (ht : t ∈ mid) {u w : V} (hu : u ∈ t.verts) (hw : w ∉ t.verts)
    (hadj : (IncBlock.block mid far).adj h u w) :
    u = t.root ∧ (w = h ∨ w ∈ rootsList far) := by
  have hdisj_mf := nodup_append_disj hnd
  have hmid_nd := (List.nodup_append.mp hnd).1
  have hu_mid : u ∈ IncTree.vertsList mid := IncTree.mem_vertsList_of_mem ht u hu
  have ht_only : ∀ (ts : List (IncTree V)), (IncTree.vertsList ts).Nodup →
      t ∈ ts → IncTree.adjList ts u w → t.adj u w := by
    intro ts; induction ts with
    | nil => intro _ hm; cases hm
    | cons t' ts' ih =>
      intro hnd' hm ha
      have hd := nodup_append_disj hnd'
      rcases List.mem_cons.mp hm with rfl | hts'
      · rcases ha with h1 | h2
        · exact h1
        · exact (hd u hu (incTree_adj_mem_left.auxTrees ts' h2)).elim
      · rcases ha with h1 | h2
        · exact (hd u (incTree_adj_mem_left h1) (IncTree.mem_vertsList_of_mem hts' u hu)).elim
        · exact ih (List.nodup_append.mp hnd').2.1 hts' h2
  have huniq_root : ∀ t' ∈ mid, u = t'.root → t' = t :=
    fun t' ht' heq => uniq_root_in_list hmid_nd ht ht' hu heq
  rcases hadj with ⟨t', ht', ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
    ⟨tm, htm, tf, htf, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | hm | hf
  · exact (hnot (List.mem_append_left _ (h1 ▸ hu_mid))).elim
  · have := huniq_root t' ht' h1; subst this; exact ⟨h1, Or.inl h2⟩
  · have := huniq_root tm htm h1; subst this
    exact ⟨h1, Or.inr (List.mem_map.mpr ⟨tf, htf, h2.symm⟩)⟩
  · exact (hdisj_mf u hu_mid (h1 ▸ IncTree.mem_vertsList_of_mem htf _ tf.root_mem_verts)).elim
  · exact (hw (incTree_adj_mem_right (ht_only mid hmid_nd ht hm))).elim
  · exact (hdisj_mf u hu_mid (incTree_adj_mem_left.auxTrees far hf)).elim

private theorem adj_block_root_far {V : Type*} {h : V} {mid far : List (IncTree V)}
    (hnd : (IncTree.vertsList mid ++ IncTree.vertsList far).Nodup)
    (hnot : h ∉ IncTree.vertsList mid ++ IncTree.vertsList far)
    {t : IncTree V} (ht : t ∈ far) {u w : V} (hu : u ∈ t.verts) (hw : w ∉ t.verts)
    (hadj : (IncBlock.block mid far).adj h u w) :
    u = t.root ∧ w ∈ rootsList mid := by
  have hdisj_mf := nodup_append_disj hnd
  have hfar_nd := (List.nodup_append.mp hnd).2.1
  have hu_far : u ∈ IncTree.vertsList far := IncTree.mem_vertsList_of_mem ht u hu
  have ht_only : ∀ (ts : List (IncTree V)), (IncTree.vertsList ts).Nodup →
      t ∈ ts → IncTree.adjList ts u w → t.adj u w := by
    intro ts; induction ts with
    | nil => intro _ hm; cases hm
    | cons t' ts' ih =>
      intro hnd' hm ha
      have hd := nodup_append_disj hnd'
      rcases List.mem_cons.mp hm with rfl | hts'
      · rcases ha with h1 | h2
        · exact h1
        · exact (hd u hu (incTree_adj_mem_left.auxTrees ts' h2)).elim
      · rcases ha with h1 | h2
        · exact (hd u (incTree_adj_mem_left h1) (IncTree.mem_vertsList_of_mem hts' u hu)).elim
        · exact ih (List.nodup_append.mp hnd').2.1 hts' h2
  have huniq_root : ∀ t' ∈ far, u = t'.root → t' = t :=
    fun t' ht' heq => uniq_root_in_list hfar_nd ht ht' hu heq
  rcases hadj with ⟨t', ht', ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
    ⟨tm, htm, tf, htf, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ | hm | hf
  · exact (hnot (List.mem_append_right _ (h1 ▸ hu_far))).elim
  · exact (hdisj_mf u (h1 ▸ IncTree.mem_vertsList_of_mem ht' _ t'.root_mem_verts) hu_far).elim
  · exact (hdisj_mf u (h1 ▸ IncTree.mem_vertsList_of_mem htm _ tm.root_mem_verts) hu_far).elim
  · have := huniq_root tf htf h1; subst this
    exact ⟨h1, List.mem_map.mpr ⟨tm, htm, h2.symm⟩⟩
  · exact (hdisj_mf u (incTree_adj_mem_left.auxTrees mid hm) hu_far).elim
  · exact (hw (incTree_adj_mem_right (ht_only far hfar_nd ht hf))).elim

private theorem adj_block_inside_tree {V : Type*} {h : V} {mid far : List (IncTree V)}
    (hnd : (IncTree.vertsList mid ++ IncTree.vertsList far).Nodup)
    (hnot : h ∉ IncTree.vertsList mid ++ IncTree.vertsList far)
    {t : IncTree V} (ht : t ∈ mid ∨ t ∈ far) {u v : V} (hu : u ∈ t.verts) (hv : v ∈ t.verts)
    (hadj : (IncBlock.block mid far).adj h u v) : t.adj u v := by
  have hdisj_mf := nodup_append_disj hnd
  have hmid_nd := (List.nodup_append.mp hnd).1
  have hfar_nd := (List.nodup_append.mp hnd).2.1
  have ht_only : ∀ (ts : List (IncTree V)), (IncTree.vertsList ts).Nodup →
      t ∈ ts → IncTree.adjList ts u v → t.adj u v := by
    intro ts; induction ts with
    | nil => intro _ hm; cases hm
    | cons t' ts' ih =>
      intro hnd' hm ha
      have hd := nodup_append_disj hnd'
      rcases List.mem_cons.mp hm with rfl | hts'
      · rcases ha with h1 | h2
        · exact h1
        · exact (hd u hu (incTree_adj_mem_left.auxTrees ts' h2)).elim
      · rcases ha with h1 | h2
        · exact (hd u (incTree_adj_mem_left h1) (IncTree.mem_vertsList_of_mem hts' u hu)).elim
        · exact ih (List.nodup_append.mp hnd').2.1 hts' h2
  rcases ht with htm | htf
  · have hu_m := IncTree.mem_vertsList_of_mem htm u hu
    have hv_m := IncTree.mem_vertsList_of_mem htm v hv
    rcases hadj with ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
      ⟨_, _, tf, htf', ⟨_, h2⟩ | ⟨h1, _⟩⟩ | hm | hf
    · exact (hnot (List.mem_append_left _ (h1 ▸ hu_m))).elim
    · exact (hnot (List.mem_append_left _ (h2 ▸ hv_m))).elim
    · exact (hdisj_mf v hv_m (h2 ▸ IncTree.mem_vertsList_of_mem htf' _ tf.root_mem_verts)).elim
    · exact (hdisj_mf u hu_m (h1 ▸ IncTree.mem_vertsList_of_mem htf' _ tf.root_mem_verts)).elim
    · exact ht_only mid hmid_nd htm hm
    · exact (hdisj_mf u hu_m (incTree_adj_mem_left.auxTrees far hf)).elim
  · have hu_f := IncTree.mem_vertsList_of_mem htf u hu
    have hv_f := IncTree.mem_vertsList_of_mem htf v hv
    rcases hadj with ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
      ⟨tm, htm', _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | hm | hf
    · exact (hnot (List.mem_append_right _ (h1 ▸ hu_f))).elim
    · exact (hnot (List.mem_append_right _ (h2 ▸ hv_f))).elim
    · exact (hdisj_mf u (h1 ▸ IncTree.mem_vertsList_of_mem htm' _ tm.root_mem_verts) hu_f).elim
    · exact (hdisj_mf v (h2 ▸ IncTree.mem_vertsList_of_mem htm' _ tm.root_mem_verts) hv_f).elim
    · exact (hdisj_mf u (incTree_adj_mem_left.auxTrees mid hm) hu_f).elim
    · exact ht_only far hfar_nd htf hf

-- Complete mutual upper bound for any globally edge-supported balance witness
-- on a valid rooted biclique block tree.
mutual
  theorem incTree_flow_upper {V : Type*} [Fintype V] [DecidableEq V]
      (C g : Config V) (hguard : ∀ v, g v ≤ C v) (f : V → V → ℕ) :
      ∀ (t : IncTree V), t.Valid →
      (∀ u ∈ t.verts, ∀ v ∈ t.verts, 0 < f u v → t.adj u v) →
      (∀ v ∈ t.verts, v ≠ t.root → g v + 2 * outgoing f v ≤ C v + incoming f v) →
      (∀ v ∈ t.verts, v ≠ t.root → ∀ w, w ∉ t.verts → f v w = 0 ∧ f w v = 0) →
      inFrom t.verts f t.root ≤ t.incOnly C g + outTo t.verts f t.root
    | .vertex r cs, ⟨hrnot, hcs_val, hcs_nd⟩, hsupp, hbal, hnoesc => by
      have hrr : f r r = 0 := by
        by_contra hn
        exact adjList_not_self_mem r cs hrnot
          (hsupp r List.mem_cons_self r List.mem_cons_self (Nat.pos_of_ne_zero hn))
      rw [IncTree.verts, inFrom_cons_not_mem hrnot, outTo_cons_not_mem hrnot]
      show f r r + inFrom (IncBlock.vertsList cs) f r ≤
        IncBlock.incrementList cs C g + (f r r + outTo (IncBlock.vertsList cs) f r)
      rw [hrr, zero_add, zero_add]
      exact incBlocks_flow_upper C g hguard f r cs hrnot hcs_val hcs_nd
        (fun u hu v hv hp => hsupp u (List.mem_cons_of_mem r hu) v (List.mem_cons_of_mem r hv) hp)
        (fun u hu hp => hsupp u (List.mem_cons_of_mem r hu) r List.mem_cons_self hp)
        (fun v hv hp => hsupp r List.mem_cons_self v (List.mem_cons_of_mem r hv) hp)
        (fun v hv => hbal v (List.mem_cons_of_mem r hv) (fun heq => hrnot ((show v = r from heq) ▸ hv)))
        (fun v hv w hw hwr => hnoesc v (List.mem_cons_of_mem r hv) (fun heq => hrnot ((show v = r from heq) ▸ hv)) w
          (fun hm => (List.mem_cons.mp hm).elim hwr hw))

  theorem incBlocks_flow_upper {V : Type*} [Fintype V] [DecidableEq V]
      (C g : Config V) (hguard : ∀ v, g v ≤ C v) (f : V → V → ℕ) (r : V) :
      ∀ (bs : List (IncBlock V)),
      r ∉ IncBlock.vertsList bs →
      IncBlock.ValidList bs →
      (IncBlock.vertsList bs).Nodup →
      (∀ u ∈ IncBlock.vertsList bs, ∀ v ∈ IncBlock.vertsList bs, 0 < f u v → IncBlock.adjList r bs u v) →
      (∀ u ∈ IncBlock.vertsList bs, 0 < f u r → IncBlock.adjList r bs u r) →
      (∀ v ∈ IncBlock.vertsList bs, 0 < f r v → IncBlock.adjList r bs r v) →
      (∀ v ∈ IncBlock.vertsList bs, g v + 2 * outgoing f v ≤ C v + incoming f v) →
      (∀ v ∈ IncBlock.vertsList bs, ∀ w, w ∉ IncBlock.vertsList bs → w ≠ r → f v w = 0 ∧ f w v = 0) →
      inFrom (IncBlock.vertsList bs) f r ≤
        IncBlock.incrementList bs C g + outTo (IncBlock.vertsList bs) f r
    | [], _, _, _, _, _, _, _, _ => by simp [IncBlock.vertsList, inFrom, outTo, IncBlock.incrementList]
    | b :: bs, hnotB, ⟨hb_val, hbs_val⟩, hndB, hsuppB, hsuppr1, hsuppr2, hbalB, hnoescB => by
      have hdisj := nodup_append_disj hndB
      have hnd_bs := (List.nodup_append.mp hndB).2.1
      have hrnot_b : r ∉ b.verts := fun hm => hnotB (List.mem_append_left _ hm)
      have hrnot_bs : r ∉ IncBlock.vertsList bs := fun hm => hnotB (List.mem_append_right _ hm)
      have hsep : ∀ u ∈ b.verts, ∀ w ∈ IncBlock.vertsList bs, f u w = 0 ∧ f w u = 0 := by
        intro u hu w hw
        have hno1 : ¬ IncBlock.adjList r (b :: bs) u w := by
          rintro (h1 | h2)
          · exact (incTree_adj_mem_left.auxBlock r (IncTree.adj_symm.IncBlock.adj_symm r h1)).elim
              (fun heq => hrnot_bs (heq ▸ hw)) (fun hm => hdisj w hm hw)
          · exact (incTree_adj_mem_left.auxBlocks r bs h2).elim
              (fun heq => hrnot_b (heq ▸ hu)) (fun hm => hdisj u hu hm)
        exact ⟨by by_contra hn; exact hno1 (hsuppB u (List.mem_append_left _ hu) w (List.mem_append_right _ hw) (Nat.pos_of_ne_zero hn)),
               by by_contra hn; exact hno1 (IncTree.adj_symm.IncBlock.adjList_symm r (b :: bs) (hsuppB w (List.mem_append_right _ hw) u (List.mem_append_left _ hu) (Nat.pos_of_ne_zero hn)))⟩
      have h1 := incBlock_flow_upper C g hguard f r b hb_val hrnot_b
        (fun u hu v hv hp => by
          rcases hsuppB u (List.mem_append_left _ hu) v (List.mem_append_left _ hv) hp with ha | hb'
          · exact ha
          · exfalso; exact (incTree_adj_mem_left.auxBlocks r bs hb').elim
              (fun heq => hrnot_b (heq ▸ hu)) (fun hm => hdisj u hu hm))
        (fun u hu hp => by
          rcases hsuppr1 u (List.mem_append_left _ hu) hp with ha | hb'
          · exact ha
          · exfalso; exact (incTree_adj_mem_left.auxBlocks r bs hb').elim
              (fun heq => hrnot_b (heq ▸ hu)) (fun hm => hdisj u hu hm))
        (fun v hv hp => by
          rcases hsuppr2 v (List.mem_append_left _ hv) hp with ha | hb'
          · exact ha
          · exfalso; exact (incTree_adj_mem_left.auxBlocks r bs (IncTree.adj_symm.IncBlock.adjList_symm r bs hb')).elim
              (fun heq => hrnot_b (heq ▸ hv)) (fun hm => hdisj v hv hm))
        (fun v hv => hbalB v (List.mem_append_left _ hv))
        (fun v hv w hw hwr => by
          by_cases hwb : w ∈ IncBlock.vertsList bs
          · exact hsep v hv w hwb
          · exact hnoescB v (List.mem_append_left _ hv) w (fun hm => (List.mem_append.mp hm).elim hw hwb) hwr)
      have h2 := incBlocks_flow_upper C g hguard f r bs hrnot_bs hbs_val hnd_bs
        (fun u hu v hv hp => by
          rcases hsuppB u (List.mem_append_right _ hu) v (List.mem_append_right _ hv) hp with ha | hb'
          · exfalso; exact (incTree_adj_mem_left.auxBlock r ha).elim
              (fun heq => hrnot_bs (heq ▸ hu)) (fun hm => hdisj u hm hu)
          · exact hb')
        (fun u hu hp => by
          rcases hsuppr1 u (List.mem_append_right _ hu) hp with ha | hb'
          · exfalso; exact (incTree_adj_mem_left.auxBlock r ha).elim
              (fun heq => hrnot_bs (heq ▸ hu)) (fun hm => hdisj u hm hu)
          · exact hb')
        (fun v hv hp => by
          rcases hsuppr2 v (List.mem_append_right _ hv) hp with ha | hb'
          · exfalso; exact (incTree_adj_mem_left.auxBlock r (IncTree.adj_symm.IncBlock.adj_symm r ha)).elim
              (fun heq => hrnot_bs (heq ▸ hv)) (fun hm => hdisj v hm hv)
          · exact hb')
        (fun v hv => hbalB v (List.mem_append_right _ hv))
        (fun v hv w hw hwr => by
          by_cases hwb : w ∈ b.verts
          · exact ⟨(hsep w hwb v hv).2, (hsep w hwb v hv).1⟩
          · exact hnoescB v (List.mem_append_right _ hv) w (fun hm => (List.mem_append.mp hm).elim hwb hw) hwr)
      rw [IncBlock.vertsList, inFrom_append_disj hdisj, outTo_append_disj hdisj, IncBlock.incrementList]
      omega

  theorem incBlock_flow_upper {V : Type*} [Fintype V] [DecidableEq V]
      (C g : Config V) (hguard : ∀ v, g v ≤ C v) (f : V → V → ℕ) (h : V) :
      ∀ (b : IncBlock V), b.Valid → h ∉ b.verts →
      (∀ u ∈ b.verts, ∀ v ∈ b.verts, 0 < f u v → b.adj h u v) →
      (∀ u ∈ b.verts, 0 < f u h → b.adj h u h) →
      (∀ v ∈ b.verts, 0 < f h v → b.adj h h v) →
      (∀ v ∈ b.verts, g v + 2 * outgoing f v ≤ C v + incoming f v) →
      (∀ v ∈ b.verts, ∀ w, w ∉ b.verts → w ≠ h → f v w = 0 ∧ f w v = 0) →
      inFrom b.verts f h ≤ b.increment C g + outTo b.verts f h
    | .block mid far, ⟨_, hmid_val, hfar_val, hmf_nd⟩, hnot, hsupp, hsupph1, hsupph2, hbal, hnoesc => by
      have hmid_nd := (List.nodup_append.mp hmf_nd).1
      have hfar_nd := (List.nodup_append.mp hmf_nd).2.1
      have hdisj_mf := nodup_append_disj hmf_nd
      -- Middle child root bound.
      have hmid_each := incMidRoots_upper C g hguard f h mid far mid
        (fun t ht => ht) hmid_val hmf_nd hnot hsupp hsupph1 hsupph2 hbal hnoesc
      -- Far child root bound.
      have hfar_each := incFarRoots_upper C g hguard f h mid far far
        (fun t ht => ht) hfar_val hmf_nd hnot hsupp hsupph1 hsupph2 hbal hnoesc
      -- Inflow/outflow between h and b.verts equals inflow/outflow between h and mid roots.
      have h_in_eq : inFrom (IncBlock.block mid far).verts f h = (mid.map fun t => f t.root h).sum := by
        rw [← inFrom_roots_eq_map_sum mid (rootsList_nodup hmid_nd) f h]
        unfold inFrom; refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ (IncBlock.block mid far).verts
        · by_cases hum : u ∈ rootsList mid
          · simp [hu, hum]
          · simp only [hu, hum, ite_true, ite_false]
            by_contra hn
            exact hum (adj_block_h_only_mid h mid far hnot (hsupph1 u hu (Nat.pos_of_ne_zero hn)))
        · have : u ∉ rootsList mid := fun hm => hu (List.mem_append_left _ (mem_vertsList_of_mem_roots hm))
          simp [hu, this]
      have h_out_eq : outTo (IncBlock.block mid far).verts f h = (mid.map fun t => f h t.root).sum := by
        rw [← outTo_roots_eq_map_sum mid (rootsList_nodup hmid_nd) f h]
        unfold outTo; refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ (IncBlock.block mid far).verts
        · by_cases hvm : v ∈ rootsList mid
          · simp [hv, hvm]
          · simp only [hv, hvm, ite_true, ite_false]
            by_contra hn
            exact hvm (adj_block_h_only_mid h mid far hnot (IncTree.adj_symm.IncBlock.adj_symm h (hsupph2 v hv (Nat.pos_of_ne_zero hn))))
        · have : v ∉ rootsList mid := fun hm => hv (List.mem_append_left _ (mem_vertsList_of_mem_roots hm))
          simp [hv, this]
      -- Swap double sums X and Z.
      have hXZ := swap_double_map_sum far mid (fun tf tm => f tf.root tm.root)
      have hZX := swap_double_map_sum mid far (fun tm tf => f tm.root tf.root)
      -- Rewrite inFrom/outTo on rootsList inside the summed bounds.
      have hmid_list : ∀ t ∈ mid,
          f t.root h + (far.map fun tf => f t.root tf.root).sum ≤
            (t.response C g - g t.root) / 2 +
            ((t.response C g - g t.root) % 2 +
              (f h t.root + (far.map fun tf => f tf.root t.root).sum)) / 2 := by
        intro t ht
        have := hmid_each t ht
        rw [inFrom_roots_eq_map_sum far (rootsList_nodup hfar_nd),
            outTo_roots_eq_map_sum far (rootsList_nodup hfar_nd)] at this
        have hg := IncTree.guard_le_response C g hguard t
        omega
      have hfar_list : ∀ t ∈ far,
          (mid.map fun tm => f t.root tm.root).sum ≤
            (t.response C g - g t.root) / 2 + (mid.map fun tm => f tm.root t.root).sum := by
        intro t ht
        have := hfar_each t ht
        rw [inFrom_roots_eq_map_sum mid (rootsList_nodup hmid_nd),
            outTo_roots_eq_map_sum mid (rootsList_nodup hmid_nd)] at this
        have hg := IncTree.guard_le_response C g hguard t
        omega
      -- Sum over far: X ≤ K + Z.
      have hX_le : (far.map fun tf => (mid.map fun tm => f tf.root tm.root).sum).sum ≤
          IncTree.pairSumList far C g +
          (far.map fun tf => (mid.map fun tm => f tm.root tf.root).sum).sum := by
        rw [pairSumList_eq_map_sum, ← list_map_add_sum]
        exact list_sum_le_of_forall far _ _ hfar_list
      -- Sum over mid: Y + Z ≤ S + carry (Rout + X) O.
      have hY_le : (mid.map fun tm => f tm.root h).sum +
            (mid.map fun tm => (far.map fun tf => f tm.root tf.root).sum).sum ≤
          IncTree.pairSumList mid C g +
            ((mid.map fun tm => ((tm.response C g - g tm.root) % 2 +
              (f h tm.root + (far.map fun tf => f tf.root tm.root).sum)) / 2).sum) := by
        rw [pairSumList_eq_map_sum, ← list_map_add_sum, ← list_map_add_sum]
        exact list_sum_le_of_forall mid _ _ hmid_list
      have hcarry_step := list_sum_half_add_le_carry mid
        (fun tm => (tm.response C g - g tm.root) % 2)
        (fun tm => f h tm.root + (far.map fun tf => f tf.root tm.root).sum)
        (fun _ _ => by omega)
      have hodd_eq := (oddSumList_eq_map_sum mid C g).symm
      have hinc_eq := list_map_add_sum mid (fun tm => f h tm.root)
        (fun tm => (far.map fun tf => f tf.root tm.root).sum)
      rw [hodd_eq, hinc_eq, ← hXZ] at hcarry_step
      have hlip : carry ((mid.map fun tm => f h tm.root).sum +
            (far.map fun tf => (mid.map fun tm => f tf.root tm.root).sum).sum)
            (IncTree.oddSumList mid C g) ≤
          carry (IncTree.pairSumList far C g) (IncTree.oddSumList mid C g) +
            ((mid.map fun tm => f h tm.root).sum +
             (mid.map fun tm => (far.map fun tf => f tm.root tf.root).sum).sum) := by
        calc
          _ ≤ carry (IncTree.pairSumList far C g +
                ((mid.map fun tm => f h tm.root).sum +
                 (far.map fun tf => (mid.map fun tm => f tm.root tf.root).sum).sum))
                (IncTree.oddSumList mid C g) := carry_mono_left (by omega)
          _ ≤ carry (IncTree.pairSumList far C g) (IncTree.oddSumList mid C g) +
                ((mid.map fun tm => f h tm.root).sum +
                 (far.map fun tf => (mid.map fun tm => f tm.root tf.root).sum).sum) :=
              carry_lipschitz_left _ _ _
          _ = _ := by rw [hZX]
      rw [h_in_eq, h_out_eq, IncBlock.increment]
      omega

  theorem incMidRoots_upper {V : Type*} [Fintype V] [DecidableEq V]
      (C g : Config V) (hguard : ∀ v, g v ≤ C v) (f : V → V → ℕ) (h : V)
      (mid far : List (IncTree V)) :
      ∀ (sub : List (IncTree V)),
      (∀ t ∈ sub, t ∈ mid) →
      IncTree.ValidList sub →
      (IncTree.vertsList mid ++ IncTree.vertsList far).Nodup →
      h ∉ (IncBlock.block mid far).verts →
      (∀ u ∈ (IncBlock.block mid far).verts, ∀ v ∈ (IncBlock.block mid far).verts, 0 < f u v → (IncBlock.block mid far).adj h u v) →
      (∀ u ∈ (IncBlock.block mid far).verts, 0 < f u h → (IncBlock.block mid far).adj h u h) →
      (∀ v ∈ (IncBlock.block mid far).verts, 0 < f h v → (IncBlock.block mid far).adj h h v) →
      (∀ v ∈ (IncBlock.block mid far).verts, g v + 2 * outgoing f v ≤ C v + incoming f v) →
      (∀ v ∈ (IncBlock.block mid far).verts, ∀ w, w ∉ (IncBlock.block mid far).verts → w ≠ h → f v w = 0 ∧ f w v = 0) →
      ∀ t ∈ sub,
        g t.root + 2 * (f t.root h + outTo (rootsList far) f t.root) ≤
          t.response C g + (f h t.root + inFrom (rootsList far) f t.root)
    | [], _, _, _, _, _, _, _, _, _, _, ht => by cases ht
    | t0 :: ts, hsub, ⟨ht0_val, hts_val⟩, hmf_nd, hnot, hsupp, hsupph1, hsupph2, hbal, hnoesc, t, ht => by
      rcases List.mem_cons.mp ht with rfl | hts
      · have htm : t ∈ mid := hsub t List.mem_cons_self
        have hdisj_mf := nodup_append_disj hmf_nd
        have ht0_sub : ∀ x ∈ t.verts, x ∈ (IncBlock.block mid far).verts := fun x hx =>
          List.mem_append_left _ (IncTree.mem_vertsList_of_mem htm x hx)
        have hrec := incTree_flow_upper C g hguard f t ht0_val
          (fun u hu v hv hp => adj_block_inside_tree hmf_nd hnot (Or.inl htm) hu hv
            (hsupp u (ht0_sub u hu) v (ht0_sub v hv) hp))
          (fun v hv _ => hbal v (ht0_sub v hv))
          (fun v hv hvne w hw => by
            by_cases hwb : w ∈ (IncBlock.block mid far).verts
            · constructor
              · by_contra hn
                exact hvne (adj_block_root_mid hmf_nd hnot htm hv hw
                  (hsupp v (ht0_sub v hv) w hwb (Nat.pos_of_ne_zero hn))).1
              · by_contra hn
                exact hvne (adj_block_root_mid hmf_nd hnot htm hv hw
                  (IncTree.adj_symm.IncBlock.adj_symm h (hsupp w hwb v (ht0_sub v hv) (Nat.pos_of_ne_zero hn)))).1
            · by_cases hwh : w = h
              · subst w
                constructor
                · by_contra hn
                  exact hvne (adj_block_root_mid hmf_nd hnot htm hv hw
                    (hsupph1 v (ht0_sub v hv) (Nat.pos_of_ne_zero hn))).1
                · by_contra hn
                  exact hvne (adj_block_root_mid hmf_nd hnot htm hv hw
                    (IncTree.adj_symm.IncBlock.adj_symm h (hsupph2 v (ht0_sub v hv) (Nat.pos_of_ne_zero hn)))).1
              · exact hnoesc v (ht0_sub v hv) w hwb hwh)
        have hbal_r := hbal t.root (ht0_sub t.root t.root_mem_verts)
        have hout_split : outgoing f t.root =
            outTo t.verts f t.root + f t.root h + outTo (rootsList far) f t.root := by
          unfold outgoing outTo
          have : ∀ w, f t.root w =
              (if w ∈ t.verts then f t.root w else 0) +
              (if w = h then f t.root w else 0) +
              (if w ∈ rootsList far then f t.root w else 0) := fun w => by
            by_cases hw1 : w ∈ t.verts
            · have hwh : w ≠ h := fun heq => hnot (heq ▸ ht0_sub w hw1)
              have hwf : w ∉ rootsList far := fun hm =>
                hdisj_mf w (IncTree.mem_vertsList_of_mem htm w hw1) (mem_vertsList_of_mem_roots hm)
              simp [hw1, hwh, hwf]
            · by_cases hwh : w = h
              · subst w
                have hwf : h ∉ rootsList far := fun hm =>
                  hnot (List.mem_append_right _ (mem_vertsList_of_mem_roots hm))
                simp [hw1, hwf]
              · by_cases hwf : w ∈ rootsList far
                · simp [hw1, hwh, hwf]
                · simp only [hw1, hwh, hwf, ite_false, add_zero]
                  by_cases hwb : w ∈ (IncBlock.block mid far).verts
                  · by_contra hn
                    have := (adj_block_root_mid hmf_nd hnot htm t.root_mem_verts hw1
                      (hsupp t.root (ht0_sub _ t.root_mem_verts) w hwb (Nat.pos_of_ne_zero hn))).2
                    exact this.elim hwh hwf
                  · exact (hnoesc t.root (ht0_sub _ t.root_mem_verts) w hwb hwh).1
          rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp
        have hin_split : incoming f t.root =
            inFrom t.verts f t.root + f h t.root + inFrom (rootsList far) f t.root := by
          unfold incoming inFrom
          have : ∀ u, f u t.root =
              (if u ∈ t.verts then f u t.root else 0) +
              (if u = h then f u t.root else 0) +
              (if u ∈ rootsList far then f u t.root else 0) := fun u => by
            by_cases hu1 : u ∈ t.verts
            · have huh : u ≠ h := fun heq => hnot (heq ▸ ht0_sub u hu1)
              have huf : u ∉ rootsList far := fun hm =>
                hdisj_mf u (IncTree.mem_vertsList_of_mem htm u hu1) (mem_vertsList_of_mem_roots hm)
              simp [hu1, huh, huf]
            · by_cases huh : u = h
              · subst u
                have huf : h ∉ rootsList far := fun hm =>
                  hnot (List.mem_append_right _ (mem_vertsList_of_mem_roots hm))
                simp [hu1, huf]
              · by_cases huf : u ∈ rootsList far
                · simp [hu1, huh, huf]
                · simp only [hu1, huh, huf, ite_false, add_zero]
                  by_cases hub : u ∈ (IncBlock.block mid far).verts
                  · by_contra hn
                    have := (adj_block_root_mid hmf_nd hnot htm t.root_mem_verts hu1
                      (IncTree.adj_symm.IncBlock.adj_symm h (hsupp u hub t.root (ht0_sub _ t.root_mem_verts) (Nat.pos_of_ne_zero hn)))).2
                    exact this.elim huh huf
                  · exact (hnoesc t.root (ht0_sub _ t.root_mem_verts) u hub huh).2
          rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp
        rw [hout_split, hin_split] at hbal_r
        rw [IncTree.response_eq_add_incOnly]
        omega
      · exact incMidRoots_upper C g hguard f h mid far ts
          (fun x hx => hsub x (List.mem_cons_of_mem t0 hx)) hts_val hmf_nd hnot
          hsupp hsupph1 hsupph2 hbal hnoesc t hts

  theorem incFarRoots_upper {V : Type*} [Fintype V] [DecidableEq V]
      (C g : Config V) (hguard : ∀ v, g v ≤ C v) (f : V → V → ℕ) (h : V)
      (mid far : List (IncTree V)) :
      ∀ (sub : List (IncTree V)),
      (∀ t ∈ sub, t ∈ far) →
      IncTree.ValidList sub →
      (IncTree.vertsList mid ++ IncTree.vertsList far).Nodup →
      h ∉ (IncBlock.block mid far).verts →
      (∀ u ∈ (IncBlock.block mid far).verts, ∀ v ∈ (IncBlock.block mid far).verts, 0 < f u v → (IncBlock.block mid far).adj h u v) →
      (∀ u ∈ (IncBlock.block mid far).verts, 0 < f u h → (IncBlock.block mid far).adj h u h) →
      (∀ v ∈ (IncBlock.block mid far).verts, 0 < f h v → (IncBlock.block mid far).adj h h v) →
      (∀ v ∈ (IncBlock.block mid far).verts, g v + 2 * outgoing f v ≤ C v + incoming f v) →
      (∀ v ∈ (IncBlock.block mid far).verts, ∀ w, w ∉ (IncBlock.block mid far).verts → w ≠ h → f v w = 0 ∧ f w v = 0) →
      ∀ t ∈ sub,
        g t.root + 2 * outTo (rootsList mid) f t.root ≤
          t.response C g + inFrom (rootsList mid) f t.root
    | [], _, _, _, _, _, _, _, _, _, _, ht => by cases ht
    | t0 :: ts, hsub, ⟨ht0_val, hts_val⟩, hmf_nd, hnot, hsupp, hsupph1, hsupph2, hbal, hnoesc, t, ht => by
      rcases List.mem_cons.mp ht with rfl | hts
      · have htf : t ∈ far := hsub t List.mem_cons_self
        have hdisj_mf := nodup_append_disj hmf_nd
        have ht0_sub : ∀ x ∈ t.verts, x ∈ (IncBlock.block mid far).verts := fun x hx =>
          List.mem_append_right _ (IncTree.mem_vertsList_of_mem htf x hx)
        have hrec := incTree_flow_upper C g hguard f t ht0_val
          (fun u hu v hv hp => adj_block_inside_tree hmf_nd hnot (Or.inr htf) hu hv
            (hsupp u (ht0_sub u hu) v (ht0_sub v hv) hp))
          (fun v hv _ => hbal v (ht0_sub v hv))
          (fun v hv hvne w hw => by
            by_cases hwb : w ∈ (IncBlock.block mid far).verts
            · constructor
              · by_contra hn
                exact hvne (adj_block_root_far hmf_nd hnot htf hv hw
                  (hsupp v (ht0_sub v hv) w hwb (Nat.pos_of_ne_zero hn))).1
              · by_contra hn
                exact hvne (adj_block_root_far hmf_nd hnot htf hv hw
                  (IncTree.adj_symm.IncBlock.adj_symm h (hsupp w hwb v (ht0_sub v hv) (Nat.pos_of_ne_zero hn)))).1
            · by_cases hwh : w = h
              · subst w
                constructor
                · by_contra hn
                  exact hvne (adj_block_root_far hmf_nd hnot htf hv hw
                    (hsupph1 v (ht0_sub v hv) (Nat.pos_of_ne_zero hn))).1
                · by_contra hn
                  exact hvne (adj_block_root_far hmf_nd hnot htf hv hw
                    (IncTree.adj_symm.IncBlock.adj_symm h (hsupph2 v (ht0_sub v hv) (Nat.pos_of_ne_zero hn)))).1
              · exact hnoesc v (ht0_sub v hv) w hwb hwh)
        have hbal_r := hbal t.root (ht0_sub t.root t.root_mem_verts)
        have hout_split : outgoing f t.root =
            outTo t.verts f t.root + outTo (rootsList mid) f t.root := by
          unfold outgoing outTo
          have : ∀ w, f t.root w =
              (if w ∈ t.verts then f t.root w else 0) +
              (if w ∈ rootsList mid then f t.root w else 0) := fun w => by
            by_cases hw1 : w ∈ t.verts
            · have hwm : w ∉ rootsList mid := fun hm =>
                hdisj_mf w (mem_vertsList_of_mem_roots hm) (IncTree.mem_vertsList_of_mem htf w hw1)
              simp [hw1, hwm]
            · by_cases hwm : w ∈ rootsList mid
              · simp [hw1, hwm]
              · simp only [hw1, hwm, ite_false, add_zero]
                by_cases hwb : w ∈ (IncBlock.block mid far).verts
                · by_contra hn
                  exact hwm (adj_block_root_far hmf_nd hnot htf t.root_mem_verts hw1
                    (hsupp t.root (ht0_sub _ t.root_mem_verts) w hwb (Nat.pos_of_ne_zero hn))).2
                · by_cases hwh : w = h
                  · subst w; by_contra hn
                    have := (adj_block_root_far hmf_nd hnot htf t.root_mem_verts hw1
                      (hsupph1 t.root (ht0_sub _ t.root_mem_verts) (Nat.pos_of_ne_zero hn))).2
                    exact hwm this
                  · exact (hnoesc t.root (ht0_sub _ t.root_mem_verts) w hwb hwh).1
          rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_add_distrib]
        have hin_split : incoming f t.root =
            inFrom t.verts f t.root + inFrom (rootsList mid) f t.root := by
          unfold incoming inFrom
          have : ∀ u, f u t.root =
              (if u ∈ t.verts then f u t.root else 0) +
              (if u ∈ rootsList mid then f u t.root else 0) := fun u => by
            by_cases hu1 : u ∈ t.verts
            · have hum : u ∉ rootsList mid := fun hm =>
                hdisj_mf u (mem_vertsList_of_mem_roots hm) (IncTree.mem_vertsList_of_mem htf u hu1)
              simp [hu1, hum]
            · by_cases hum : u ∈ rootsList mid
              · simp [hu1, hum]
              · simp only [hu1, hum, ite_false, add_zero]
                by_cases hub : u ∈ (IncBlock.block mid far).verts
                · by_contra hn
                  exact hum (adj_block_root_far hmf_nd hnot htf t.root_mem_verts hu1
                    (IncTree.adj_symm.IncBlock.adj_symm h (hsupp u hub t.root (ht0_sub _ t.root_mem_verts) (Nat.pos_of_ne_zero hn)))).2
                · by_cases huh : u = h
                  · subst u; by_contra hn
                    have := (adj_block_root_far hmf_nd hnot htf t.root_mem_verts hu1
                      (IncTree.adj_symm.IncBlock.adj_symm h (hsupph2 t.root (ht0_sub _ t.root_mem_verts) (Nat.pos_of_ne_zero hn)))).2
                    exact hum this
                  · exact (hnoesc t.root (ht0_sub _ t.root_mem_verts) u hub huh).2
          rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_add_distrib]
        rw [hout_split, hin_split] at hbal_r
        rw [IncTree.response_eq_add_incOnly]
        omega
      · exact incFarRoots_upper C g hguard f h mid far ts
          (fun x hx => hsub x (List.mem_cons_of_mem t0 hx)) hts_val hmf_nd hnot
          hsupp hsupph1 hsupph2 hbal hnoesc t hts
end

/-- Global upper bound on any graph realized by a valid rooted biclique block tree. -/
theorem incTree_guardedReach_upper {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {root : V} (T : IncTree V)
    (hreal : T.Realizes G root)
    (C g : Config V) (hguard : ∀ v, g v ≤ C v) {q : ℕ}
    (hreach : GuardedReach G C g root q) :
    q ≤ T.response C g := by
  rcases hreal with ⟨hroot, hval, hall, hadj⟩
  rcases hreach with ⟨E, hsteps, hq, hfinal⟩
  let D : Config V := fun v => if v = root then max q (g root) else g v
  have hcov : Covers G C D := ⟨E, hsteps, fun v => by
    by_cases hv : v = root
    · subst hv; simp [D]; exact ⟨hq, hfinal v⟩
    · simp [D, hv]; exact hfinal v⟩
  obtain ⟨f, hfadj, hfbal⟩ := (steps_iff_edgeSupported_integerBalance G C D).mp hcov
  have hupper := incTree_flow_upper C g hguard f T hval
    (fun u _ v _ hp => (hadj u v).mp (hfadj u v hp))
    (fun v _ hvne => by
      have hb := hfbal v
      rw [hroot] at hvne
      have hDv : D v = g v := by simp [D, hvne]
      rw [hDv] at hb; omega)
    (fun _ _ _ w hw => (hw (hall w)).elim)
  have hin_eq : inFrom T.verts f T.root = incoming f root := by
    rw [hroot]; unfold inFrom incoming; exact Finset.sum_congr rfl fun u _ => by simp [hall u]
  have hout_eq : outTo T.verts f T.root = outgoing f root := by
    rw [hroot]; unfold outTo outgoing; exact Finset.sum_congr rfl fun w _ => by simp [hall w]
  have hb_root := hfbal root
  have hDr : q ≤ D root := by simp [D]
  rw [hin_eq, hout_eq] at hupper
  rw [IncTree.response_eq_add_incOnly, hroot]
  omega

/-! ### Exact `Option ℕ` max-plus losing-capacity DP -/

def Admissible {V : Type*} (base guard : Config V) (allowed : V → Prop) (C : Config V) : Prop :=
  (∀ v, base v ≤ C v) ∧ (∀ v, guard v ≤ C v) ∧ (∀ v, ¬ allowed v → C v = base v)

def subMass {V : Type*} (vs : List V) (C : Config V) : ℕ :=
  (vs.map C).sum

mutual
  noncomputable def msgTree {V : Type*} [DecidableEq V]
      (base guard : Config V) (allowed : V → Prop) :
      IncTree V → ℕ → ℕ → Option ℕ
    | .vertex r cs, budget, q => by
      classical
      exact if q ≤ budget then
        optMaxRange (q + 1) fun c =>
          if base r ≤ c ∧ guard r ≤ c ∧ (allowed r ∨ c = base r) then
            optAdd (some c) (msgBlocks base guard allowed cs budget (q - c))
          else none
      else none

  noncomputable def msgBlocks {V : Type*} [DecidableEq V]
      (base guard : Config V) (allowed : V → Prop) :
      List (IncBlock V) → ℕ → ℕ → Option ℕ
    | [], _, rem => if rem = 0 then some 0 else none
    | b :: bs, budget, rem =>
      optMaxRange (rem + 1) fun p =>
        optAdd (msgBlock base guard allowed b budget p)
               (msgBlocks base guard allowed bs budget (rem - p))

  noncomputable def msgBlock {V : Type*} [DecidableEq V]
      (base guard : Config V) (allowed : V → Prop) :
      IncBlock V → ℕ → ℕ → Option ℕ
    | .block mid far, budget, p =>
      if p ≤ budget then
        optMaxRange (p + 1) fun S =>
          optMaxRange (mid.length + 1) fun O =>
            optMaxRange (2 * p + 2) fun K =>
              if S + carry K O = p then
                optAdd (msgMiddle base guard allowed mid p S O)
                       (msgFar base guard allowed far p K)
              else none
      else none

  noncomputable def msgMiddle {V : Type*} [DecidableEq V]
      (base guard : Config V) (allowed : V → Prop) :
      List (IncTree V) → ℕ → ℕ → ℕ → Option ℕ
    | [], _, S, O => if S = 0 ∧ O = 0 then some 0 else none
    | t :: ts, B, S, O =>
      optMaxRange (2 * B + guard t.root + 2) fun qt =>
        let pt := (qt - guard t.root) / 2
        let ot := (qt - guard t.root) % 2
        if guard t.root ≤ qt ∧ pt ≤ S ∧ ot ≤ O then
          optAdd (msgTree base guard allowed t (2 * B + guard t.root + 1) qt)
                 (msgMiddle base guard allowed ts B (S - pt) (O - ot))
        else none

  noncomputable def msgFar {V : Type*} [DecidableEq V]
      (base guard : Config V) (allowed : V → Prop) :
      List (IncTree V) → ℕ → ℕ → Option ℕ
    | [], _, K => if K = 0 then some 0 else none
    | t :: ts, B, K =>
      optMaxRange (4 * B + guard t.root + 4) fun qt =>
        let pt := (qt - guard t.root) / 2
        if guard t.root ≤ qt ∧ pt ≤ K then
          optAdd (msgTree base guard allowed t (4 * B + guard t.root + 3) qt)
                 (msgFar base guard allowed ts B (K - pt))
        else none
end

noncomputable def losingRows {V : Type*} [Fintype V] [DecidableEq V]
    (T : IncTree V) (base guard : Config V) (allowed : V → Prop) (target : ℕ) :
    Finset (Fin target) := by
  classical
  exact Finset.univ.filter fun q =>
    (msgTree base guard allowed T (target - 1) q.val).isSome

noncomputable def losingCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (T : IncTree V) (base guard : Config V) (allowed : V → Prop) (target : ℕ) :
    Option ℕ := by
  classical
  exact finiteOptionMax (losingRows T base guard allowed target)
    (fun q => (msgTree base guard allowed T (target - 1) q.val).getD 0 - mass base)

theorem losingCapacity_target_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : IncTree V) (base guard : Config V) (allowed : V → Prop) :
    losingCapacity T base guard allowed 0 = none := by
  classical
  simp [losingCapacity, losingRows, finiteOptionMax]

/-- Explicit `K_{1,1}` witness on `Fin 2` separating `some 0` from `none`. -/
def k11Tree : IncTree (Fin 2) :=
  .vertex 0 [.block [.vertex 1 []] []]

theorem k11Tree_valid : k11Tree.Valid := by
  simp [k11Tree, IncTree.Valid, IncBlock.Valid, IncTree.ValidList, IncBlock.ValidList,
        IncTree.verts, IncBlock.verts, IncTree.vertsList, IncBlock.vertsList]

theorem k11_losingCapacity_some_zero :
    losingCapacity k11Tree (fun _ => 0) (fun _ => 0) (fun _ => False) 1 = some 0 := by
  classical
  have hmsg0 : msgTree (fun _ => 0) (fun _ => 0) (fun _ => False) k11Tree 0 0 = some 0 := by
    simp [k11Tree, msgTree, msgBlocks, msgBlock, msgMiddle, msgFar, optMaxRange, optMax, optAdd, carry]
  have hrows : losingRows k11Tree (fun _ => 0) (fun _ => 0) (fun _ => False) 1 = {⟨0, by omega⟩} := by
    ext q
    have hq : q = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hq; simp [losingRows, hmsg0]
  unfold losingCapacity finiteOptionMax
  rw [hrows]
  simp [hmsg0, mass]

theorem k11_losingCapacity_none_pos_target :
    losingCapacity k11Tree (fun _ => 1) (fun _ => 0) (fun _ => True) 1 = none := by
  classical
  have hmsg0 : msgTree (fun _ => 1) (fun _ => 0) (fun _ => True) k11Tree 0 0 = none := by
    simp [k11Tree, msgTree, optMaxRange, optMax]
  have hrows : losingRows k11Tree (fun _ => 1) (fun _ => 0) (fun _ => True) 1 = ∅ := by
    ext q
    have hq : q = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hq; simp [losingRows, hmsg0]
  exact (finiteOptionMax_none_iff _ _).mpr hrows

theorem some_zero_ne_none : (some 0 : Option ℕ) ≠ none := by simp

end PaperY2.BicliqueBlockTree
