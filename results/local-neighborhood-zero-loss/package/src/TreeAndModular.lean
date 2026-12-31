import PebblingDefs

/-!
# Universal `2^{r+1}`-Modular Ball-Lift and Tree Mass-Surplus Law

This module formalizes:
1. Binary ancestry trees for pebbling deliveries (`AncTree`).
2. Soundness and completeness: `CanDeliver G C r 1 ↔ ∃ T : AncTree G r, T.leaves ≤ C`.
3. Universal `2^{r+1}`-modular ball-lift (`modular_ball_lift`) and its
   exact reachability equivalence (`modular_ball_lift_iff`), plus the
   5-to-7 lift specialization (`five_to_seven_lift`).
4. Tree mass-surplus law `f(h, m) = 2^h * (m + 1) - 2*h - 3` for arbitrary-branching
   rooted trees of height `h ≤ 2` (`tree_mass_surplus_le_two`) and single-branch paths
   of arbitrary height `h ≥ 0` (`path_mass_surplus_all_h`).
-/

namespace PaperM2

open BigOperators Finset

variable {V : Type*} [DecidableEq V]

/-! ## 1. Binary Ancestry Trees -/

/-- A binary ancestry tree rooted at `r` representing a single-pebble delivery in `G`. -/
inductive AncTree (G : SimpleGraph V) : V → Type _
  | leaf (r : V) : AncTree G r
  | node {r u : V} (hadj : G.Adj u r) (left right : AncTree G u) : AncTree G r

/-- Leaf multiset (as a configuration) of an ancestry tree. -/
def AncTree.leaves {G : SimpleGraph V} : {r : V} → AncTree G r → Config V
  | _, .leaf r => delta r 1
  | _, .node _ l r => l.leaves + r.leaves

/-- Total number of leaves in an ancestry tree. -/
def AncTree.leafCount {G : SimpleGraph V} : {r : V} → AncTree G r → ℕ
  | _, .leaf _ => 1
  | _, .node _ l r => l.leafCount + r.leafCount

lemma AncTree.mass_leaves [Fintype V] {G : SimpleGraph V} {r : V} (T : AncTree G r) :
    mass T.leaves = T.leafCount := by
  induction T with
  | leaf r => simp [AncTree.leaves, AncTree.leafCount, mass_delta]
  | node _ l r ihl ihr =>
    simp [AncTree.leaves, AncTree.leafCount, mass_add, ihl, ihr]

/-- Every ancestry tree rooted at `r` yields a legal delivery `T.leaves → 1` at `r`. -/
lemma AncTree.canDeliver {G : SimpleGraph V} {r : V} (T : AncTree G r) :
    CanDeliver G T.leaves r 1 := by
  induction T with
  | leaf r => exact ⟨delta r 1, Reach.refl _, by simp⟩
  | @node r u hadj l r' ihl ihr =>
    have h2 : CanDeliver G (l.leaves + r'.leaves) u 2 := ihl.add ihr
    rcases h2 with ⟨D, hDr, hDu⟩
    have hdu : delta u 2 ≤ D := fun x => by
      by_cases hx : x = u
      · subst hx; simpa using hDu
      · simp [delta, hx]
    exact ((canDeliver_adj_two G hadj).mono_conf hdu).of_reach hDr

/-- Complete binary ancestry tree of height `w.length` along a walk `w` from `v` to `x`. -/
def AncTree.ofWalkRev {G : SimpleGraph V} : {v x : V} → G.Walk v x → AncTree G v
  | _, _, .nil => AncTree.leaf _
  | _, _, .cons hadj rest =>
    AncTree.node hadj.symm (AncTree.ofWalkRev rest) (AncTree.ofWalkRev rest)

lemma AncTree.ofWalkRev_leaves {G : SimpleGraph V} {v x : V} (w : G.Walk v x) :
    (AncTree.ofWalkRev w).leaves = delta x (2 ^ w.length) := by
  induction w with
  | nil => simp [AncTree.ofWalkRev, AncTree.leaves]
  | cons hadj rest ih =>
    simp only [AncTree.ofWalkRev, AncTree.leaves, ih, SimpleGraph.Walk.length_cons, pow_succ]
    funext z; simp only [addConf_apply, delta]; split_ifs <;> ring

/-- A multiset of `k` disjoint ancestry trees embedded inside a configuration `C`. -/
inductive ForestIn (G : SimpleGraph V) : Config V → Config V → Prop
  | nil (C : Config V) : ForestIn G C zeroConf
  | cons {C D : Config V} {r : V} (T : AncTree G r) :
      T.leaves ≤ C → ForestIn G (C - T.leaves) D → ForestIn G C (D + delta r 1)

lemma ForestIn.le_conf {G : SimpleGraph V} {C D : Config V} (hf : ForestIn G C D) :
    ∃ W : Config V, W ≤ C :=
  ⟨zeroConf, fun _ => Nat.zero_le _⟩

/-- Track `ForestIn G C D` under a single backward step `C₁ → fire C₁ u v`. -/
lemma ForestIn.pull_fire {G : SimpleGraph V} {C₁ D : Config V} {u v : V}
    (hadj : G.Adj u v) (hu : 2 ≤ C₁ u)
    (hf : ForestIn G (fire C₁ u v) D) : ForestIn G C₁ D := by
  -- Stronger statement: given `T.leaves ≤ fire C₁ u v`, we can push one leaf at `v`
  -- back to `node hadj (leaf u) (leaf u)`!
  suffices hgen : ∀ (X : Config V) (k : ℕ),
      (∀ z, z ≠ u → z ≠ v → X z ≤ C₁ z) →
      X u + 2 * k ≤ C₁ u →
      X v ≤ C₁ v + k →
      ForestIn G X D → ForestIn G C₁ D by
    refine hgen (fire C₁ u v) 1 (fun z hzu hzv => by simp [fire, hzu, hzv])
      (by simp [fire]; omega) (by simp [fire, hadj.ne.symm]) hf
  intro X k hrest hu_bd hv_bd hf'
  clear hu hf
  induction hf' generalizing C₁ k with
  | nil _ => exact ForestIn.nil C₁
  | @cons X' D' r T hTle hrem ih =>
    -- Replace up to `m = min (T.leaves v) (max 0 (X' v - C₁ v))` leaves at `v` in `T` by `node hadj (leaf u) (leaf u)`.
    have hreplace : ∀ {w : V} (S : AncTree G w) (m : ℕ),
        ∃ S' : AncTree G w,
          (∀ z, z ≠ u → z ≠ v → S'.leaves z = S.leaves z) ∧
          S'.leaves v = S.leaves v - min (S.leaves v) m ∧
          S'.leaves u = S.leaves u + 2 * min (S.leaves v) m := by
      intro w S m
      induction S generalizing m with
      | leaf w =>
        by_cases hwv : w = v
        · subst hwv
          by_cases hm0 : m = 0
          · subst hm0; exact ⟨AncTree.leaf w, fun _ _ _ => rfl, by simp, by simp⟩
          · refine ⟨AncTree.node hadj (AncTree.leaf u) (AncTree.leaf u), ?_, ?_, ?_⟩
            · intro z hzu hzv; simp [AncTree.leaves, delta, hzu, hzv]
            · simp [AncTree.leaves, delta, hadj.ne.symm]; omega
            · simp [AncTree.leaves, delta, hadj.ne]; omega
        · exact ⟨AncTree.leaf w, fun _ _ _ => rfl,
            by simp [AncTree.leaves, delta, Ne.symm hwv],
            by simp [AncTree.leaves, delta, Ne.symm hwv]⟩
      | @node w y hadj' l r' ihl ihr =>
        let ml := min (l.leaves v) m
        let mr := m - ml
        obtain ⟨l', hlr, hlv, hlu⟩ := ihl ml
        obtain ⟨r'', hrr, hrv, hru⟩ := ihr mr
        refine ⟨AncTree.node hadj' l' r'', ?_, ?_, ?_⟩
        · intro z hzu hzv; simp only [AncTree.leaves, addConf_apply, hlr z hzu hzv, hrr z hzu hzv]
        · simp only [AncTree.leaves, addConf_apply, hlv, hrv]; omega
        · simp only [AncTree.leaves, addConf_apply, hlu, hru]; omega
    let excess : ℕ := X' v - C₁ v
    obtain ⟨T', hT'r, hT'v, hT'u⟩ := hreplace T excess
    let d : ℕ := min (T.leaves v) excess
    have hT'le : T'.leaves ≤ C₁ := by
      intro z
      by_cases hzu : z = u
      · rw [hzu, hT'u]
        have h1 := hTle u; have h2 := hTle v
        have hd_le_k : d ≤ k := by omega
        omega
      · by_cases hzv : z = v
        · rw [hzv, hT'v]
          have h1 := hTle v; omega
        · rw [hT'r z hzu hzv]; exact le_trans (hTle z) (hrest z hzu hzv)
    have hrem' := ih (C₁ := C₁ - T'.leaves) (k := k - d)
      (fun z hzu hzv => by
        simp only [subConf_apply]
        have h1 := hT'r z hzu hzv
        have h2 := hrest z hzu hzv
        rw [h1]; omega)
      (by
        simp only [subConf_apply]; rw [hT'u]
        have h1 := hTle u; have h2 := hTle v; omega)
      (by
        simp only [subConf_apply]; rw [hT'v]
        have h1 := hTle v; omega)
    exact ForestIn.cons T' hT'le hrem'

/-- Construct a `ForestIn G D D` representing every individual pebble of `D` as a leaf. -/
lemma forestIn_self [Fintype V] (G : SimpleGraph V) (D : Config V) : ForestIn G D D := by
  induction hm : mass D using Nat.strong_induction_on generalizing D with
  | _ m ih =>
    by_cases h0 : m = 0
    · subst h0
      have hz : D = zeroConf := by
        funext v
        have hle_m : D v ≤ mass D :=
          Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        simp only [zeroConf]; omega
      rw [hz]; exact ForestIn.nil _
    · have hex : ∃ v : V, 0 < D v := by
        by_contra hall; push Not at hall
        have : mass D = 0 := Finset.sum_eq_zero fun v _ => by have := hall v; omega
        omega
      rcases hex with ⟨v, hv⟩
      have hle : (AncTree.leaf (G := G) v).leaves ≤ D := by
        intro x; by_cases hx : x = v
        · subst hx; simp [AncTree.leaves, delta]; omega
        · simp [AncTree.leaves, delta, hx]
      let D' := D - (AncTree.leaf (G := G) v).leaves
      have hmD' : mass D' + 1 = mass D := by
        have := mass_sub_of_le hle
        rw [AncTree.leaves, mass_delta] at this
        exact this
      have hrem : ForestIn G D' D' := ih (mass D') (by omega) D' rfl
      have hDeq : D' + delta v 1 = D := by
        funext x; by_cases hx : x = v
        · subst hx; simp [D', AncTree.leaves, delta]; omega
        · simp [D', AncTree.leaves, delta, hx]
      have hres := ForestIn.cons (AncTree.leaf (G := G) v) hle hrem
      rwa [hDeq] at hres

lemma forestIn_extract_one {G : SimpleGraph V} {C D : Config V} {r : V}
    (hf : ForestIn G C D) (hr : 1 ≤ D r) : ∃ T : AncTree G r, T.leaves ≤ C := by
  induction hf with
  | nil _ => simp [zeroConf] at hr
  | @cons C' D' s T hTle hrem ih =>
    by_cases hrs : r = s
    · subst hrs; exact ⟨T, hTle⟩
    · have hr' : 1 ≤ D' r := by simpa [delta, hrs] using hr
      obtain ⟨T', hT'le⟩ := ih hr'
      exact ⟨T', leConf_trans hT'le (fun x => Nat.sub_le _ _)⟩

/-- Completeness of binary ancestry trees: every legal single-pebble delivery
is realized by an ancestry tree with leaf multiset `≤ C`. -/
theorem exists_ancTree_of_canDeliver [Fintype V] {G : SimpleGraph V} {C : Config V} {r : V}
    (h : CanDeliver G C r 1) : ∃ T : AncTree G r, T.leaves ≤ C := by
  rcases h with ⟨D, hr, hDr⟩
  have hfD : ForestIn G D D := forestIn_self G D
  have hpull : ∀ {X Y : Config V}, Reach G X Y → ForestIn G Y D → ForestIn G X D := by
    intro X Y hxy hy
    induction hxy with
    | refl => exact hy
    | @tail C₁ C₂ _ hs ih =>
      rcases hs with ⟨u, v, hadj, hu, rfl⟩
      exact ih (hy.pull_fire hadj hu)
  exact forestIn_extract_one (hpull hr hfD) hDr

/-! ## 2. Universal `2^{r+1}`-Modular Ball-Lift -/

/-- A subtree `S` is `C`-replacement-minimal if `S.leaves ≤ C` and no ancestry
tree with the same root and dominated leaf multiset has strictly fewer leaves. -/
def AncTree.IsMinIn [Fintype V] {G : SimpleGraph V} (C : Config V) {w : V} (S : AncTree G w) : Prop :=
  S.leaves ≤ C ∧ ∀ S' : AncTree G w, S'.leaves ≤ S.leaves → S.leafCount ≤ S'.leafCount

lemma AncTree.IsMinIn.left [Fintype V] {G : SimpleGraph V} {C : Config V} {w u : V}
    {hadj : G.Adj u w} {l r : AncTree G u} (h : (AncTree.node hadj l r).IsMinIn C) :
    l.IsMinIn C := by
  refine ⟨leConf_trans (fun z => Nat.le_add_right _ _) h.1, fun l' hl' => ?_⟩
  have hle : (AncTree.node hadj l' r).leaves ≤ (AncTree.node hadj l r).leaves :=
    fun z => Nat.add_le_add_right (hl' z) _
  have := h.2 (AncTree.node hadj l' r) hle
  simp only [AncTree.leafCount] at this; omega

lemma AncTree.IsMinIn.right [Fintype V] {G : SimpleGraph V} {C : Config V} {w u : V}
    {hadj : G.Adj u w} {l r : AncTree G u} (h : (AncTree.node hadj l r).IsMinIn C) :
    r.IsMinIn C := by
  refine ⟨leConf_trans (fun z => Nat.le_add_left _ _) h.1, fun r' hr' => ?_⟩
  have hle : (AncTree.node hadj l r').leaves ≤ (AncTree.node hadj l r).leaves :=
    fun z => Nat.add_le_add_left (hr' z) _
  have := h.2 (AncTree.node hadj l r') hle
  simp only [AncTree.leafCount] at this; omega

lemma AncTree.ofWalkRev_leafCount {G : SimpleGraph V} {v x : V} (w : G.Walk v x) :
    (AncTree.ofWalkRev w).leafCount = 2 ^ w.length := by
  induction w with
  | nil => simp [AncTree.ofWalkRev, AncTree.leafCount]
  | cons hadj rest ih =>
    simp [AncTree.ofWalkRev, AncTree.leafCount, ih, pow_succ]; ring

lemma AncTree.leafCount_pos {G : SimpleGraph V} {w : V} (S : AncTree G w) :
    1 ≤ S.leafCount := by
  induction S with
  | leaf _ => simp [AncTree.leafCount]
  | node _ _ _ ihl ihr => simp [AncTree.leafCount]; omega

/-- Every non-leaf ancestry tree whose leaves are `≤ 1` outside `x` has at least one leaf at `x`. -/
lemma AncTree.exists_x_leaf_of_node {G : SimpleGraph V} {x : V} {C : Config V}
    (hle1 : ∀ v, v ≠ x → C v ≤ 1) {w : V} {S : AncTree G w}
    (hSle : S.leaves ≤ C)
    (hnode : ∃ (u : V) (h : G.Adj u w) (l r : AncTree G u), S = AncTree.node h l r) :
    1 ≤ S.leaves x := by
  induction S with
  | leaf _ => rcases hnode with ⟨_, _, _, _, h⟩; cases h
  | @node w u hadj l r ihl ihr =>
    cases l with
    | leaf _ =>
      cases r with
      | leaf _ =>
        have h2 : 2 ≤ C u := by
          have := hSle u; simp [AncTree.leaves, delta] at this; omega
        have hux : u = x := by
          by_contra hne; have := hle1 u hne; omega
        subst hux; simp [AncTree.leaves, delta]
      | node h1 l1 r1 =>
        have hih := ihr (leConf_trans (fun z => Nat.le_add_left _ _) hSle) ⟨_, h1, l1, r1, rfl⟩
        simp only [AncTree.leaves, addConf_apply]
        exact le_trans hih (Nat.le_add_left _ _)
    | node h1 l1 r1 =>
      have hih := ihl (leConf_trans (fun z => Nat.le_add_right _ _) hSle) ⟨_, h1, l1, r1, rfl⟩
      simp only [AncTree.leaves, addConf_apply]
      exact le_trans hih (Nat.le_add_right _ _)

/-- Ball-Subtree Rigidity Claim `𝒫_j` for `C`-minimal ancestry trees. -/
lemma ancTree_ball_rigidity [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {x : V} {r : ℕ} {C : Config V}
    (hball : ∀ v, 1 ≤ G.dist x v → G.dist x v ≤ r → C v = 0)
    (hle1 : ∀ v, v ≠ x → C v ≤ 1) :
    ∀ j, j ≤ r → ∀ {w : V} (S : AncTree G w), S.IsMinIn C →
      G.dist x w = j → S.leaves = delta x (2 ^ j) := by
  have htri : ∀ {a b : V}, G.Adj a b → G.dist x b ≤ G.dist x a + 1 := by
    intro a b hadj
    rcases hconn.exists_walk_length_eq_dist x a with ⟨w, hw⟩
    exact le_trans (G.dist_le (w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)))
      (by simp [hw])
  intro j
  induction j with
  | zero =>
    intro _ w S hS hd0
    have hwx : w = x := ((hconn.dist_eq_zero_iff).mp hd0).symm
    subst hwx
    cases S with
    | leaf _ => simp [AncTree.leaves]
    | @node _ u hadj l r =>
      have hx1 : 1 ≤ (AncTree.node hadj l r).leaves w :=
        AncTree.exists_x_leaf_of_node hle1 hS.1 ⟨u, hadj, l, r, rfl⟩
      have hdx : (AncTree.leaf (G := G) w).leaves ≤ (AncTree.node hadj l r).leaves := by
        intro z; by_cases hz : z = w
        · subst hz; simp [AncTree.leaves, delta]; exact hx1
        · simp [AncTree.leaves, delta, hz]
      have hmin := hS.2 (AncTree.leaf w) hdx
      have hl := l.leafCount_pos; have hr := r.leafCount_pos
      simp [AncTree.leafCount] at hmin; omega
  | succ j ih =>
    intro hjr w S hS hdw
    -- Helper: any `C`-minimal subtree rooted at `v` with `dist(x, v) ≥ j + 1` and
    -- at least one leaf at `x` must have at least `2^(j + 1)` leaves at `x`.
    have hge_pow : ∀ {v : V} (T : AncTree G v), T.IsMinIn C →
        j + 1 ≤ G.dist x v → 1 ≤ T.leaves x → 2 ^ (j + 1) ≤ T.leaves x := by
      intro v T hT hdv hTx
      induction T with
      | leaf a =>
        have hax : x ≠ a := fun h => by subst h; simp at hdv
        have : (AncTree.leaf (G := G) a).leaves x = 0 := by simp [AncTree.leaves, delta, hax]
        omega
      | @node v u hadj l r ihl ihr =>
        by_cases hdu : G.dist x u ≤ j
        · have hdu_eq : G.dist x u = j := by have := htri hadj; omega
          have hl_eq := ih (by omega) l hT.left hdu_eq
          have hr_eq := ih (by omega) r hT.right hdu_eq
          simp only [AncTree.leaves, addConf_apply, hl_eq, hr_eq, delta_self, pow_succ]
          omega
        · have hdu_ge : j + 1 ≤ G.dist x u := by omega
          simp only [AncTree.leaves, addConf_apply] at hTx ⊢
          by_cases hlx : 1 ≤ l.leaves x
          · have := ihl hT.left hdu_ge hlx; omega
          · have hrx : 1 ≤ r.leaves x := by omega
            have := ihr hT.right hdu_ge hrx; omega
    -- `S` cannot be a leaf because `C w = 0` (`1 ≤ dist(x, w) ≤ r`).
    have hx_ge1 : 1 ≤ S.leaves x := by
      cases S with
      | leaf _ =>
        have h1 : 1 ≤ C w := by have := hS.1 w; simpa [AncTree.leaves] using this
        have h0 : C w = 0 := hball w (by omega) (by omega)
        omega
      | node hadj l r => exact AncTree.exists_x_leaf_of_node hle1 hS.1 ⟨_, hadj, l, r, rfl⟩
    have hx_ge_pow : 2 ^ (j + 1) ≤ S.leaves x := hge_pow S hS (by omega) hx_ge1
    rcases hconn.exists_walk_length_eq_dist x w with ⟨walk, hwalk⟩
    let Sstar := AncTree.ofWalkRev walk.reverse
    have hSstar_leaves : Sstar.leaves = delta x (2 ^ (j + 1)) := by
      simp [Sstar, AncTree.ofWalkRev_leaves, hwalk, hdw]
    have hSstar_count : Sstar.leafCount = 2 ^ (j + 1) := by
      simp [Sstar, AncTree.ofWalkRev_leafCount, hwalk, hdw]
    have hSstar_le : Sstar.leaves ≤ S.leaves := by
      rw [hSstar_leaves]; intro z; by_cases hz : z = x
      · subst hz; simp [delta]; exact hx_ge_pow
      · simp [delta, hz]
    have hmass_le : mass S.leaves ≤ 2 ^ (j + 1) := by
      rw [S.mass_leaves, ← hSstar_count]; exact hS.2 Sstar hSstar_le
    funext z
    by_cases hz : z = x
    · subst hz
      have hterm : S.leaves z ≤ mass S.leaves :=
        Finset.single_le_sum (f := fun v => S.leaves v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
      simp [delta]; omega
    · simp only [delta_ne hz]
      have hpair : S.leaves x + S.leaves z ≤ mass S.leaves := by
        have hsub : ({x, z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset (f := fun v => S.leaves v) hsub
        rwa [Finset.sum_pair (Ne.symm hz)] at this
      omega

/-- Universal `2^{r+1}`-Modular Ball-Lift:
if `C = 0` on `B_r(x) \ {x}`, `C ≤ 1` outside `x`, and `G.dist x root > r`,
then every minimum-mass winning substock `W ≤ C` satisfies `2^(r + 1) ∣ W x`. -/
theorem modular_ball_lift [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (root x : V) (r : ℕ) (hdist : r < G.dist x root)
    (C : Config V)
    (hball : ∀ v, 1 ≤ G.dist x v → G.dist x v ≤ r → C v = 0)
    (hle1 : ∀ v, v ≠ x → C v ≤ 1)
    (W : Config V) (hWle : W ≤ C) (hWwin : CanDeliver G W root 1)
    (hWmin : ∀ W' : Config V, W' ≤ C → CanDeliver G W' root 1 → mass W ≤ mass W') :
    2 ^ (r + 1) ∣ W x := by
  obtain ⟨T, hTle⟩ := exists_ancTree_of_canDeliver hWwin
  have hTeq : T.leaves = W := by
    apply leConf_antisymm hTle
    by_contra hnot
    have hex : ∃ v : V, T.leaves v < W v := by
      by_contra hall; push Not at hall
      exact hnot fun v => hall v
    rcases hex with ⟨v, hv⟩
    have hlt : mass T.leaves < mass W :=
      Finset.sum_lt_sum (fun u _ => hTle u) ⟨v, Finset.mem_univ v, hv⟩
    have := hWmin T.leaves (leConf_trans hTle hWle) T.canDeliver
    omega
  have hTmin : T.IsMinIn C := by
    refine ⟨leConf_trans hTle hWle, fun T' hT'le => ?_⟩
    rw [← T.mass_leaves, ← T'.mass_leaves, hTeq]
    exact hWmin T'.leaves (leConf_trans hT'le (leConf_trans hTle hWle)) T'.canDeliver
  have htri : ∀ {a b : V}, G.Adj a b → G.dist x b ≤ G.dist x a + 1 := by
    intro a b hadj
    rcases hconn.exists_walk_length_eq_dist x a with ⟨w, hw⟩
    exact le_trans (G.dist_le (w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)))
      (by simp [hw])
  have hdiv : ∀ {w : V} (S : AncTree G w), S.IsMinIn C → r < G.dist x w →
      2 ^ (r + 1) ∣ S.leaves x := by
    intro w S hS hdw
    induction S with
    | leaf a =>
      have hax : x ≠ a := fun h => by subst h; simp at hdw
      simp [AncTree.leaves, delta, hax]
    | @node w u hadj l r' ihl ihr =>
      by_cases hdu : G.dist x u ≤ r
      · have hdu_eq : G.dist x u = r := by have := htri hadj; omega
        have hl_eq := ancTree_ball_rigidity hconn hball hle1 r le_rfl l hS.left hdu_eq
        have hr_eq := ancTree_ball_rigidity hconn hball hle1 r le_rfl r' hS.right hdu_eq
        simp only [AncTree.leaves, addConf_apply, hl_eq, hr_eq, delta_self]
        rw [show 2 ^ r + 2 ^ r = 2 ^ (r + 1) by rw [pow_succ]; ring]
      · simp only [AncTree.leaves, addConf_apply]
        exact dvd_add (ihl hS.left (by omega)) (ihr hS.right (by omega))
  rw [← hTeq]
  exact hdiv T hTmin hdist

/-- Exact reachability equivalence from the universal `2^{r+1}`-modular ball-lift:
for all `k ≥ 1` and `0 ≤ t < 2^{r+1}`,
`h_root(k·2^{r+1} e_x + C₀) = 0 ↔ h_root((k·2^{r+1} + t) e_x + C₀) = 0`. -/
theorem modular_ball_lift_iff [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (root x : V) (r : ℕ) (hdist : r < G.dist x root)
    (C₀ : Config V)
    (hball : ∀ v, 1 ≤ G.dist x v → G.dist x v ≤ r → C₀ v = 0)
    (hle1 : ∀ v, v ≠ x → C₀ v ≤ 1)
    (hC0x : C₀ x = 0)
    (k t : ℕ) (ht : t < 2 ^ (r + 1)) :
    ¬ CanDeliver G (delta x (k * 2 ^ (r + 1)) + C₀) root 1 ↔
    ¬ CanDeliver G (delta x (k * 2 ^ (r + 1) + t) + C₀) root 1 := by
  let C_hi := delta x (k * 2 ^ (r + 1) + t) + C₀
  let C_lo := delta x (k * 2 ^ (r + 1)) + C₀
  constructor
  · intro hfail_lo hwin_hi
    -- Pick a minimum-mass winning substock `W ≤ C_hi`.
    have hex_min : ∃ W : Config V, W ≤ C_hi ∧ CanDeliver G W root 1 ∧
        ∀ W' : Config V, W' ≤ C_hi → CanDeliver G W' root 1 → mass W ≤ mass W' := by
      let P : ℕ → Prop := fun m => ∃ W : Config V, W ≤ C_hi ∧ CanDeliver G W root 1 ∧ mass W = m
      classical
      have hex_m : ∃ m, P m := ⟨mass C_hi, C_hi, leConf_refl _, hwin_hi, rfl⟩
      let m0 := Nat.find hex_m
      obtain ⟨W, hWle, hWwin, hWm⟩ := Nat.find_spec hex_m
      refine ⟨W, hWle, hWwin, fun W' hW'le hW'win => ?_⟩
      rw [hWm]; exact Nat.find_min' hex_m ⟨W', hW'le, hW'win, rfl⟩
    obtain ⟨W, hWle, hWwin, hWmin⟩ := hex_min
    have hdvd : 2 ^ (r + 1) ∣ W x :=
      modular_ball_lift G hconn root x r hdist C_hi
        (fun v h1 h2 => by
          have hvx : v ≠ x := fun h => by subst h; simp at h1
          simp [C_hi, delta, hvx, hball v h1 h2])
        (fun v hvx => by simp [C_hi, delta, hvx, hle1 v hvx])
        W hWle hWwin hWmin
    have hWx_le : W x ≤ k * 2 ^ (r + 1) + t := by
      have := hWle x; simp [C_hi, delta, hC0x] at this; exact this
    have hWx_lo : W x ≤ k * 2 ^ (r + 1) := by
      rcases hdvd with ⟨q, hq⟩
      have hpos : 0 < 2 ^ (r + 1) := Nat.two_pow_pos _
      rw [hq] at hWx_le ⊢
      have hq_le : q ≤ k := by nlinarith
      nlinarith
    have hWle_lo : W ≤ C_lo := by
      intro v; by_cases hv : v = x
      · subst hv; simp [C_lo, delta, hC0x]; exact hWx_lo
      · have := hWle v; simpa [C_hi, C_lo, delta, hv] using this
    exact hfail_lo (hWwin.mono_conf hWle_lo)
  · intro hfail_hi hwin_lo
    have hle : C_lo ≤ C_hi := fun v => by
      by_cases hv : v = x
      · subst hv; simp [C_lo, C_hi, delta]
      · simp [C_lo, C_hi, delta, hv]
    exact hfail_hi (hwin_lo.mono_conf hle)

/-- The 5-to-7 lift: specialization of `modular_ball_lift_iff` to `r = 1, k = 1, t ∈ {0..3}`. -/
theorem five_to_seven_lift [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (root x : V) (hdist : 2 ≤ G.dist x root)
    (C₀ : Config V)
    (hN1 : ∀ v, G.Adj x v → C₀ v = 0)
    (hle1 : ∀ v, v ≠ x → C₀ v ≤ 1)
    (hC0x : C₀ x = 0)
    (t : ℕ) (ht : t ≤ 3) :
    ¬ CanDeliver G (delta x 4 + C₀) root 1 ↔
    ¬ CanDeliver G (delta x (4 + t) + C₀) root 1 := by
  have := modular_ball_lift_iff G hconn root x 1 (by omega) C₀
    (fun v h1 h2 => by
      have hd1 : G.dist x v = 1 := by omega
      exact hN1 v ((SimpleGraph.dist_eq_one_iff_adj).mp hd1))
    hle1 hC0x 1 t (by norm_num; omega)
  simpa using this

/-! ## 3. Tree Mass-Surplus Law `f(h, m) = 2^h * (m + 1) - 2*h - 3` -/

/-- Inductive rooted tree with an explicit pebble count at each vertex. -/
inductive PebTree : Type
  | node (pebbles : ℕ) (children : List PebTree) : PebTree

/-- Order `|V(T)|` of a rooted tree. -/
def PebTree.order : PebTree → ℕ
  | .node _ cs => 1 + (cs.map PebTree.order).sum

/-- Total pebble mass `|B|_T|` on a rooted tree. -/
def PebTree.mass : PebTree → ℕ
  | .node p cs => p + (cs.map PebTree.mass).sum

/-- Height of a rooted tree (`0` for a single vertex). -/
def PebTree.height : PebTree → ℕ
  | .node _ cs => (cs.map (fun c => c.height + 1)).foldr max 0

/-- Maximum greedy root harvest on a rooted tree. -/
def PebTree.rootHarvest : PebTree → ℕ
  | .node p cs => p + (cs.map (fun c => c.rootHarvest / 2)).sum

lemma PebTree.child_height_lt {p : ℕ} {cs : List PebTree} {c : PebTree} (hc : c ∈ cs) :
    c.height + 1 ≤ (PebTree.node p cs).height := by
  simp only [PebTree.height]
  induction cs with
  | nil => simp at hc
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | hl
    · exact le_max_left _ _
    · exact le_trans (ih hl) (le_max_right _ _)

/-- Universal integer form of the tree mass-surplus law for arbitrary branching
at height `h ≤ 2`:
`|B|_T| - 2|V(T)| ≤ 2^h * (m + 1) - 2*h - 3` whenever `T.rootHarvest ≤ m`. -/
theorem tree_mass_surplus_le_two (T : PebTree) (h m : ℕ)
    (hh_le : h ≤ 2) (hm : 1 ≤ m) (hht : T.height ≤ h) (hharv : T.rootHarvest ≤ m) :
    (T.mass : ℤ) - 2 * (T.order : ℤ) ≤ (2 ^ h : ℤ) * ((m : ℤ) + 1) - 2 * (h : ℤ) - 3 := by
  induction hn : T.order using Nat.strong_induction_on generalizing T h m with
  | _ k ih =>
    cases T with
    | node p cs =>
      simp only [PebTree.mass, PebTree.order, PebTree.rootHarvest] at hharv hn ⊢
      by_cases hh0 : h = 0
      · subst hh0
        have hcs : cs = [] := by
          cases cs with
          | nil => rfl
          | cons c rest =>
            have := PebTree.child_height_lt (p := p) (cs := c :: rest) (c := c) (by simp)
            omega
        subst hcs; simp; omega
      · have hconst : (2 ^ h : ℤ) - 2 * (h : ℤ) - 1 = -1 := by
          have : h = 1 ∨ h = 2 := by omega
          rcases this with rfl | rfl <;> norm_num
        have hpow_ge1 : (1 : ℤ) ≤ (2 ^ h : ℤ) := by
          have : 1 ≤ 2 ^ h := Nat.one_le_two_pow; exact_mod_cast this
        have hsum_cs : ∀ (l : List PebTree),
            (∀ c ∈ l, c.height + 1 ≤ h) →
            (∀ c ∈ l, c.order < k) →
            ((l.map PebTree.mass).sum : ℤ) - 2 * ((l.map PebTree.order).sum : ℤ) ≤
              (2 ^ h : ℤ) * (((l.map (fun c => c.rootHarvest / 2)).sum : ℕ) : ℤ) - (l.length : ℤ) := by
          intro l hcl hord
          induction l with
          | nil => simp
          | cons c rest ihl =>
            have hc_ht := hcl c (by simp)
            have hc_lt := hord c (by simp)
            have hcm := ih c.order hc_lt c (h - 1) (2 * (c.rootHarvest / 2) + 1)
              (by omega) (by omega) (by omega) (by omega) rfl
            have hpow : (2 ^ h : ℤ) = 2 * (2 ^ (h - 1) : ℤ) := by
              conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
              push_cast; ring
            have hh' : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
            have ha' : ((2 * (c.rootHarvest / 2) + 1 : ℕ) : ℤ) =
                2 * (((c.rootHarvest / 2 : ℕ) : ℤ)) + 1 := by
              rw [Nat.cast_add, Nat.cast_mul]; norm_num
            rw [hh', ha'] at hcm
            have hrest := ihl (fun x hx => hcl x (by simp [hx]))
              (fun x hx => hord x (by simp [hx]))
            simp only [List.map_cons, List.sum_cons, List.length_cons,
              Nat.cast_add, Nat.cast_one]
            have hpow' : (2 ^ (h - 1) : ℤ) * (2 * ↑(c.rootHarvest / 2) + 1 + 1) - 2 * (↑h - 1) - 3 =
                (2 ^ h : ℤ) * ↑(c.rootHarvest / 2) - 1 := by
              have : h = 1 ∨ h = 2 := by omega
              rcases this with rfl | rfl <;> norm_num <;> ring
            rw [hpow'] at hcm
            linarith
        have hord_lt : ∀ c ∈ cs, c.order < k := by
          have hle_sum : ∀ (l : List PebTree) (c : PebTree), c ∈ l →
              c.order ≤ (l.map PebTree.order).sum := by
            intro l c hc
            induction l with
            | nil => simp at hc
            | cons a rest ihl =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hc with rfl | hl
              · omega
              · have := ihl hl; omega
          intro c hc
          have := hle_sum cs c hc
          omega
        have hcs_bd := hsum_cs cs
          (fun c hc => le_trans (PebTree.child_height_lt hc) hht) hord_lt
        have hharv_z : (p : ℤ) + (((cs.map (fun c => c.rootHarvest / 2)).sum : ℕ) : ℤ) ≤ (m : ℤ) := by
          exact_mod_cast hharv
        by_cases hlen : cs.length = 0
        · have hnil : cs = [] := List.eq_nil_of_length_eq_zero hlen
          subst hnil
          simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.cast_zero] at hharv_z hn ⊢
          have : h = 1 ∨ h = 2 := by omega
          rcases this with rfl | rfl <;> norm_num at hharv_z ⊢ <;> omega
        · have hlen1 : (1 : ℤ) ≤ (cs.length : ℤ) := by omega
          have hn_z : (k : ℤ) = 1 + ((cs.map PebTree.order).sum : ℤ) := by
            have := congr_arg (Nat.cast (R := ℤ)) hn
            simpa only [Nat.cast_add, Nat.cast_one] using this.symm
          have : h = 1 ∨ h = 2 := by omega
          rcases this with rfl | rfl <;> norm_num at hharv_z hcs_bd hn_z ⊢ <;> linarith

/-- Construct a single-branch path tree from a list of vertex pebble counts. -/
def mkPath : List ℕ → PebTree
  | [] => PebTree.node 0 []
  | [p] => PebTree.node p []
  | p :: ps => PebTree.node p [mkPath ps]

/-- Single-branch path of height `h` with root harvest `≤ m` satisfies the exact
mass-surplus law `|B|_P| - 2|V(P)| ≤ 2^h * (m + 1) - 2*h - 3` for ALL `h ≥ 0`. -/
theorem path_mass_surplus_all_h (ps : List ℕ) (hne : ps ≠ []) (m : ℕ)
    (hharv : (mkPath ps).rootHarvest ≤ m) :
    ((mkPath ps).mass : ℤ) - 2 * ((mkPath ps).order : ℤ) ≤
      (2 ^ (ps.length - 1) : ℤ) * ((m : ℤ) + 1) - 2 * ((ps.length - 1 : ℕ) : ℤ) - 3 := by
  induction ps generalizing m with
  | nil => exact (hne rfl).elim
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [mkPath, PebTree.rootHarvest, PebTree.mass, PebTree.order,
        List.map_nil, List.sum_nil, List.length_singleton, Nat.sub_self, pow_zero] at hharv ⊢
      push_cast; omega
    | cons q rest' =>
      have hne' : q :: rest' ≠ [] := List.cons_ne_nil _ _
      simp only [mkPath, PebTree.rootHarvest, PebTree.mass, PebTree.order,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hharv ⊢
      have hsub := ih hne' (2 * ((mkPath (q :: rest')).rootHarvest / 2) + 1) (by omega)
      have hlen : (p :: q :: rest').length - 1 = (q :: rest').length - 1 + 1 := by simp
      rw [hlen, pow_succ]
      push_cast at hsub ⊢
      have hp_le : (p : ℤ) + ((mkPath (q :: rest')).rootHarvest / 2 : ℕ) ≤ (m : ℤ) := by
        exact_mod_cast hharv
      have hpow_ge : (1 : ℤ) ≤ (2 ^ ((q :: rest').length - 1) : ℤ) := by
        have : 1 ≤ 2 ^ ((q :: rest').length - 1) := Nat.one_le_two_pow; exact_mod_cast this
      nlinarith

end PaperM2
