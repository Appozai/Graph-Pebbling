import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! Core operational pebbling, finite configurations, and labelled rooted-tree
harvests over Mathlib `SimpleGraph`. -/

namespace PaperT3

universe u
variable {V : Type u}

/-- A pebble configuration assigning a nonnegative integer stock to each vertex. -/
abbrev Config (V : Type u) := V → ℕ

/-- Total mass of a configuration on a finite vertex set. -/
def mass [Fintype V] (C : Config V) : ℕ := ∑ v ∈ Finset.univ, C v

/-- Occupied support of a configuration. -/
def support [Fintype V] [DecidableEq V] (C : Config V) : Finset V :=
  Finset.univ.filter fun v => 0 < C v

theorem mem_support_iff [Fintype V] [DecidableEq V] (C : Config V) (v : V) :
    v ∈ support C ↔ 0 < C v := by
  simp [support]

/-- One legal adjacent pebbling move removes two pebbles at `u` and adds one at `v`. -/
inductive PebblingStep (G : SimpleGraph V) : Config V → Config V → Prop where
  | move (u v : V) (C C' : Config V) (adj : G.Adj u v) (stock : 2 ≤ C u)
      (source : C' u = C u - 2) (target : C' v = C v + 1)
      (other : ∀ w, w ≠ u → w ≠ v → C' w = C w) : PebblingStep G C C'

/-- Finite reflexive-transitive legal execution. -/
inductive Steps (G : SimpleGraph V) : Config V → Config V → Prop where
  | refl (C : Config V) : Steps G C C
  | step {C D E : Config V} : PebblingStep G C D → Steps G D E → Steps G C E

/-- At least `k` pebbles can be delivered to `r` by legal moves. -/
def CanReachK (G : SimpleGraph V) (C : Config V) (r : V) (k : ℕ) : Prop :=
  ∃ D, Steps G C D ∧ k ≤ D r

/-- Total coordinate update for firing one pebble from `u` to `v`. -/
def stepUpdate [DecidableEq V] (C : Config V) (u v : V) : Config V :=
  fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w

theorem adj_ne (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : u ≠ v :=
  G.ne_of_adj h

theorem stepUpdate_source [DecidableEq V] (C : Config V) (u v : V) :
    stepUpdate C u v u = C u - 2 := by
  simp [stepUpdate]

theorem stepUpdate_target [DecidableEq V] (C : Config V) {u v : V} (h : u ≠ v) :
    stepUpdate C u v v = C v + 1 := by
  simp [stepUpdate, h.symm]

theorem stepUpdate_other [DecidableEq V] (C : Config V) {u v w : V}
    (hu : w ≠ u) (hv : w ≠ v) : stepUpdate C u v w = C w := by
  simp [stepUpdate, hu, hv]

theorem stepUpdate_legal [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    {u v : V} (adj : G.Adj u v) (stock : 2 ≤ C u) :
    PebblingStep G C (stepUpdate C u v) :=
  PebblingStep.move u v C _ adj stock (stepUpdate_source C u v)
    (stepUpdate_target C (adj_ne G adj)) (fun _ hu hv => stepUpdate_other C hu hv)

theorem Steps.trans {G : SimpleGraph V} {C D E : Config V}
    (first : Steps G C D) (rest : Steps G D E) : Steps G C E := by
  induction first with
  | refl => exact rest
  | step h _ ih => exact Steps.step h (ih rest)

theorem Steps.single {G : SimpleGraph V} {C D : Config V}
    (h : PebblingStep G C D) : Steps G C D :=
  Steps.step h (Steps.refl D)

/-! ### Finite vertex-labelled rooted trees and forests -/

namespace Trees

mutual
  inductive RootedTree (V : Type u) where
    | node (vertex : V) (children : RootedForest V) : RootedTree V
  inductive RootedForest (V : Type u) where
    | nil : RootedForest V
    | cons (head : RootedTree V) (tail : RootedForest V) : RootedForest V
end

mutual
  def treeRoot : RootedTree V → V
    | .node v _ => v
  def forestRoots : RootedForest V → List V
    | .nil => []
    | .cons t ts => treeRoot t :: forestRoots ts
  def treeVertices : RootedTree V → List V
    | .node v fs => v :: forestVertices fs
  def forestVertices : RootedForest V → List V
    | .nil => []
    | .cons t ts => treeVertices t ++ forestVertices ts
end

-- Validity records genuine graph edges and pairwise vertex disjointness.
mutual
  inductive TreeValid {V : Type u} (G : SimpleGraph V) : RootedTree V → Prop where
    | node (v : V) (kids : RootedForest V)
        (hKids : ForestValid G v kids)
        (hFresh : v ∉ forestVertices kids)
        (hRootsNodup : (forestRoots kids).Nodup)
        (hEdges : ∀ child, child ∈ forestRoots kids → G.Adj child v) :
        TreeValid G (.node v kids)
  inductive ForestValid {V : Type u} (G : SimpleGraph V) :
      V → RootedForest V → Prop where
    | nil (parent : V) : ForestValid G parent .nil
    | cons (parent : V) (t : RootedTree V) (ts : RootedForest V)
        (hTree : TreeValid G t)
        (hEdge : G.Adj (treeRoot t) parent)
        (hParentFresh : parent ∉ forestVertices (.cons t ts))
        (hRest : ForestValid G parent ts)
        (hDisjoint : ∀ v, v ∈ treeVertices t → v ∉ forestVertices ts) :
        ForestValid G parent (.cons t ts)
end

mutual
  theorem treeVertices_nodup_of_valid {G : SimpleGraph V} :
      ∀ t : RootedTree V, TreeValid G t → (treeVertices t).Nodup
    | .node v kids, .node _ _ hKids hFresh _ _ => by
        simp only [treeVertices, List.nodup_cons]
        exact ⟨hFresh, forestVertices_nodup_of_valid v kids hKids⟩

  theorem forestVertices_nodup_of_valid {G : SimpleGraph V} :
      ∀ (parent : V) (fs : RootedForest V),
        ForestValid G parent fs → (forestVertices fs).Nodup
    | _, .nil, .nil _ => by simp [forestVertices]
    | parent, .cons t ts, .cons _ _ _ ht _ _ htail hdisjoint => by
        have htNodup := treeVertices_nodup_of_valid t ht
        have htailNodup := forestVertices_nodup_of_valid parent ts htail
        apply List.nodup_append.mpr
        refine ⟨htNodup, htailNodup, ?_⟩
        intro a ha b hb hab
        subst b
        exact hdisjoint a ha hb
end

/-- Structural floor-half, deleting all available pairs. -/
def floorHalf : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => floorHalf n + 1

theorem floorHalf_eq_div_two (n : ℕ) : floorHalf n = n / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih =>
      change floorHalf n + 1 = (n + 2) / 2
      rw [ih]
      omega

theorem floorHalf_add_two (n : ℕ) : floorHalf (n + 2) = floorHalf n + 1 := rfl

theorem floorHalf_lower_bound : ∀ n, 2 * floorHalf n ≤ n
  | 0 => Nat.le_refl 0
  | 1 => Nat.le_succ 0
  | n + 2 => by
      change 2 * (floorHalf n + 1) ≤ n + 2
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (floorHalf_lower_bound n) 2

/-- Result of repeatedly firing one directed edge `n` times. -/
def bulkTransferState [DecidableEq V] (C : Config V) (u v : V) : ℕ → Config V
  | 0 => C
  | n + 1 => stepUpdate (bulkTransferState C u v n) u v

theorem bulkTransfer_nat_sub_sub (a b c : ℕ) : a - b - c = a - (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.sub_succ, Nat.add_succ, Nat.sub_succ, ih]

theorem bulkTransfer_donor_stock [DecidableEq V] (C : Config V) (u v : V)
    (n : ℕ) : bulkTransferState C u v n u = C u - 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [bulkTransferState, stepUpdate_source, ih, Nat.mul_succ]
      exact bulkTransfer_nat_sub_sub (C u) (2 * n) 2

theorem bulkTransfer_receiver_stock [DecidableEq V] (G : SimpleGraph V)
    (C : Config V) (u v : V) (n : ℕ) (hadj : G.Adj u v) :
    bulkTransferState C u v n v = C v + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [bulkTransferState, stepUpdate_target _ (adj_ne G hadj), ih]
      exact (Nat.add_succ _ _).symm

theorem bulkTransfer_other_stock [DecidableEq V] (C : Config V) (u v w : V)
    (n : ℕ) (hu : w ≠ u) (hv : w ≠ v) :
    bulkTransferState C u v n w = C w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bulkTransferState, stepUpdate_other, ih] <;> assumption

theorem bulkTransfer_steps [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    (u v : V) (n : ℕ) (hadj : G.Adj u v) (hstock : 2 * n ≤ C u) :
    Steps G C (bulkTransferState C u v n) := by
  induction n with
  | zero => exact Steps.refl C
  | succ n ih =>
      have hprior : 2 * n ≤ C u := by omega
      have hbefore : 2 ≤ bulkTransferState C u v n u := by
        rw [bulkTransfer_donor_stock]
        omega
      have hprev := ih hprior
      have hstep := stepUpdate_legal G (bulkTransferState C u v n) hadj hbefore
      simpa [bulkTransferState] using Steps.trans hprev (Steps.single hstep)

/-- Execute all floor-half firings from a donor to its adjacent parent. -/
def harvestEdge [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    (u v : V) : Config V := bulkTransferState C u v (floorHalf (C u))

theorem harvestEdge_receiver [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    (u v : V) (hadj : G.Adj u v) :
    harvestEdge G C u v v = C v + floorHalf (C u) :=
  bulkTransfer_receiver_stock G C u v (floorHalf (C u)) hadj

theorem harvestEdge_other [DecidableEq V] (_G : SimpleGraph V) (C : Config V)
    (u v w : V) (hu : w ≠ u) (hv : w ≠ v) :
    harvestEdge _G C u v w = C w :=
  bulkTransfer_other_stock C u v w (floorHalf (C u)) hu hv

theorem harvestEdge_steps [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    (u v : V) (hadj : G.Adj u v) : Steps G C (harvestEdge G C u v) :=
  bulkTransfer_steps G C u v (floorHalf (C u)) hadj (floorHalf_lower_bound (C u))

mutual
  def harvestForestState [DecidableEq V] (G : SimpleGraph V) (C : Config V) :
      RootedForest V → Config V
    | .nil => C
    | .cons t ts => harvestForestState G (harvestTreeState G C t) ts
  def harvestTreeState [DecidableEq V] (G : SimpleGraph V) (C : Config V) :
      RootedTree V → Config V
    | .node root kids => starHarvestState G (harvestForestState G C kids)
        root (forestRoots kids)
  def starHarvestState [DecidableEq V] (G : SimpleGraph V) (C : Config V)
      (root : V) : List V → Config V
    | [] => C
    | child :: rest => starHarvestState G (harvestEdge G C child root) root rest
end

def starHarvestCount (C : Config V) (children : List V) : ℕ :=
  (children.map fun v => floorHalf (C v)).sum

theorem list_sum_map_congr {α : Type u} (xs : List α) (f g : α → ℕ)
    (h : ∀ x, x ∈ xs → f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h x List.mem_cons_self]
      apply congrArg (fun n => g x + n)
      apply ih
      intro y hy
      exact h y (List.mem_cons_of_mem x hy)

theorem starHarvest_steps [DecidableEq V] (G : SimpleGraph V) (root : V) :
    ∀ (children : List V) (C : Config V),
      (∀ child, child ∈ children → G.Adj child root) →
      Steps G C (starHarvestState G C root children)
  | [], C, _ => Steps.refl C
  | child :: rest, C, hadj => by
      let after := harvestEdge G C child root
      have hfirst := harvestEdge_steps G C child root (hadj child List.mem_cons_self)
      have hrest : ∀ x, x ∈ rest → G.Adj x root :=
        fun x hx => hadj x (List.mem_cons_of_mem _ hx)
      have htail := starHarvest_steps G root rest after hrest
      exact Steps.trans hfirst htail

theorem starHarvest_root_stock [DecidableEq V] (G : SimpleGraph V) (root : V) :
    ∀ (children : List V) (C : Config V), children.Nodup →
      (∀ child, child ∈ children → G.Adj child root) →
      starHarvestState G C root children root = C root + starHarvestCount C children
  | [], C, _, _ => rfl
  | child :: rest, C, hnd, hadj => by
      cases hnd with
      | cons hnot htail =>
          let after := harvestEdge G C child root
          have hrest : ∀ x, x ∈ rest → G.Adj x root :=
            fun x hx => hadj x (List.mem_cons_of_mem _ hx)
          have hsum : starHarvestCount after rest = starHarvestCount C rest := by
            unfold starHarvestCount
            apply list_sum_map_congr
            intro x hx
            have hxchild : x ≠ child := (hnot x hx).symm
            have hxroot : x ≠ root := adj_ne G (hrest x hx)
            exact congrArg floorHalf (harvestEdge_other G C child root x hxchild hxroot)
          have htailRoot := starHarvest_root_stock G root rest after htail hrest
          have hroot := harvestEdge_receiver G C child root (hadj child List.mem_cons_self)
          calc
            starHarvestState G C root (child :: rest) root =
                starHarvestState G after root rest root := rfl
            _ = after root + starHarvestCount after rest := htailRoot
            _ = (C root + floorHalf (C child)) + starHarvestCount C rest := by
              dsimp [after]
              rw [hroot, hsum]
            _ = C root + starHarvestCount C (child :: rest) := by
              simp [starHarvestCount, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem starHarvest_other_stock [DecidableEq V] (G : SimpleGraph V) (root : V) :
    ∀ (children : List V) (C : Config V),
      (∀ child, child ∈ children → G.Adj child root) →
      ∀ w, w ∉ children → w ≠ root → starHarvestState G C root children w = C w
  | [], C, _, w, _, _ => rfl
  | child :: rest, C, hadj, w, hnot, hwroot => by
      have hchild : child ≠ w := by
        intro h
        apply hnot
        subst w
        exact List.mem_cons_self
      have hrest : w ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
      have hadjRest : ∀ x, x ∈ rest → G.Adj x root :=
        fun x hx => hadj x (List.mem_cons_of_mem _ hx)
      calc
        starHarvestState G C root (child :: rest) w =
            starHarvestState G (harvestEdge G C child root) root rest w := rfl
        _ = harvestEdge G C child root w :=
          starHarvest_other_stock G root rest (harvestEdge G C child root)
            hadjRest w hrest hwroot
        _ = C w := harvestEdge_other G C child root w hchild.symm hwroot

theorem tree_root_mem : ∀ t : RootedTree V, treeRoot t ∈ treeVertices t
  | .node _ _ => List.mem_cons_self

theorem forest_root_mem : ∀ fs : RootedForest V, ∀ v,
    v ∈ forestRoots fs → v ∈ forestVertices fs
  | .nil, _, h => by cases h
  | .cons t ts, v, h => by
      cases h with
      | head => exact List.mem_append_left _ (tree_root_mem t)
      | tail _ ht => exact List.mem_append_right _ (forest_root_mem ts v ht)

mutual
  theorem harvestForest_steps_frame [DecidableEq V] (G : SimpleGraph V) :
      ∀ (fs : RootedForest V) (C : Config V) (parent : V),
        ForestValid G parent fs →
        Steps G C (harvestForestState G C fs) ∧
          (∀ v, v ∉ forestVertices fs → harvestForestState G C fs v = C v)
    | .nil, C, _, _ => ⟨Steps.refl C, by intro v _; rfl⟩
    | .cons t ts, C, parent, hv => by
        cases hv with
        | cons _ _ _ ht _ _ htail _ =>
            have rt := harvestTree_steps_frame G t C ht
            have rs := harvestForest_steps_frame G ts (harvestTreeState G C t) parent htail
            refine ⟨Steps.trans rt.1 rs.1, ?_⟩
            intro v hvout
            have hnotT : v ∉ treeVertices t := fun hm => hvout (List.mem_append_left _ hm)
            have hnotS : v ∉ forestVertices ts := fun hm => hvout (List.mem_append_right _ hm)
            calc
              harvestForestState G C (.cons t ts) v =
                  harvestForestState G (harvestTreeState G C t) ts v := rfl
              _ = harvestTreeState G C t v := rs.2 v hnotS
              _ = C v := rt.2 v hnotT
  theorem harvestTree_steps_frame [DecidableEq V] (G : SimpleGraph V) :
      ∀ (t : RootedTree V) (C : Config V), TreeValid G t →
        Steps G C (harvestTreeState G C t) ∧
          (∀ v, v ∉ treeVertices t → harvestTreeState G C t v = C v)
    | .node root kids, C, hv => by
        cases hv with
        | node _ _ hkids _ _ hadj =>
            have fr := harvestForest_steps_frame G kids C root hkids
            have st := starHarvest_steps G root (forestRoots kids)
              (harvestForestState G C kids) hadj
            refine ⟨Steps.trans fr.1 st, ?_⟩
            intro v hvout
            have hvroot : v ≠ root := by
              intro heq
              apply hvout
              subst v
              exact List.mem_cons_self
            have hvkids : v ∉ forestVertices kids :=
              fun hm => hvout (List.mem_cons_of_mem _ hm)
            have hs := starHarvest_other_stock G root (forestRoots kids)
              (harvestForestState G C kids) hadj v
              (fun hm => hvkids (forest_root_mem kids v hm)) hvroot
            calc
              harvestTreeState G C (.node root kids) v =
                  starHarvestState G (harvestForestState G C kids) root
                    (forestRoots kids) v := rfl
              _ = harvestForestState G C kids v := hs
              _ = C v := fr.2 v hvkids
end

mutual
  def greedyTreeStock (C : Config V) : RootedTree V → ℕ
    | .node root kids => C root + greedyForestGain C kids
  def greedyForestGain (C : Config V) : RootedForest V → ℕ
    | .nil => 0
    | .cons t ts => floorHalf (greedyTreeStock C t) + greedyForestGain C ts
end

mutual
  theorem greedyTreeStock_congr (C D : Config V) :
      ∀ t : RootedTree V, (∀ v, v ∈ treeVertices t → C v = D v) →
        greedyTreeStock C t = greedyTreeStock D t
    | .node root kids, h => by
        have hroot : C root = D root := h root List.mem_cons_self
        have hk : ∀ v, v ∈ forestVertices kids → C v = D v :=
          fun v hv => h v (List.mem_cons_of_mem _ hv)
        change C root + greedyForestGain C kids = D root + greedyForestGain D kids
        rw [hroot, greedyForestGain_congr C D kids hk]
  theorem greedyForestGain_congr (C D : Config V) :
      ∀ fs : RootedForest V, (∀ v, v ∈ forestVertices fs → C v = D v) →
        greedyForestGain C fs = greedyForestGain D fs
    | .nil, _ => rfl
    | .cons t ts, h => by
        have ht : ∀ v, v ∈ treeVertices t → C v = D v :=
          fun v hv => h v (List.mem_append_left _ hv)
        have hs : ∀ v, v ∈ forestVertices ts → C v = D v :=
          fun v hv => h v (List.mem_append_right _ hv)
        change floorHalf (greedyTreeStock C t) + greedyForestGain C ts =
          floorHalf (greedyTreeStock D t) + greedyForestGain D ts
        rw [greedyTreeStock_congr C D t ht, greedyForestGain_congr C D ts hs]
end

mutual
  theorem harvestForest_stock_exact [DecidableEq V] (G : SimpleGraph V) :
      ∀ (fs : RootedForest V) (C : Config V) (parent : V),
        ForestValid G parent fs →
        harvestForestState G C fs parent = C parent ∧
          starHarvestCount (harvestForestState G C fs) (forestRoots fs) =
            greedyForestGain C fs
    | .nil, C, parent, _ => ⟨rfl, rfl⟩
    | .cons t ts, C, parent, hvalid => by
        cases hvalid with
        | cons _ _ _ ht _ hparent htail hdisj =>
            let afterHead := harvestTreeState G C t
            let afterAll := harvestForestState G afterHead ts
            have tr := harvestTree_steps_frame G t C ht
            have tailFrame := harvestForest_steps_frame G ts afterHead parent htail
            have tailExact := harvestForest_stock_exact G ts afterHead parent htail
            have hparentOutside : parent ∉ treeVertices t :=
              fun hm => hparent (List.mem_append_left _ hm)
            have hheadRootOutside : treeRoot t ∉ forestVertices ts :=
              fun hm => hdisj (treeRoot t) (tree_root_mem t) hm
            have hParentHead : afterHead parent = C parent := tr.2 parent hparentOutside
            have hRootHead : afterHead (treeRoot t) = greedyTreeStock C t :=
              harvestTree_stock_exact G t C ht
            have hRootAll : afterAll (treeRoot t) = greedyTreeStock C t := by
              calc
                afterAll (treeRoot t) = afterHead (treeRoot t) :=
                  tailFrame.2 _ hheadRootOutside
                _ = greedyTreeStock C t := hRootHead
            have htailAgree : ∀ v, v ∈ forestVertices ts → afterHead v = C v :=
              fun v hv => tr.2 v (fun hmem => hdisj v hmem hv)
            have hgainTail : greedyForestGain afterHead ts = greedyForestGain C ts :=
              greedyForestGain_congr afterHead C ts htailAgree
            constructor
            · calc
                harvestForestState G C (.cons t ts) parent = afterAll parent := rfl
                _ = afterHead parent := tailExact.1
                _ = C parent := hParentHead
            · change floorHalf (afterAll (treeRoot t)) +
                starHarvestCount afterAll (forestRoots ts) =
                  floorHalf (greedyTreeStock C t) + greedyForestGain C ts
              rw [hRootAll, tailExact.2, hgainTail]
  theorem harvestTree_stock_exact [DecidableEq V] (G : SimpleGraph V) :
      ∀ (t : RootedTree V) (C : Config V), TreeValid G t →
        harvestTreeState G C t (treeRoot t) = greedyTreeStock C t
    | .node root kids, C, hvalid => by
        cases hvalid with
        | node _ _ hkids _ hnd hadj =>
            have fr := harvestForest_stock_exact G kids C root hkids
            have hs := starHarvest_root_stock G root (forestRoots kids)
              (harvestForestState G C kids) hnd hadj
            calc
              harvestTreeState G C (.node root kids) root =
                  starHarvestState G (harvestForestState G C kids) root
                    (forestRoots kids) root := rfl
              _ = harvestForestState G C kids root +
                    starHarvestCount (harvestForestState G C kids) (forestRoots kids) := hs
              _ = C root + greedyForestGain C kids := by rw [fr.1, fr.2]
              _ = greedyTreeStock C (.node root kids) := rfl
end

/-! ### Directed child-to-parent executions and exact tree maximum -/

namespace DirectedOptimality

inductive ForestContains : RootedForest V → RootedTree V → Prop where
  | head (t : RootedTree V) (ts : RootedForest V) : ForestContains (.cons t ts) t
  | tail (t : RootedTree V) (ts : RootedForest V) {s : RootedTree V}
      (h : ForestContains ts s) : ForestContains (.cons t ts) s

/-- Physical child-to-parent arcs, including arcs nested inside child subtrees. -/
inductive TreeArc : RootedTree V → V → V → Prop where
  | parent {root : V} {kids : RootedForest V} {child : RootedTree V}
      (contains : ForestContains kids child) :
      TreeArc (.node root kids) (treeRoot child) root
  | inner {root : V} {kids : RootedForest V} {child : RootedTree V} {u v : V}
      (contains : ForestContains kids child) (arc : TreeArc child u v) :
      TreeArc (.node root kids) u v

theorem forestContains_root_mem {fs : RootedForest V} {t : RootedTree V}
    (h : ForestContains fs t) : treeRoot t ∈ forestRoots fs := by
  induction h with
  | head => simp [forestRoots]
  | tail _ _ _ ih => simp [forestRoots, ih]

theorem forestContains_support {fs : RootedForest V} {t : RootedTree V}
    (h : ForestContains fs t) : ∀ v, v ∈ treeVertices t → v ∈ forestVertices fs := by
  induction h with
  | head => intro v hv; exact List.mem_append_left _ hv
  | tail _ _ _ ih => intro v hv; exact List.mem_append_right _ (ih v hv)

theorem forestValid_contains_tree {G : SimpleGraph V} {parent : V}
    {fs : RootedForest V} {t : RootedTree V}
    (valid : ForestValid G parent fs) (contains : ForestContains fs t) : TreeValid G t := by
  induction contains with
  | head => cases valid with | cons _ _ _ ht _ _ _ _ => exact ht
  | tail _ _ _ ih => cases valid with | cons _ _ _ _ _ _ hr _ => exact ih hr

theorem treeArc_adj (G : SimpleGraph V) {t : RootedTree V}
    (valid : TreeValid G t) {u v : V} (arc : TreeArc t u v) : G.Adj u v := by
  induction arc with
  | parent contains =>
      cases valid with
      | node _ _ hKids _ _ hEdges =>
        exact hEdges _ (forestContains_root_mem contains)
  | inner contains _ ih =>
      cases valid with
      | node _ _ hKids _ _ _ =>
        exact ih (forestValid_contains_tree hKids contains)

theorem treeArc_source_mem {t : RootedTree V} {u v : V} (arc : TreeArc t u v) :
    u ∈ treeVertices t := by
  induction arc with
  | parent contains =>
      exact List.mem_cons_of_mem _ (forest_root_mem _ _ (forestContains_root_mem contains))
  | inner contains _ ih =>
      exact List.mem_cons_of_mem _ (forestContains_support contains _ ih)

theorem treeArc_target_mem {t : RootedTree V} {u v : V} (arc : TreeArc t u v) :
    v ∈ treeVertices t := by
  induction arc with
  | parent _ => exact tree_root_mem _
  | inner contains _ ih =>
      exact List.mem_cons_of_mem _ (forestContains_support contains _ ih)

theorem forestValid_parent_outside {G : SimpleGraph V} {parent : V}
    {fs : RootedForest V} {t : RootedTree V}
    (valid : ForestValid G parent fs) (contains : ForestContains fs t) :
    parent ∉ treeVertices t := by
  induction contains with
  | head _ _ =>
      cases valid with
      | cons _ _ _ _ _ hParent _ _ => exact fun h => hParent (List.mem_append_left _ h)
  | tail _ _ _ ih =>
      cases valid with
      | cons _ _ _ _ _ _ hRest _ => exact ih hRest

theorem greedyTreeStock_source_drop [DecidableEq V] (G : SimpleGraph V)
    (C : Config V) (z : V) (t : RootedTree V) (valid : TreeValid G t)
    (hTarget : z ∉ treeVertices t) (hStock : 2 ≤ C (treeRoot t)) :
    greedyTreeStock (stepUpdate C (treeRoot t) z) t + 2 = greedyTreeStock C t := by
  cases t with
  | node root kids =>
      cases valid with
      | node _ _ _ hFresh _ _ =>
        have hAgree : ∀ x, x ∈ forestVertices kids →
            stepUpdate C root z x = C x := by
          intro x hx
          apply stepUpdate_other
          · intro heq; exact hFresh (heq ▸ hx)
          · intro heq; apply hTarget; subst x; exact List.mem_cons_of_mem root hx
        have hGain := greedyForestGain_congr (stepUpdate C root z) C kids hAgree
        change stepUpdate C root z root +
          greedyForestGain (stepUpdate C root z) kids + 2 =
            C root + greedyForestGain C kids
        rw [stepUpdate_source, hGain]
        have hStock' : 2 ≤ C root := hStock
        omega

theorem greedyForestGain_replaceTree [DecidableEq V] (G : SimpleGraph V)
    {parent : V} {fs : RootedForest V} {t : RootedTree V}
    (valid : ForestValid G parent fs) (contains : ForestContains fs t)
    (C D : Config V) (hStock : greedyTreeStock C t = greedyTreeStock D t)
    (hOutside : ∀ v, v ∈ forestVertices fs → v ∉ treeVertices t → C v = D v) :
    greedyForestGain C fs = greedyForestGain D fs := by
  induction contains generalizing C D with
  | head t ts =>
      cases valid with
      | cons _ _ _ _ _ _ _ hDisjoint =>
        have hTailAgree : ∀ v, v ∈ forestVertices ts → C v = D v :=
          fun v hv => hOutside v (List.mem_append_right _ hv) (fun hmem => hDisjoint v hmem hv)
        change floorHalf (greedyTreeStock C t) + greedyForestGain C ts =
          floorHalf (greedyTreeStock D t) + greedyForestGain D ts
        rw [hStock, greedyForestGain_congr C D ts hTailAgree]
  | @tail t ts child contains ih =>
      cases valid with
      | cons _ _ _ _ _ _ hTail hDisjoint =>
        have hHeadAgree : ∀ v, v ∈ treeVertices t → C v = D v :=
          fun v hv => hOutside v (List.mem_append_left _ hv)
            (fun hmem => hDisjoint v hv (forestContains_support contains v hmem))
        have hHeadStock := greedyTreeStock_congr C D t hHeadAgree
        have hTailOutside : ∀ v, v ∈ forestVertices ts →
            v ∉ treeVertices child → C v = D v :=
          fun v hv hnot => hOutside v (List.mem_append_right _ hv) hnot
        have hTailStock := ih hTail C D hStock hTailOutside
        change floorHalf (greedyTreeStock C t) + greedyForestGain C ts =
          floorHalf (greedyTreeStock D t) + greedyForestGain D ts
        rw [hHeadStock, hTailStock]

theorem greedyForestGain_replaceTree_drop [DecidableEq V] (G : SimpleGraph V)
    {parent : V} {fs : RootedForest V} {t : RootedTree V}
    (valid : ForestValid G parent fs) (contains : ForestContains fs t)
    (C D : Config V) (hDrop : greedyTreeStock D t + 2 = greedyTreeStock C t)
    (hOutside : ∀ v, v ∈ forestVertices fs → v ∉ treeVertices t → C v = D v) :
    greedyForestGain D fs + 1 = greedyForestGain C fs := by
  induction contains generalizing C D with
  | head t ts =>
      cases valid with
      | cons _ _ _ _ _ _ _ hDisjoint =>
        have hTailAgree : ∀ v, v ∈ forestVertices ts → C v = D v :=
          fun v hv => hOutside v (List.mem_append_right _ hv) (fun hmem => hDisjoint v hmem hv)
        have hFloor : floorHalf (greedyTreeStock C t) =
            floorHalf (greedyTreeStock D t) + 1 := by
          rw [← hDrop, floorHalf_add_two]
        change floorHalf (greedyTreeStock D t) + greedyForestGain D ts + 1 =
          floorHalf (greedyTreeStock C t) + greedyForestGain C ts
        rw [hFloor, greedyForestGain_congr C D ts hTailAgree]
        omega
  | @tail t ts child contains ih =>
      cases valid with
      | cons _ _ _ _ _ _ hTail hDisjoint =>
        have hHeadAgree : ∀ v, v ∈ treeVertices t → C v = D v :=
          fun v hv => hOutside v (List.mem_append_left _ hv)
            (fun hmem => hDisjoint v hv (forestContains_support contains v hmem))
        have hHeadStock := greedyTreeStock_congr C D t hHeadAgree
        have hTailOutside : ∀ v, v ∈ forestVertices ts →
            v ∉ treeVertices child → C v = D v :=
          fun v hv hnot => hOutside v (List.mem_append_right _ hv) hnot
        have hTailDrop := ih hTail C D hDrop hTailOutside
        change floorHalf (greedyTreeStock D t) + greedyForestGain D ts + 1 =
          floorHalf (greedyTreeStock C t) + greedyForestGain C ts
        rw [hHeadStock]
        calc
          floorHalf (greedyTreeStock D t) + greedyForestGain D ts + 1 =
              floorHalf (greedyTreeStock D t) + (greedyForestGain D ts + 1) := by omega
          _ = floorHalf (greedyTreeStock D t) + greedyForestGain C ts := by rw [hTailDrop]

theorem greedyTreeStock_preserved_move [DecidableEq V] (G : SimpleGraph V)
    {t : RootedTree V} (valid : TreeValid G t) {u v : V}
    (arc : TreeArc t u v) (C : Config V) (hStock : 2 ≤ C u) :
    greedyTreeStock (stepUpdate C u v) t = greedyTreeStock C t := by
  induction arc generalizing C with
  | @parent root kids child contains =>
      cases valid with
      | node _ _ hKids hFresh _ hEdges =>
        have hChildValid := forestValid_contains_tree hKids contains
        have hParentOut := forestValid_parent_outside hKids contains
        have hDrop := greedyTreeStock_source_drop G C root child hChildValid hParentOut hStock
        have hOutside : ∀ x, x ∈ forestVertices kids → x ∉ treeVertices child →
            C x = stepUpdate C (treeRoot child) root x := by
          intro x hxForest hx
          have hxs : x ≠ treeRoot child := fun heq => hx (heq ▸ tree_root_mem child)
          have hxt : x ≠ root := fun heq => hFresh (heq ▸ hxForest)
          rw [stepUpdate_other C hxs hxt]
        have hGain := greedyForestGain_replaceTree_drop G hKids contains C
          (stepUpdate C (treeRoot child) root) hDrop hOutside
        have hAdj := hEdges _ (forestContains_root_mem contains)
        have hRoot := stepUpdate_target C (adj_ne G hAdj)
        change stepUpdate C (treeRoot child) root root +
          greedyForestGain (stepUpdate C (treeRoot child) root) kids =
            C root + greedyForestGain C kids
        rw [hRoot]
        calc
          (C root + 1) + greedyForestGain (stepUpdate C (treeRoot child) root) kids =
              C root + (greedyForestGain (stepUpdate C (treeRoot child) root) kids + 1) := by omega
          _ = C root + greedyForestGain C kids := by rw [hGain]
  | @inner root kids child u v contains childArc ih =>
      cases valid with
      | node _ _ hKids hFresh _ _ =>
        have hChildValid := forestValid_contains_tree hKids contains
        have hChildStock := ih hChildValid C hStock
        have hOutside : ∀ x, x ∈ forestVertices kids → x ∉ treeVertices child →
            C x = stepUpdate C u v x := by
          intro x _ hx
          have hxu : x ≠ u := fun heq => hx (heq ▸ treeArc_source_mem childArc)
          have hxv : x ≠ v := fun heq => hx (heq ▸ treeArc_target_mem childArc)
          rw [stepUpdate_other C hxu hxv]
        have hGain := greedyForestGain_replaceTree G hKids contains C
          (stepUpdate C u v) hChildStock.symm hOutside
        have hRoot : stepUpdate C u v root = C root := by
          have hrootu : root ≠ u :=
            fun heq => hFresh (heq ▸ forestContains_support contains _ (treeArc_source_mem childArc))
          have hrootv : root ≠ v :=
            fun heq => hFresh (heq ▸ forestContains_support contains _ (treeArc_target_mem childArc))
          exact stepUpdate_other C hrootu hrootv
        change stepUpdate C u v root +
          greedyForestGain (stepUpdate C u v) kids = C root + greedyForestGain C kids
        rw [hRoot, hGain]

/-- A rooted-tree execution recording each permitted child-to-parent arc. -/
inductive DirectedTreeSteps [DecidableEq V] (G : SimpleGraph V) (t : RootedTree V)
    (valid : TreeValid G t) : Config V → Config V → Prop where
  | refl (C : Config V) : DirectedTreeSteps G t valid C C
  | step {C E : Config V} {u v : V}
      (arc : TreeArc t u v) (stock : 2 ≤ C u)
      (rest : DirectedTreeSteps G t valid (stepUpdate C u v) E) :
      DirectedTreeSteps G t valid C E

theorem DirectedTreeSteps.toSteps [DecidableEq V] {G : SimpleGraph V} {t : RootedTree V}
    {valid : TreeValid G t} {C D : Config V}
    (h : DirectedTreeSteps G t valid C D) : Steps G C D := by
  induction h with
  | refl C => exact Steps.refl C
  | @step C _ u v arc stock _ ih =>
      exact Steps.step (stepUpdate_legal G C (treeArc_adj G valid arc) stock) ih

theorem DirectedTreeSteps.trans [DecidableEq V] {G : SimpleGraph V} {t : RootedTree V}
    {valid : TreeValid G t} {C D E : Config V}
    (h₁ : DirectedTreeSteps G t valid C D)
    (h₂ : DirectedTreeSteps G t valid D E) : DirectedTreeSteps G t valid C E := by
  induction h₁ with
  | refl => exact h₂
  | step arc stock _ ih => exact .step arc stock (ih h₂)

theorem DirectedTreeSteps.transferInitial [DecidableEq V] {G : SimpleGraph V} {t : RootedTree V}
    {valid : TreeValid G t} {C D E : Config V}
    (h : DirectedTreeSteps G t valid C E)
    (hag : ∀ v, v ∈ treeVertices t → C v = D v) :
    ∃ E', DirectedTreeSteps G t valid D E' ∧
      ∀ v, v ∈ treeVertices t → E v = E' v := by
  induction h generalizing D with
  | refl _ => exact ⟨D, .refl D, fun v hv => hag v hv⟩
  | @step C _ u v arc stock _ ih =>
      have hu : u ∈ treeVertices t := treeArc_source_mem arc
      have hv : v ∈ treeVertices t := treeArc_target_mem arc
      have hstock : 2 ≤ D u := by rw [← hag u hu]; exact stock
      have hnext : ∀ x, x ∈ treeVertices t →
          stepUpdate C u v x = stepUpdate D u v x := by
        intro x hx
        have hne : u ≠ v := adj_ne G (treeArc_adj G valid arc)
        by_cases hxu : x = u
        · subst x; simp [stepUpdate_source, hag u hu]
        · by_cases hxv : x = v
          · subst x; simp [stepUpdate_target, hne, hag v hv]
          · rw [stepUpdate_other C hxu hxv, stepUpdate_other D hxu hxv, hag x hx]
      obtain ⟨E', hE', hfinal⟩ := ih hnext
      exact ⟨E', .step arc hstock hE', hfinal⟩

theorem bulkTransfer_directed [DecidableEq V] (G : SimpleGraph V)
    {t : RootedTree V} (valid : TreeValid G t) {u v : V}
    (arc : TreeArc t u v) (C : Config V) :
    ∀ n, 2 * n ≤ C u →
      DirectedTreeSteps G t valid C (bulkTransferState C u v n)
  | 0, _ => .refl C
  | n + 1, hstock => by
      let before := bulkTransferState C u v n
      have hRun := bulkTransfer_directed G valid arc C n (by omega)
      have hEnough : 2 ≤ bulkTransferState C u v n u := by
        rw [bulkTransfer_donor_stock]; omega
      have hlast : DirectedTreeSteps G t valid before (stepUpdate before u v) :=
        .step arc hEnough (.refl _)
      simpa [before, bulkTransferState] using hRun.trans hlast

theorem harvestEdge_directed [DecidableEq V] (G : SimpleGraph V)
    {t : RootedTree V} (valid : TreeValid G t) {u v : V}
    (arc : TreeArc t u v) (C : Config V) :
    DirectedTreeSteps G t valid C (harvestEdge G C u v) :=
  bulkTransfer_directed G valid arc C _ (floorHalf_lower_bound (C u))

theorem starHarvest_directed [DecidableEq V] (G : SimpleGraph V)
    {t : RootedTree V} (valid : TreeValid G t) (root : V) :
    ∀ (children : List V) (C : Config V),
      (∀ child, child ∈ children → TreeArc t child root) →
      DirectedTreeSteps G t valid C (starHarvestState G C root children)
  | [], C, _ => .refl C
  | child :: rest, C, harcs => by
      let after := harvestEdge G C child root
      have first := harvestEdge_directed G valid (harcs child List.mem_cons_self) C
      have tail := starHarvest_directed G valid root rest after
        (fun x hx => harcs x (List.mem_cons_of_mem child hx))
      simpa [after, starHarvestState] using first.trans tail

theorem forestRoots_contains : ∀ (fs : RootedForest V) (v : V),
    v ∈ forestRoots fs → ∃ t, ForestContains fs t ∧ treeRoot t = v
  | .nil, _, h => by cases h
  | .cons t ts, v, h => by
      simp only [forestRoots, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨t, ForestContains.head t ts, h.symm⟩
      · rcases forestRoots_contains ts v h with ⟨s, hs, hroot⟩
        exact ⟨s, ForestContains.tail t ts hs, hroot⟩

theorem DirectedTreeSteps.mapArc [DecidableEq V] {G : SimpleGraph V}
    {inner outer : RootedTree V} {innerValid : TreeValid G inner}
    {outerValid : TreeValid G outer} {C D : Config V}
    (map : ∀ {u v}, TreeArc inner u v → TreeArc outer u v)
    (h : DirectedTreeSteps G inner innerValid C D) :
    DirectedTreeSteps G outer outerValid C D := by
  induction h with
  | refl C => exact .refl C
  | step arc stock _ ih => exact .step (map arc) stock ih

mutual
  theorem harvestForest_within [DecidableEq V] (G : SimpleGraph V)
      (outer : RootedTree V) (outerValid : TreeValid G outer)
      (parent : V) : ∀ (fs : RootedForest V),
        ForestValid G parent fs →
        (∀ {sub u v}, ForestContains fs sub → TreeArc sub u v → TreeArc outer u v) →
        (C : Config V) →
        DirectedTreeSteps G outer outerValid C (harvestForestState G C fs)
    | .nil, _, _, C => .refl C
    | .cons t ts, .cons _ _ _ ht _ _ htail _, embed, C => by
        let afterHead := harvestTreeState G C t
        have headTrace := harvestTree_directed G t ht C
        have headInOuter : DirectedTreeSteps G outer outerValid C afterHead :=
          DirectedTreeSteps.mapArc (innerValid := ht) (outerValid := outerValid)
            (fun arc => embed (ForestContains.head t ts) arc) headTrace
        have tailTrace := harvestForest_within G outer outerValid parent ts htail
          (fun contains arc => embed (ForestContains.tail t ts contains) arc) afterHead
        simpa [afterHead, harvestForestState] using headInOuter.trans tailTrace

  theorem harvestTree_directed [DecidableEq V] (G : SimpleGraph V) :
      ∀ (t : RootedTree V) (valid : TreeValid G t) (C : Config V),
        DirectedTreeSteps G t valid C (harvestTreeState G C t)
    | .node root kids, .node _ _ hKids hFresh hNodup hEdges, C => by
        let outer := RootedTree.node root kids
        have outerValid : TreeValid G outer := .node root kids hKids hFresh hNodup hEdges
        have forestTrace := harvestForest_within G outer outerValid root kids hKids
          (fun contains arc => TreeArc.inner contains arc) C
        have rootArcs : ∀ child, child ∈ forestRoots kids → TreeArc outer child root := by
          intro child hm
          obtain ⟨sub, contains, hroot⟩ := forestRoots_contains kids child hm
          subst child
          exact TreeArc.parent contains
        have starTrace := starHarvest_directed G outerValid root
          (forestRoots kids) (harvestForestState G C kids) rootArcs
        simpa [outer, harvestTreeState] using forestTrace.trans starTrace
end

theorem DirectedTreeSteps.greedyTreeStock_eq [DecidableEq V] {G : SimpleGraph V}
    {t : RootedTree V} {valid : TreeValid G t} {C D : Config V}
    (h : DirectedTreeSteps G t valid C D) :
    greedyTreeStock D t = greedyTreeStock C t := by
  induction h with
  | refl => rfl
  | @step _ _ _ _ arc stock _ ih =>
      rw [ih, greedyTreeStock_preserved_move G valid arc _ stock]

theorem root_le_greedyTreeStock (C : Config V) (t : RootedTree V) :
    C (treeRoot t) ≤ greedyTreeStock C t := by
  cases t with
  | node _ _ => exact Nat.le_add_right _ _

theorem DirectedTreeSteps.root_stock_bound [DecidableEq V] {G : SimpleGraph V}
    {t : RootedTree V} {valid : TreeValid G t} {C D : Config V}
    (h : DirectedTreeSteps G t valid C D) :
    D (treeRoot t) ≤ greedyTreeStock C t :=
  le_trans (root_le_greedyTreeStock D t) (le_of_eq h.greedyTreeStock_eq)

/-- Exact maximum root stock for executions restricted to the child-to-parent
arcs of a valid vertex-labelled rooted tree. -/
theorem directedTreeExactMaximum [DecidableEq V] (G : SimpleGraph V)
    (C : Config V) (t : RootedTree V) (valid : TreeValid G t) :
    ∃ D, DirectedTreeSteps G t valid C D ∧
      D (treeRoot t) = greedyTreeStock C t ∧
      ∀ E, DirectedTreeSteps G t valid C E →
        E (treeRoot t) ≤ D (treeRoot t) := by
  refine ⟨harvestTreeState G C t, harvestTree_directed G t valid C,
    harvestTree_stock_exact G t C valid, ?_⟩
  intro E hE
  calc
    E (treeRoot t) ≤ greedyTreeStock C t := hE.root_stock_bound
    _ = harvestTreeState G C t (treeRoot t) :=
      (harvestTree_stock_exact G t C valid).symm

end DirectedOptimality
end Trees
end PaperT3
