import PebblingCore
import FanResponse

/-! Exact optimization for the selected feeder-tree / outgoing-fan /
downstream-tree architecture over all permitted interleavings.
Every disjointness, root, target-containment, and allowed-edge hypothesis
is stated explicitly. -/

namespace PaperT3.Fan

open PaperT3
open PaperT3.Trees
open PaperT3.Trees.DirectedOptimality

universe u
variable {V : Type u}

/-! ### Encoding labelled physical trees and enumerating fan requests -/

mutual
  def encodePhysicalTree [DecidableEq V] (C : Config V) (targets : List V) :
      RootedTree V → FanTree
    | .node v kids =>
        .node (C v) (decide (v ∈ targets)) (encodePhysicalForest C targets kids)

  def encodePhysicalForest [DecidableEq V] (C : Config V) (targets : List V) :
      RootedForest V → List FanTree
    | .nil => []
    | .cons tree rest => encodePhysicalTree C targets tree ::
        encodePhysicalForest C targets rest
end

mutual
  theorem encodePhysicalTree_congr [DecidableEq V] (C D : Config V)
      (targets : List V) (tree : RootedTree V)
      (hagree : ∀ v, v ∈ treeVertices tree → C v = D v) :
      encodePhysicalTree C targets tree = encodePhysicalTree D targets tree := by
    cases tree with
    | node root kids =>
        have hroot := hagree root (by simp [treeVertices])
        have hkids : ∀ v, v ∈ forestVertices kids → C v = D v :=
          fun v hv => hagree v (by simp [treeVertices, hv])
        simp only [encodePhysicalTree]
        rw [hroot, encodePhysicalForest_congr C D targets kids hkids]

  theorem encodePhysicalForest_congr [DecidableEq V] (C D : Config V)
      (targets : List V) (forest : RootedForest V)
      (hagree : ∀ v, v ∈ forestVertices forest → C v = D v) :
      encodePhysicalForest C targets forest = encodePhysicalForest D targets forest := by
    cases forest with
    | nil => rfl
    | cons tree rest =>
        have htree := encodePhysicalTree_congr C D targets tree
          (fun v hv => hagree v (by simp [forestVertices, hv]))
        have hrest := encodePhysicalForest_congr C D targets rest
          (fun v hv => hagree v (by simp [forestVertices, hv]))
        simp only [encodePhysicalForest]
        rw [htree, hrest]
end

def requestSum (requests : List (V × ℕ)) : ℕ :=
  (requests.map Prod.snd).sum

def requestAmount [DecidableEq V] (v : V) (requests : List (V × ℕ)) : ℕ :=
  (requests.map (fun r => if r.1 = v then r.2 else 0)).sum

def requestSites (requests : List (V × ℕ)) : List V := requests.map Prod.fst

theorem requestSum_append (xs ys : List (V × ℕ)) :
    requestSum (xs ++ ys) = requestSum xs + requestSum ys := by
  simp [requestSum, List.map_append]

theorem requestAmount_append [DecidableEq V] (v : V) (xs ys : List (V × ℕ)) :
    requestAmount v (xs ++ ys) = requestAmount v xs + requestAmount v ys := by
  simp [requestAmount, List.map_append]

theorem requestAmount_eq_zero_of_not_mem_sites [DecidableEq V]
    (v : V) (requests : List (V × ℕ))
    (h : v ∉ requestSites requests) : requestAmount v requests = 0 := by
  induction requests with
  | nil => rfl
  | cons request rest ih =>
      rcases request with ⟨target, amount⟩
      simp only [requestSites, List.map_cons, List.mem_cons, not_or] at h
      have hne : target ≠ v := fun htv => h.1 htv.symm
      change (if target = v then amount else 0) + requestAmount v rest = 0
      simp [hne, ih (by simpa [requestSites] using h.2)]

def requestLegal (G : SimpleGraph V) (fan : V) (requests : List (V × ℕ)) : Prop :=
  ∀ r, r ∈ requests → r.1 ≠ fan ∧ G.Adj fan r.1

def injectRequests [DecidableEq V] (C : Config V) (fan : V) :
    List (V × ℕ) → Config V
  | [] => C
  | (v, amount) :: rest => injectRequests (bulkTransferState C fan v amount) fan rest

theorem requestLegal_tail (G : SimpleGraph V) (fan : V)
    (request : V × ℕ) (rest : List (V × ℕ))
    (h : requestLegal G fan (request :: rest)) : requestLegal G fan rest :=
  fun r hr => h r (List.mem_cons_of_mem _ hr)

theorem requestLegal_head (G : SimpleGraph V) (fan : V)
    (request : V × ℕ) (rest : List (V × ℕ))
    (h : requestLegal G fan (request :: rest)) : request.1 ≠ fan ∧ G.Adj fan request.1 :=
  h request List.mem_cons_self

theorem injectRequests_other_stock [DecidableEq V] (G : SimpleGraph V)
    (C : Config V) (fan w : V) (requests : List (V × ℕ))
    (hw : w ≠ fan) (hlegal : requestLegal G fan requests) :
    injectRequests C fan requests w = C w + requestAmount w requests := by
  induction requests generalizing C with
  | nil => simp [injectRequests, requestAmount]
  | cons request rest ih =>
      rcases request with ⟨target, amount⟩
      have hhead := requestLegal_head G fan (target, amount) rest hlegal
      have htail := requestLegal_tail G fan (target, amount) rest hlegal
      have ih' := ih (bulkTransferState C fan target amount) htail
      by_cases htw : target = w
      · subst target
        rw [injectRequests, ih', bulkTransfer_receiver_stock G C fan w amount hhead.2]
        simp [requestAmount, Nat.add_assoc]
      · have hother := bulkTransfer_other_stock C fan target w amount hw (fun h => htw h.symm)
        rw [injectRequests, ih', hother]
        simp [requestAmount, htw]

mutual
  def allocationRequestsTree [DecidableEq V] (C : Config V) (targets : List V) :
      (tree : RootedTree V) →
      FanAllocation (encodePhysicalTree C targets tree) → List (V × ℕ)
    | .node root kids, .node amount childAllocations =>
        (if root ∈ targets then [(root, amount)] else []) ++
          allocationRequestsForest C targets kids childAllocations

  def allocationRequestsForest [DecidableEq V] (C : Config V) (targets : List V) :
      (forest : RootedForest V) →
      FanForestAllocation (encodePhysicalForest C targets forest) →
        List (V × ℕ)
    | .nil, .nil => []
    | .cons tree rest, .cons head tail =>
        allocationRequestsTree C targets tree head ++
          allocationRequestsForest C targets rest tail
end

mutual
  theorem allocationRequests_sum_tree [DecidableEq V] (C : Config V)
      (targets : List V) (tree : RootedTree V)
      (allocation : FanAllocation (encodePhysicalTree C targets tree))
      (hlegal : fanAllocationLegal allocation) :
      requestSum (allocationRequestsTree C targets tree allocation) =
        fanAllocationBudget allocation := by
    cases tree with
    | node root kids =>
        cases allocation with
        | node amount childAllocations =>
            rcases hlegal with ⟨hloc, hkids⟩
            have hchild := allocationRequests_sum_forest C targets kids childAllocations hkids
            by_cases htarget : root ∈ targets
            · change requestSum ((if root ∈ targets then [(root, amount)] else []) ++
                allocationRequestsForest C targets kids childAllocations) = _
              rw [if_pos htarget, requestSum_append, hchild]
              simp [requestSum, fanAllocationBudget, fanForestBudget]
            · have hzero : amount = 0 := by simpa [htarget] using hloc
              change requestSum ((if root ∈ targets then [(root, amount)] else []) ++
                allocationRequestsForest C targets kids childAllocations) = _
              rw [if_neg htarget, List.nil_append, hchild]
              simp [fanAllocationBudget, fanForestBudget, hzero]

  theorem allocationRequests_sum_forest [DecidableEq V] (C : Config V)
      (targets : List V) (forest : RootedForest V)
      (allocation : FanForestAllocation (encodePhysicalForest C targets forest))
      (hlegal : fanForestLegal allocation) :
      requestSum (allocationRequestsForest C targets forest allocation) =
        fanForestBudget allocation := by
    cases forest with
    | nil => cases allocation; simp [allocationRequestsForest, requestSum, fanForestBudget]
    | cons tree rest =>
        cases allocation with
        | cons head tail =>
            rcases hlegal with ⟨hhead, htail⟩
            change requestSum (allocationRequestsTree C targets tree head ++
              allocationRequestsForest C targets rest tail) = _
            rw [requestSum_append,
              allocationRequests_sum_tree C targets tree head hhead,
              allocationRequests_sum_forest C targets rest tail htail]
            rfl
end

mutual
  theorem allocationRequests_sites_tree [DecidableEq V] (C : Config V)
      (targets : List V) (tree : RootedTree V)
      (allocation : FanAllocation (encodePhysicalTree C targets tree)) :
      ∀ v, v ∈ requestSites (allocationRequestsTree C targets tree allocation) →
        v ∈ treeVertices tree := by
    cases tree with
    | node root kids =>
        cases allocation with
        | node amount childAllocations =>
            intro v hv
            have hforest := allocationRequests_sites_forest C targets kids childAllocations
            change v ∈ requestSites ((if root ∈ targets then [(root, amount)] else []) ++
              allocationRequestsForest C targets kids childAllocations) at hv
            by_cases htarget : root ∈ targets
            · rw [if_pos htarget] at hv
              have hv' : v = root ∨
                v ∈ requestSites (allocationRequestsForest C targets kids childAllocations) := by
                  simpa [requestSites] using hv
              rcases hv' with rfl | hvrest
              · simp [treeVertices]
              · exact List.mem_cons_of_mem root (hforest v hvrest)
            · rw [if_neg htarget, List.nil_append] at hv
              exact List.mem_cons_of_mem root (hforest v hv)

  theorem allocationRequests_sites_forest [DecidableEq V] (C : Config V)
      (targets : List V) (forest : RootedForest V)
      (allocation : FanForestAllocation (encodePhysicalForest C targets forest)) :
      ∀ v, v ∈ requestSites (allocationRequestsForest C targets forest allocation) →
        v ∈ forestVertices forest := by
    cases forest with
    | nil => cases allocation; simp [allocationRequestsForest, requestSites]
    | cons tree rest =>
        cases allocation with
        | cons head tail =>
            intro v hv
            have htree := allocationRequests_sites_tree C targets tree head v
            have hrest := allocationRequests_sites_forest C targets rest tail v
            change v ∈ requestSites (allocationRequestsTree C targets tree head ++
              allocationRequestsForest C targets rest tail) at hv
            simp only [requestSites, List.map_append, List.mem_append] at hv
            simp only [forestVertices, List.mem_append]
            rcases hv with hv | hv
            · exact Or.inl (htree hv)
            · exact Or.inr (hrest hv)
end

mutual
  theorem allocationRequests_target_tree [DecidableEq V] (C : Config V)
      (targets : List V) (tree : RootedTree V)
      (allocation : FanAllocation (encodePhysicalTree C targets tree)) :
      ∀ r, r ∈ allocationRequestsTree C targets tree allocation → r.1 ∈ targets := by
    cases tree with
    | node root kids =>
        cases allocation with
        | node amount childAllocations =>
            intro r hr
            have hforest := allocationRequests_target_forest C targets kids childAllocations
            change r ∈ (if root ∈ targets then [(root, amount)] else []) ++
              allocationRequestsForest C targets kids childAllocations at hr
            by_cases htarget : root ∈ targets
            · rw [if_pos htarget, List.mem_append] at hr
              rcases hr with hr | hr
              · simp only [List.mem_singleton] at hr; simpa [hr] using htarget
              · exact hforest r hr
            · rw [if_neg htarget, List.nil_append] at hr
              exact hforest r hr

  theorem allocationRequests_target_forest [DecidableEq V] (C : Config V)
      (targets : List V) (forest : RootedForest V)
      (allocation : FanForestAllocation (encodePhysicalForest C targets forest)) :
      ∀ r, r ∈ allocationRequestsForest C targets forest allocation → r.1 ∈ targets := by
    cases forest with
    | nil => cases allocation; simp [allocationRequestsForest]
    | cons tree rest =>
        cases allocation with
        | cons head tail =>
            intro r hr
            change r ∈ allocationRequestsTree C targets tree head ++
              allocationRequestsForest C targets rest tail at hr
            simp only [List.mem_append] at hr
            rcases hr with hr | hr
            · exact allocationRequests_target_tree C targets tree head r hr
            · exact allocationRequests_target_forest C targets rest tail r hr
end

theorem allocationRequests_root_amount [DecidableEq V] (C : Config V)
    (targets : List V) (root : V) (kids : RootedForest V) (amount : ℕ)
    (childAllocations : FanForestAllocation (encodePhysicalForest C targets kids))
    (hlegal : fanAllocationLegal
      (show FanAllocation (.node (C root) (decide (root ∈ targets))
        (encodePhysicalForest C targets kids)) from .node amount childAllocations))
    (hfresh : root ∉ forestVertices kids) :
    requestAmount root
      (allocationRequestsTree C targets (.node root kids)
        (.node amount childAllocations)) = amount := by
  rcases hlegal with ⟨hlocal, _⟩
  have hnone : root ∉ requestSites
      (allocationRequestsForest C targets kids childAllocations) :=
    fun hm => hfresh (allocationRequests_sites_forest C targets kids childAllocations root hm)
  change requestAmount root ((if root ∈ targets then [(root, amount)] else []) ++
    allocationRequestsForest C targets kids childAllocations) = amount
  by_cases htarget : root ∈ targets
  · rw [if_pos htarget, requestAmount_append,
        requestAmount_eq_zero_of_not_mem_sites root _ hnone]
    simp [requestAmount]
  · have hzero : amount = 0 := by simpa [htarget] using hlocal
    rw [if_neg htarget, List.nil_append,
        requestAmount_eq_zero_of_not_mem_sites root _ hnone]
    exact hzero.symm

mutual
  theorem physicalTreeStock_correct [DecidableEq V] (G : SimpleGraph V)
      (C D : Config V) (targets : List V) (tree : RootedTree V)
      (allocation : FanAllocation (encodePhysicalTree C targets tree))
      (hvalid : TreeValid G tree) (hlegal : fanAllocationLegal allocation)
      (hstock : ∀ v, v ∈ treeVertices tree →
        D v = C v + requestAmount v (allocationRequestsTree C targets tree allocation)) :
      greedyTreeStock D tree = fanAllocationOutput allocation := by
    cases tree with
    | node root kids =>
        cases allocation with
        | node amount childAllocations =>
            cases hvalid with
            | node _ _ hKids hFresh _ _ =>
                have hroot := hstock root (tree_root_mem (.node root kids))
                have hrootAmount := allocationRequests_root_amount C targets root kids
                  amount childAllocations hlegal hFresh
                have hforestStock : ∀ v, v ∈ forestVertices kids →
                    D v = C v + requestAmount v
                      (allocationRequestsForest C targets kids childAllocations) := by
                  intro v hv
                  have hfull := hstock v (List.mem_cons_of_mem root hv)
                  have hvne : v ≠ root := fun heq => hFresh (heq ▸ hv)
                  have hrootNot : v ∉ requestSites
                      (if root ∈ targets then [(root, amount)] else []) := by
                    by_cases ht : root ∈ targets
                    · simpa [requestSites, ht] using hvne
                    · simp [requestSites, ht]
                  change D v = C v + requestAmount v
                    ((if root ∈ targets then [(root, amount)] else []) ++
                      allocationRequestsForest C targets kids childAllocations) at hfull
                  rw [requestAmount_append,
                    requestAmount_eq_zero_of_not_mem_sites v _ hrootNot] at hfull
                  simpa [Nat.zero_add] using hfull
                have hchildren := physicalForestGain_correct G C D targets kids
                  childAllocations root hKids hlegal.2 hforestStock
                calc
                  greedyTreeStock D (.node root kids) = D root + greedyForestGain D kids := rfl
                  _ = (C root + amount) + fanForestOutput childAllocations := by
                    rw [hrootAmount] at hroot; rw [hroot, hchildren]
                  _ = fanAllocationOutput (.node amount childAllocations) := by
                    simp [fanAllocationOutput, Nat.add_assoc]

  theorem physicalForestGain_correct [DecidableEq V] (G : SimpleGraph V)
      (C D : Config V) (targets : List V) (forest : RootedForest V)
      (allocation : FanForestAllocation (encodePhysicalForest C targets forest))
      (parent : V) (hvalid : ForestValid G parent forest)
      (hlegal : fanForestLegal allocation)
      (hstock : ∀ v, v ∈ forestVertices forest →
        D v = C v + requestAmount v
          (allocationRequestsForest C targets forest allocation)) :
      greedyForestGain D forest = fanForestOutput allocation := by
    cases forest with
    | nil => cases allocation; rfl
    | cons tree rest =>
        cases allocation with
        | cons head tail =>
            cases hvalid with
            | cons _ _ _ hTree _ _ hRest hDisjoint =>
                rcases hlegal with ⟨hheadLegal, htailLegal⟩
                have hheadStock : ∀ v, v ∈ treeVertices tree →
                    D v = C v + requestAmount v (allocationRequestsTree C targets tree head) := by
                  intro v hv
                  have hfull := hstock v (List.mem_append_left _ hv)
                  have htailNot : v ∉ requestSites
                      (allocationRequestsForest C targets rest tail) :=
                    fun hm => hDisjoint v hv (allocationRequests_sites_forest C targets rest tail v hm)
                  change D v = C v + requestAmount v
                    (allocationRequestsTree C targets tree head ++
                      allocationRequestsForest C targets rest tail) at hfull
                  rw [requestAmount_append,
                    requestAmount_eq_zero_of_not_mem_sites v _ htailNot] at hfull
                  simpa [Nat.add_zero] using hfull
                have hrestStock : ∀ v, v ∈ forestVertices rest →
                    D v = C v + requestAmount v
                      (allocationRequestsForest C targets rest tail) := by
                  intro v hv
                  have hfull := hstock v (List.mem_append_right _ hv)
                  have hheadNot : v ∉ requestSites
                      (allocationRequestsTree C targets tree head) :=
                    fun hm => hDisjoint v (allocationRequests_sites_tree C targets tree head v hm) hv
                  change D v = C v + requestAmount v
                    (allocationRequestsTree C targets tree head ++
                      allocationRequestsForest C targets rest tail) at hfull
                  rw [requestAmount_append,
                    requestAmount_eq_zero_of_not_mem_sites v _ hheadNot] at hfull
                  simpa [Nat.zero_add] using hfull
                calc
                  greedyForestGain D (.cons tree rest) =
                      floorHalf (greedyTreeStock D tree) + greedyForestGain D rest := rfl
                  _ = fanAllocationOutput head / 2 + fanForestOutput tail := by
                    rw [physicalTreeStock_correct G C D targets tree head hTree hheadLegal hheadStock,
                        floorHalf_eq_div_two,
                        physicalForestGain_correct G C D targets rest tail parent hRest htailLegal hrestStock]
                  _ = fanForestOutput (.cons head tail) := rfl
end

/-! ### Permitted interleavings in the selected feeder-fan-downstream architecture -/

/-- A move label recording which of the three permitted arc families is used. -/
inductive SelectedFanMove (G : SimpleGraph V) (feeder downstream : RootedTree V)
    (fan : V) (targets : List V) where
  | feederArc (u v : V) (arc : TreeArc feeder u v) :
      SelectedFanMove G feeder downstream fan targets
  | fanArc (v : V) (target : v ∈ targets) (edge : G.Adj fan v) :
      SelectedFanMove G feeder downstream fan targets
  | downstreamArc (u v : V) (arc : TreeArc downstream u v) :
      SelectedFanMove G feeder downstream fan targets

namespace SelectedFanMove

def source {G : SimpleGraph V} {feeder downstream : RootedTree V} {fan : V}
    {targets : List V} : SelectedFanMove G feeder downstream fan targets → V
  | .feederArc u _ _ => u
  | .fanArc _ _ _ => fan
  | .downstreamArc u _ _ => u

def target {G : SimpleGraph V} {feeder downstream : RootedTree V} {fan : V}
    {targets : List V} : SelectedFanMove G feeder downstream fan targets → V
  | .feederArc _ v _ => v
  | .fanArc v _ _ => v
  | .downstreamArc _ v _ => v

end SelectedFanMove

/-- A finite actual execution whose every move belongs to the selected arc class. -/
inductive SelectedFanRun [DecidableEq V] (G : SimpleGraph V)
    (feeder downstream : RootedTree V) (fan : V) (targets : List V) :
    Config V → List (SelectedFanMove G feeder downstream fan targets) → Config V → Prop where
  | nil (C : Config V) : SelectedFanRun G feeder downstream fan targets C [] C
  | cons {C D E : Config V} {m : SelectedFanMove G feeder downstream fan targets}
      {ms : List (SelectedFanMove G feeder downstream fan targets)}
      (stock : 2 ≤ C m.source)
      (rest : SelectedFanRun G feeder downstream fan targets
        (stepUpdate C m.source m.target) ms E) :
      SelectedFanRun G feeder downstream fan targets C (m :: ms) E

namespace SelectedFanRun

variable {G : SimpleGraph V} {feeder downstream : RootedTree V} {fan : V}
  {targets : List V} {C D : Config V}
  {moves : List (SelectedFanMove G feeder downstream fan targets)}

def receipts : List (SelectedFanMove G feeder downstream fan targets) → List V
  | [] => []
  | .fanArc v _ _ :: rest => v :: receipts rest
  | _ :: rest => receipts rest

def fanCount (moves : List (SelectedFanMove G feeder downstream fan targets)) : ℕ :=
  (receipts moves).length

def receiptsAt [DecidableEq V]
    (moves : List (SelectedFanMove G feeder downstream fan targets)) (v : V) : ℕ :=
  match moves with
  | [] => 0
  | .fanArc w _ _ :: rest => (if v = w then 1 else 0) + receiptsAt rest v
  | _ :: rest => receiptsAt rest v

/-- Preload the full multiset of fan receipts into a configuration. -/
def receiptAugment [DecidableEq V] (C : Config V)
    (moves : List (SelectedFanMove G feeder downstream fan targets)) : Config V :=
  fun v => C v + receiptsAt moves v

theorem toSteps [DecidableEq V] (feederValid : TreeValid G feeder)
    (downstreamValid : TreeValid G downstream)
    (hFanAdj : ∀ v, v ∈ targets → G.Adj fan v)
    (h : SelectedFanRun G feeder downstream fan targets C moves D) : Steps G C D := by
  induction h with
  | nil C => exact Steps.refl C
  | @cons C _ _ m _ hstock _ ih =>
      cases m with
      | feederArc _ _ arc =>
          exact Steps.step (stepUpdate_legal G C (treeArc_adj G feederValid arc) hstock) ih
      | fanArc v htarget _ =>
          exact Steps.step (stepUpdate_legal G C (hFanAdj v htarget) hstock) ih
      | downstreamArc _ _ arc =>
          exact Steps.step (stepUpdate_legal G C (treeArc_adj G downstreamValid arc) hstock) ih

theorem receipts_mem_targets
    (moves : List (SelectedFanMove G feeder downstream fan targets)) :
    ∀ v, v ∈ receipts moves → v ∈ targets := by
  induction moves with
  | nil => intro _ h; simp [receipts] at h
  | cons m rest ih =>
      cases m with
      | feederArc _ _ _ => intro x hx; exact ih x (by simpa [receipts] using hx)
      | fanArc v ht _ =>
          intro x hx
          simp only [receipts, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ht
          · exact ih x hx
      | downstreamArc _ _ _ => intro x hx; exact ih x (by simpa [receipts] using hx)

theorem receiptsAt_zero_of_not_target [DecidableEq V]
    (moves : List (SelectedFanMove G feeder downstream fan targets))
    {v : V} (hnot : v ∉ targets) : receiptsAt moves v = 0 := by
  induction moves with
  | nil => simp [receiptsAt]
  | cons m rest ih =>
      cases m with
      | feederArc _ _ _ => simpa [receiptsAt] using ih
      | fanArc w hw _ =>
          have hvw : v ≠ w := fun heq => hnot (heq ▸ hw)
          simp only [receiptsAt]
          exact Nat.add_eq_zero_iff.mpr ⟨by simp [hvw], ih⟩
      | downstreamArc _ _ _ => simpa [receiptsAt] using ih

theorem trans [DecidableEq V]
    {E : Config V} {left right : List (SelectedFanMove G feeder downstream fan targets)}
    (hleft : SelectedFanRun G feeder downstream fan targets C left D)
    (hright : SelectedFanRun G feeder downstream fan targets D right E) :
    SelectedFanRun G feeder downstream fan targets C (left ++ right) E := by
  induction hleft with
  | nil _ => simpa using hright
  | @cons _ D' _ _ _ stock _ ih =>
      exact SelectedFanRun.cons (D := D') stock (ih hright)

theorem bulkTransferState_prepend [DecidableEq V] (C : Config V) (u v : V) (n : ℕ) :
    bulkTransferState (stepUpdate C u v) u v n = bulkTransferState C u v (n + 1) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [bulkTransferState, ih]

theorem fanBulkTrace [DecidableEq V] {v : V}
    (htarget : v ∈ targets) (hedge : G.Adj fan v) (C : Config V) (n : ℕ)
    (hstock : 2 * n ≤ C fan) :
    SelectedFanRun G feeder downstream fan targets C
      (List.replicate n (.fanArc v htarget hedge))
      (bulkTransferState C fan v n) := by
  induction n generalizing C with
  | zero => exact .nil C
  | succ n ih =>
      have hfirst : 2 ≤ C fan := by omega
      have hrest : 2 * n ≤ stepUpdate C fan v fan := by
        rw [stepUpdate_source]; omega
      have htail := ih (stepUpdate C fan v) hrest
      rw [bulkTransferState_prepend] at htail
      simpa [List.replicate_succ] using
        SelectedFanRun.cons (D := bulkTransferState C fan v (n + 1)) hfirst htail

theorem selectedInjectRequests [DecidableEq V] (C : Config V)
    (requests : List (V × ℕ)) (hlegal : requestLegal G fan requests)
    (htargets : ∀ r, r ∈ requests → r.1 ∈ targets)
    (hstock : 2 * requestSum requests ≤ C fan) :
    ∃ moves, SelectedFanRun G feeder downstream fan targets C moves
      (injectRequests C fan requests) := by
  induction requests generalizing C with
  | nil => exact ⟨[], .nil C⟩
  | cons request rest ih =>
      rcases request with ⟨v, n⟩
      have hhead := requestLegal_head G fan (v, n) rest hlegal
      have htailLegal := requestLegal_tail G fan (v, n) rest hlegal
      have htarget : v ∈ targets := htargets (v, n) (by simp)
      have hsum : requestSum ((v, n) :: rest) = n + requestSum rest := by simp [requestSum]
      have hfirst := fanBulkTrace (G := G) (feeder := feeder) (downstream := downstream)
        htarget hhead.2 C n (by rw [hsum] at hstock; omega)
      have htailStock : 2 * requestSum rest ≤ bulkTransferState C fan v n fan := by
        rw [bulkTransfer_donor_stock]; rw [hsum] at hstock; omega
      obtain ⟨tailMoves, htail⟩ := ih (bulkTransferState C fan v n) htailLegal
        (fun r hr => htargets r (List.mem_cons_of_mem _ hr)) htailStock
      refine ⟨List.replicate n (.fanArc v htarget hhead.2) ++ tailMoves, ?_⟩
      simpa [injectRequests] using SelectedFanRun.trans hfirst htail

theorem fromFeederDirected [DecidableEq V] (valid : TreeValid G feeder)
    (h : DirectedTreeSteps G feeder valid C D) :
    ∃ moves, SelectedFanRun G feeder downstream fan targets C moves D := by
  induction h with
  | refl C => exact ⟨[], .nil C⟩
  | @step _ _ u v arc stock _ ih =>
      obtain ⟨moves, hmoves⟩ := ih
      exact ⟨.feederArc u v arc :: moves, SelectedFanRun.cons (D := D) stock hmoves⟩

theorem fromDownstreamDirected [DecidableEq V] (valid : TreeValid G downstream)
    (h : DirectedTreeSteps G downstream valid C D) :
    ∃ moves, SelectedFanRun G feeder downstream fan targets C moves D := by
  induction h with
  | refl C => exact ⟨[], .nil C⟩
  | @step _ _ u v arc stock _ ih =>
      obtain ⟨moves, hmoves⟩ := ih
      exact ⟨.downstreamArc u v arc :: moves, SelectedFanRun.cons (D := D) stock hmoves⟩

/-- Project any selected interleaving to a legal downstream-tree execution
after preloading all fan receipts into the initial configuration. -/
theorem project_downstream [DecidableEq V]
    (h : SelectedFanRun G feeder downstream fan targets C moves D)
    (downstreamValid : TreeValid G downstream)
    (hdisjoint : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder)
    (htargets : ∀ v, v ∈ targets → v ∈ treeVertices downstream)
    (hfanOutside : fan ∉ treeVertices downstream) :
    ∃ E, DirectedTreeSteps G downstream downstreamValid
        (receiptAugment C moves) E ∧
      ∀ v, v ∈ treeVertices downstream → E v = D v := by
  induction h with
  | nil C => exact ⟨C, .refl C, fun _ _ => rfl⟩
  | @cons C _ D m ms stock _ ih =>
      obtain ⟨S, hS, hSD⟩ := ih
      cases m with
      | feederArc u v arc =>
          have huout : u ∉ treeVertices downstream :=
            fun hu => hdisjoint u hu (treeArc_source_mem arc)
          have hvout : v ∉ treeVertices downstream :=
            fun hv => hdisjoint v hv (treeArc_target_mem arc)
          have hAgree : ∀ x, x ∈ treeVertices downstream →
              receiptAugment C (.feederArc u v arc :: ms) x =
                receiptAugment (stepUpdate C u v) ms x := by
            intro x hx
            simp only [receiptAugment, receiptsAt]
            rw [stepUpdate_other C (fun (heq : x = u) => huout (heq ▸ hx))
              (fun (heq : x = v) => hvout (heq ▸ hx))]
          obtain ⟨S', hS', hSS'⟩ := DirectedTreeSteps.transferInitial hS
            (D := receiptAugment C (.feederArc u v arc :: ms)) (fun x hx => (hAgree x hx).symm)
          exact ⟨S', hS', fun x hx => (hSS' x hx).symm.trans (hSD x hx)⟩
      | fanArc v htarget hadj =>
          have hvdown : v ∈ treeVertices downstream := htargets v htarget
          have hne : fan ≠ v := fun heq => hfanOutside (heq ▸ hvdown)
          have hAgree : ∀ x, x ∈ treeVertices downstream →
              receiptAugment C (.fanArc v htarget hadj :: ms) x =
                receiptAugment (stepUpdate C fan v) ms x := by
            intro x hx
            by_cases hxv : x = v
            · subst x
              simp [receiptAugment, receiptsAt, stepUpdate, hne.symm]; omega
            · have hxfan : x ≠ fan := fun heq => hfanOutside (heq ▸ hx)
              simp [receiptAugment, receiptsAt, stepUpdate, hxfan, hxv]
          obtain ⟨S', hS', hSS'⟩ := DirectedTreeSteps.transferInitial hS
            (D := receiptAugment C (.fanArc v htarget hadj :: ms)) (fun x hx => (hAgree x hx).symm)
          exact ⟨S', hS', fun x hx => (hSS' x hx).symm.trans (hSD x hx)⟩
      | downstreamArc u v arc =>
          have hstocku : 2 ≤ C u := by simpa [SelectedFanMove.source] using stock
          have hAgree : ∀ x, x ∈ treeVertices downstream →
              stepUpdate (receiptAugment C (.downstreamArc u v arc :: ms)) u v x =
                receiptAugment (stepUpdate C u v) ms x := by
            intro x _
            by_cases hxu : x = u
            · subst x; simp [receiptAugment, receiptsAt, stepUpdate]; omega
            · by_cases hxv : x = v
              · subst x
                have hvu : v ≠ u := (adj_ne G (treeArc_adj G downstreamValid arc)).symm
                simp [receiptAugment, receiptsAt, stepUpdate, hvu]; omega
              · simp [receiptAugment, receiptsAt, stepUpdate, hxu, hxv]
          have hstock : 2 ≤ receiptAugment C (.downstreamArc u v arc :: ms) u := by
            simp [receiptAugment, receiptsAt]; omega
          obtain ⟨S', hS', hSS'⟩ := DirectedTreeSteps.transferInitial hS
            (D := stepUpdate (receiptAugment C (.downstreamArc u v arc :: ms)) u v)
            (fun x hx => (hAgree x hx).symm)
          exact ⟨S', DirectedTreeSteps.step arc hstock hS',
            fun x hx => (hSS' x hx).symm.trans (hSD x hx)⟩

/-- Exact shared-budget feeder accounting: every fan firing debits `greedyTreeStock`
of the feeder by exactly `2`, while feeder and downstream moves leave it invariant. -/
theorem feeder_account [DecidableEq V]
    (feederValid : TreeValid G feeder)
    (hfeederRoot : treeRoot feeder = fan)
    (hdisjoint : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder)
    (htargets : ∀ v, v ∈ targets → v ∈ treeVertices downstream)
    (h : SelectedFanRun G feeder downstream fan targets C moves D) :
    greedyTreeStock C feeder = greedyTreeStock D feeder + 2 * fanCount moves := by
  induction h with
  | nil _ => simp [fanCount, receipts]
  | @cons C _ _ m _ stock _ ih =>
      cases m with
      | feederArc _ _ arc =>
          simp only [SelectedFanMove.source, SelectedFanMove.target] at ih
          rw [greedyTreeStock_preserved_move G feederValid arc C stock] at ih
          exact ih
      | fanArc v htarget _ =>
          have hvout : v ∉ treeVertices feeder := hdisjoint v (htargets v htarget)
          have hdrop := greedyTreeStock_source_drop G C v feeder feederValid hvout
            (by rw [hfeederRoot]; exact stock)
          have hstep : greedyTreeStock C feeder =
              greedyTreeStock (stepUpdate C fan v) feeder + 2 := by
            rw [← hfeederRoot]; exact hdrop.symm
          simp only [SelectedFanMove.source, SelectedFanMove.target] at ih
          simp only [fanCount, receipts, List.length_cons] at ih ⊢
          rw [hstep, ih]; omega
      | downstreamArc u v arc =>
          have hpres := greedyTreeStock_congr C (stepUpdate C u v) feeder (fun x hx =>
            (stepUpdate_other C
              (fun (heq : x = u) => hdisjoint u (treeArc_source_mem arc) (heq ▸ hx))
              (fun (heq : x = v) => hdisjoint v (treeArc_target_mem arc) (heq ▸ hx))).symm)
          simp only [SelectedFanMove.source, SelectedFanMove.target] at ih
          rw [← hpres] at ih
          exact ih

end SelectedFanRun

/-! ### Converting actual receipts into an aligned `FanAllocation` -/

mutual
  def receiptAllocationTree [DecidableEq V] (C : Config V) (targets : List V)
      {G : SimpleGraph V} {feeder downstream : RootedTree V} {fan : V}
      (moves : List (SelectedFanMove G feeder downstream fan targets)) :
      (tree : RootedTree V) → FanAllocation (encodePhysicalTree C targets tree)
    | .node v kids =>
        .node (SelectedFanRun.receiptsAt moves v)
          (receiptAllocationForest C targets moves kids)

  def receiptAllocationForest [DecidableEq V] (C : Config V) (targets : List V)
      {G : SimpleGraph V} {feeder downstream : RootedTree V} {fan : V}
      (moves : List (SelectedFanMove G feeder downstream fan targets)) :
      (forest : RootedForest V) → FanForestAllocation (encodePhysicalForest C targets forest)
    | .nil => .nil
    | .cons tree rest =>
        .cons (receiptAllocationTree C targets moves tree)
          (receiptAllocationForest C targets moves rest)
end

def receiptMass [DecidableEq V] (support : List V) {G : SimpleGraph V}
    {feeder downstream : RootedTree V} {fan : V} {targets : List V}
    (moves : List (SelectedFanMove G feeder downstream fan targets)) : ℕ :=
  (support.map (fun v => SelectedFanRun.receiptsAt moves v)).sum

theorem indicatorMass_zero [DecidableEq V] (support : List V) (w : V)
    (hnot : w ∉ support) :
    (support.map (fun v => if v = w then 1 else 0)).sum = 0 := by
  induction support with
  | nil => rfl
  | cons x xs ih =>
      have hxw : x ≠ w := fun heq => hnot (by simp [heq])
      have htail : w ∉ xs := fun hm => hnot (by simp [hm])
      simp [hxw, ih htail]

theorem indicatorMass_one [DecidableEq V] (support : List V) (w : V)
    (hnodup : support.Nodup) (hw : w ∈ support) :
    (support.map (fun v => if v = w then 1 else 0)).sum = 1 := by
  induction support with
  | nil => cases hw
  | cons x xs ih =>
      simp only [List.nodup_cons, List.mem_cons] at hnodup hw
      rcases hw with rfl | hwxs
      · simp [indicatorMass_zero xs w hnodup.1]
      · have hxw : x ≠ w := fun heq => hnodup.1 (heq ▸ hwxs)
        simp [hxw, ih hnodup.2 hwxs]

theorem sumMap_add (support : List V) (f g : V → ℕ) :
    (support.map (fun v => f v + g v)).sum =
      (support.map f).sum + (support.map g).sum := by
  induction support with
  | nil => rfl
  | cons _ _ ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

theorem receiptMass_eq_fanCount [DecidableEq V] {G : SimpleGraph V}
    {feeder downstream : RootedTree V} {fan : V} {targets : List V}
    (support : List V) (hnodup : support.Nodup)
    (moves : List (SelectedFanMove G feeder downstream fan targets))
    (hmem : ∀ v, v ∈ SelectedFanRun.receipts moves → v ∈ support) :
    receiptMass support moves = SelectedFanRun.fanCount moves := by
  induction moves with
  | nil => simp [receiptMass, SelectedFanRun.fanCount, SelectedFanRun.receipts,
      SelectedFanRun.receiptsAt]
  | cons m rest ih =>
      have htail : ∀ v, v ∈ SelectedFanRun.receipts rest → v ∈ support := by
        intro v hv; apply hmem v; cases m <;> simp [SelectedFanRun.receipts, hv]
      cases m with
      | feederArc _ _ _ => simpa [receiptMass, SelectedFanRun.receiptsAt,
          SelectedFanRun.receipts, SelectedFanRun.fanCount] using ih htail
      | downstreamArc _ _ _ => simpa [receiptMass, SelectedFanRun.receiptsAt,
          SelectedFanRun.receipts, SelectedFanRun.fanCount] using ih htail
      | fanArc v _ _ =>
          have hv : v ∈ support := hmem v (by simp [SelectedFanRun.receipts])
          change (support.map (fun x =>
            (if x = v then 1 else 0) + SelectedFanRun.receiptsAt rest x)).sum = _
          rw [sumMap_add, indicatorMass_one support v hnodup hv]
          change 1 + receiptMass support rest = _
          rw [ih htail]
          simp [SelectedFanRun.fanCount, SelectedFanRun.receipts]; omega

mutual
  theorem receiptAllocationBudgetTree [DecidableEq V] (C : Config V)
      (targets : List V) {G : SimpleGraph V} {feeder downstream : RootedTree V}
      {fan : V} (moves : List (SelectedFanMove G feeder downstream fan targets)) :
      ∀ tree : RootedTree V,
        fanAllocationBudget (receiptAllocationTree C targets moves tree) =
          receiptMass (treeVertices tree) moves
    | .node _ kids => by
        simp [receiptAllocationTree, fanAllocationBudget, treeVertices,
          receiptMass, receiptAllocationBudgetForest]

  theorem receiptAllocationBudgetForest [DecidableEq V] (C : Config V)
      (targets : List V) {G : SimpleGraph V} {feeder downstream : RootedTree V}
      {fan : V} (moves : List (SelectedFanMove G feeder downstream fan targets)) :
      ∀ forest : RootedForest V,
        fanForestBudget (receiptAllocationForest C targets moves forest) =
          receiptMass (forestVertices forest) moves
    | .nil => by simp [receiptAllocationForest, fanForestBudget, forestVertices, receiptMass]
    | .cons tree rest => by
        simp [receiptAllocationForest, fanForestBudget, forestVertices,
          receiptMass, List.map_append, receiptAllocationBudgetTree,
          receiptAllocationBudgetForest]
end

mutual
  theorem receiptAllocationLegalTree [DecidableEq V] (C : Config V)
      (targets : List V) {G : SimpleGraph V} {feeder downstream : RootedTree V}
      {fan : V} (moves : List (SelectedFanMove G feeder downstream fan targets)) :
      ∀ tree : RootedTree V,
        fanAllocationLegal (receiptAllocationTree C targets moves tree)
    | .node v kids => by
        by_cases htarget : v ∈ targets
        · simp [receiptAllocationTree, encodePhysicalTree, fanAllocationLegal,
            htarget, receiptAllocationLegalForest]
        · have hzero := SelectedFanRun.receiptsAt_zero_of_not_target moves htarget
          simp [receiptAllocationTree, encodePhysicalTree, fanAllocationLegal,
            htarget, hzero, receiptAllocationLegalForest]

  theorem receiptAllocationLegalForest [DecidableEq V] (C : Config V)
      (targets : List V) {G : SimpleGraph V} {feeder downstream : RootedTree V}
      {fan : V} (moves : List (SelectedFanMove G feeder downstream fan targets)) :
      ∀ forest : RootedForest V,
        fanForestLegal (receiptAllocationForest C targets moves forest)
    | .nil => by simp [receiptAllocationForest, fanForestLegal]
    | .cons tree rest => by
        simp [receiptAllocationForest, fanForestLegal,
          receiptAllocationLegalTree, receiptAllocationLegalForest]
end

mutual
  theorem receiptAllocationOutputTree [DecidableEq V] (C : Config V)
      (targets : List V) {G : SimpleGraph V} {feeder downstream : RootedTree V}
      {fan : V} (moves : List (SelectedFanMove G feeder downstream fan targets)) :
      ∀ tree : RootedTree V,
        fanAllocationOutput (receiptAllocationTree C targets moves tree) =
          greedyTreeStock (SelectedFanRun.receiptAugment C moves) tree
    | .node _ kids => by
        simp only [receiptAllocationTree, encodePhysicalTree, fanAllocationOutput,
          greedyTreeStock, SelectedFanRun.receiptAugment]
        rw [receiptAllocationOutputForest C targets moves kids]

  theorem receiptAllocationOutputForest [DecidableEq V] (C : Config V)
      (targets : List V) {G : SimpleGraph V} {feeder downstream : RootedTree V}
      {fan : V} (moves : List (SelectedFanMove G feeder downstream fan targets)) :
      ∀ forest : RootedForest V,
        fanForestOutput (receiptAllocationForest C targets moves forest) =
          greedyForestGain (SelectedFanRun.receiptAugment C moves) forest
    | .nil => by simp [receiptAllocationForest, fanForestOutput, greedyForestGain]
    | .cons tree rest => by
        simp only [receiptAllocationForest, fanForestOutput, greedyForestGain,
          receiptAllocationOutputTree, receiptAllocationOutputForest, floorHalf_eq_div_two]
end

/-! ### Main theorems: exact capacity and attaining legal schedule -/

/-- Upper bound for every permitted interleaving in the explicitly specified
feeder/fan/downstream architecture. -/
theorem selectedFanRun_response_upper [DecidableEq V] {G : SimpleGraph V}
    {feeder downstream : RootedTree V} {fan : V} {targets : List V}
    {C D : Config V} {moves : List (SelectedFanMove G feeder downstream fan targets)}
    (feederValid : TreeValid G feeder) (downstreamValid : TreeValid G downstream)
    (hfeederRoot : treeRoot feeder = fan)
    (hdisjoint : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder)
    (htargets : ∀ v, v ∈ targets → v ∈ treeVertices downstream)
    (hfanOutside : fan ∉ treeVertices downstream)
    (h : SelectedFanRun G feeder downstream fan targets C moves D) :
    D (treeRoot downstream) ≤
      response (encodePhysicalTree C targets downstream)
        (floorHalf (greedyTreeStock C feeder)) := by
  obtain ⟨E, hproject, hfinal⟩ :=
    SelectedFanRun.project_downstream h downstreamValid hdisjoint htargets hfanOutside
  let allocation := receiptAllocationTree C targets moves downstream
  have hmass := receiptMass_eq_fanCount (treeVertices downstream)
    (treeVertices_nodup_of_valid downstream downstreamValid) moves
    (fun v hv => htargets v (SelectedFanRun.receipts_mem_targets moves v hv))
  have hbudget : fanAllocationBudget allocation = SelectedFanRun.fanCount moves := by
    dsimp [allocation]
    rw [receiptAllocationBudgetTree C targets moves downstream, hmass]
  have hcount : SelectedFanRun.fanCount moves ≤ floorHalf (greedyTreeStock C feeder) := by
    have haccount := SelectedFanRun.feeder_account feederValid hfeederRoot hdisjoint htargets h
    rw [floorHalf_eq_div_two]; omega
  calc
    D (treeRoot downstream) = E (treeRoot downstream) :=
      (hfinal _ (tree_root_mem downstream)).symm
    _ ≤ greedyTreeStock (SelectedFanRun.receiptAugment C moves) downstream :=
      hproject.root_stock_bound
    _ = fanAllocationOutput allocation :=
      (receiptAllocationOutputTree C targets moves downstream).symm
    _ ≤ response (encodePhysicalTree C targets downstream) (SelectedFanRun.fanCount moves) :=
      fanAllocationOutput_le_response allocation _
        (receiptAllocationLegalTree C targets moves downstream) (by rw [hbudget])
    _ ≤ response (encodePhysicalTree C targets downstream)
        (floorHalf (greedyTreeStock C feeder)) :=
      response_mono_budget (encodePhysicalTree C targets downstream) hcount

/-- Attainment by an explicit legal schedule: harvest the feeder, execute the
chosen finite fan requests one firing at a time, and harvest the downstream tree.
Applies identically when target subtrees are nested. -/
theorem selectedFanRun_response_attained [DecidableEq V] {G : SimpleGraph V}
    (C : Config V) (fan : V) (targets : List V)
    (feeder downstream : RootedTree V)
    (feederValid : TreeValid G feeder) (downstreamValid : TreeValid G downstream)
    (hfeederRoot : treeRoot feeder = fan)
    (hdisjoint : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder)
    (htargets : ∀ v, v ∈ targets → v ∈ treeVertices downstream)
    (hfanOutside : fan ∉ treeVertices downstream)
    (htargetEdge : ∀ v, v ∈ targets → G.Adj fan v) :
    ∃ D moves, SelectedFanRun G feeder downstream fan targets C moves D ∧
      D (treeRoot downstream) = response (encodePhysicalTree C targets downstream)
        (floorHalf (greedyTreeStock C feeder)) := by
  let F := harvestTreeState G C feeder
  let B := floorHalf (greedyTreeStock C feeder)
  obtain ⟨feedMoves, hfeedRun⟩ :=
    SelectedFanRun.fromFeederDirected feederValid (harvestTree_directed G feeder feederValid C)
  have hframe := harvestTree_steps_frame G feeder C feederValid
  have hFfan : F fan = greedyTreeStock C feeder := by
    change harvestTreeState G C feeder fan = greedyTreeStock C feeder
    rw [← hfeederRoot]
    exact harvestTree_stock_exact G feeder C feederValid
  have hfanStock : 2 * B ≤ F fan := by rw [hFfan]; exact floorHalf_lower_bound _
  have hencode := encodePhysicalTree_congr C F targets downstream
    (fun v hv => (hframe.2 v (hdisjoint v hv)).symm)
  obtain ⟨allocation, hallocLegal, hallocBudget, hallocOutput⟩ :=
    fanAllocation_attained (encodePhysicalTree F targets downstream) B
  let requests := allocationRequestsTree F targets downstream allocation
  have hrequestTargets : ∀ r, r ∈ requests → r.1 ∈ targets :=
    allocationRequests_target_tree F targets downstream allocation
  have hrequestLegal : requestLegal G fan requests := fun r hr =>
    ⟨fun heq => hfanOutside (heq ▸ htargets r.1 (hrequestTargets r hr)),
     htargetEdge r.1 (hrequestTargets r hr)⟩
  have hrequestStock : 2 * requestSum requests ≤ F fan := by
    rw [allocationRequests_sum_tree F targets downstream allocation hallocLegal]; omega
  obtain ⟨fanMoves, hfanRun⟩ :=
    SelectedFanRun.selectedInjectRequests F requests hrequestLegal hrequestTargets hrequestStock
  let I := injectRequests F fan requests
  obtain ⟨downMoves, hdownRun⟩ :=
    SelectedFanRun.fromDownstreamDirected downstreamValid
      (harvestTree_directed G downstream downstreamValid I)
  let H := harvestTreeState G I downstream
  have hpostStock : ∀ v, v ∈ treeVertices downstream →
      I v = F v + requestAmount v requests := fun v hv =>
    injectRequests_other_stock G F fan v requests (fun heq => hfanOutside (heq ▸ hv)) hrequestLegal
  have hHroot : H (treeRoot downstream) = fanAllocationOutput allocation := by
    change harvestTreeState G I downstream (treeRoot downstream) = _
    rw [harvestTree_stock_exact G downstream I downstreamValid]
    exact physicalTreeStock_correct G F I targets downstream allocation
      downstreamValid hallocLegal hpostStock
  refine ⟨H, feedMoves ++ fanMoves ++ downMoves, ?_, ?_⟩
  · simpa [F, I, requests, List.append_assoc] using
      SelectedFanRun.trans (SelectedFanRun.trans hfeedRun hfanRun) hdownRun
  · calc
      H (treeRoot downstream) = fanAllocationOutput allocation := hHroot
      _ = response (encodePhysicalTree F targets downstream) B := hallocOutput
      _ = response (encodePhysicalTree C targets downstream) B := by rw [← hencode]

/-- Exact max-value characterization combining upper bound and attainment. -/
theorem selectedFanRun_exact_capacity [DecidableEq V] {G : SimpleGraph V}
    (C : Config V) (fan : V) (targets : List V)
    (feeder downstream : RootedTree V)
    (feederValid : TreeValid G feeder) (downstreamValid : TreeValid G downstream)
    (hfeederRoot : treeRoot feeder = fan)
    (hdisjoint : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder)
    (htargets : ∀ v, v ∈ targets → v ∈ treeVertices downstream)
    (hfanOutside : fan ∉ treeVertices downstream)
    (htargetEdge : ∀ v, v ∈ targets → G.Adj fan v) :
    ∃ D moves, SelectedFanRun G feeder downstream fan targets C moves D ∧
      D (treeRoot downstream) = response (encodePhysicalTree C targets downstream)
        (floorHalf (greedyTreeStock C feeder)) ∧
      ∀ E moves', SelectedFanRun G feeder downstream fan targets C moves' E →
        E (treeRoot downstream) ≤ D (treeRoot downstream) := by
  obtain ⟨D, moves, hrun, heq⟩ := selectedFanRun_response_attained C fan targets
    feeder downstream feederValid downstreamValid hfeederRoot hdisjoint htargets
    hfanOutside htargetEdge
  refine ⟨D, moves, hrun, heq, fun E moves' hrun' => ?_⟩
  rw [heq]
  exact selectedFanRun_response_upper feederValid downstreamValid hfeederRoot
    hdisjoint htargets hfanOutside hrun'

/-- Concrete nested-target realization on a 3-vertex graph (`0` is the fan,
`1` is the downstream root and target, `2` is a target child of `1`, both
adjacent to `0`): the exact attainable stock at `1` equals `⌊C 0 / 2⌋ + C 1 + ⌊C 2 / 2⌋`
when `C 2 = 0` gives `C 1 + ⌊C 0 / 2⌋`. -/
def nestedExampleGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, hv⟩)
    · exact Or.inl ⟨rfl, hu⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h0, hne⟩ | ⟨h0, hne⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> omega⟩

theorem nested_target_concrete_exact (B : ℕ) :
    let C : Config (Fin 3) := fun v => if v = 0 then 2 * B else 0
    let feeder : RootedTree (Fin 3) := .node 0 .nil
    let downstream : RootedTree (Fin 3) := .node 1 (.cons (.node 2 .nil) .nil)
    let targets : List (Fin 3) := [1, 2]
    ∃ D moves, SelectedFanRun nestedExampleGraph feeder downstream 0 targets C moves D ∧
      D 1 = B ∧
      ∀ E moves', SelectedFanRun nestedExampleGraph feeder downstream 0 targets C moves' E →
        E 1 ≤ B := by
  intro C feeder downstream targets
  have hfV : TreeValid nestedExampleGraph feeder := by
    refine TreeValid.node 0 .nil (ForestValid.nil 0) (by decide) (by decide) ?_
    intro c hc; cases hc
  have hdV : TreeValid nestedExampleGraph downstream := by
    have h2 : TreeValid nestedExampleGraph (.node 2 .nil) :=
      TreeValid.node 2 .nil (ForestValid.nil 2) (by decide) (by decide) (fun _ h => by cases h)
    refine TreeValid.node 1 (.cons (.node 2 .nil) .nil) ?_ (by decide) (by decide) ?_
    · refine ForestValid.cons 1 (.node 2 .nil) .nil h2 ?_ (by decide) (ForestValid.nil 1) ?_
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · intro v _ hv; cases hv
    · intro c hc
      simp only [forestRoots, treeRoot, List.mem_singleton] at hc
      subst c; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hdisj : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder := by
    intro v hv hf
    change v ∈ [1, 2] at hv
    change v ∈ [0] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hf
    omega
  have htarg : ∀ v, v ∈ targets → v ∈ treeVertices downstream := by
    intro v hv
    change v ∈ [1, 2] at hv ⊢
    exact hv
  have hfanOut : (0 : Fin 3) ∉ treeVertices downstream := by decide
  have hedge : ∀ v, v ∈ targets → nestedExampleGraph.Adj 0 v := by
    intro v hv
    simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact Or.inl ⟨rfl, by decide⟩
  obtain ⟨D, moves, hrun, heq, hmax⟩ := selectedFanRun_exact_capacity C 0 targets
    feeder downstream hfV hdV rfl hdisj htarg hfanOut hedge
  have hresp : response (encodePhysicalTree C targets downstream)
      (floorHalf (greedyTreeStock C feeder)) = B := by
    have hg : greedyTreeStock C feeder = 2 * B := by
      simp [feeder, greedyTreeStock, greedyForestGain, C]
    rw [hg, floorHalf_eq_div_two]
    have hdiv : 2 * B / 2 = B := by omega
    rw [hdiv]
    have henc : encodePhysicalTree C targets downstream = .node 0 true [.node 0 true []] := by
      simp [encodePhysicalTree, encodePhysicalForest, downstream, targets, C]
    rw [henc, nested_two_target_response]
  rw [hresp] at heq
  exact ⟨D, moves, hrun, heq, fun E moves' hr => heq ▸ hmax E moves' hr⟩

end PaperT3.Fan
