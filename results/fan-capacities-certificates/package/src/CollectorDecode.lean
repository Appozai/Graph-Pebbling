import FlowAndCuts
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup

/-! Single-source collector-cut eligibility, split-network flow realization,
and physical decoding into vertex-simple helper path fans.
Scope: retains the fixed positive quota (`0 < t`), fixed support `S`,
absorbing port set `B`, and protected `tail` assumptions explicitly. -/

namespace PaperT3.Collector

open PaperT3.Flow
open Finset

universe u v
variable {H : Type u} {U : Type v}

/-! ### Part 1: Packet cuts and aggregate cut bounds -/

structure PacketCut (H U : Type*) where
  inputSide : H → Prop
  outputSide : H → Prop
  portSide : U → Prop

noncomputable def packetCutCapacity [Fintype H] [Fintype U]
    (t : ℕ) (hh : H → H → Prop) (hu : H → U → Prop)
    (supply split : H → ℕ) (quota : U → ℕ) (c : PacketCut H U) : ℕ := by
  classical
  exact
    (∑ h, if c.inputSide h then 0 else supply h) +
    (∑ h, if c.inputSide h ∧ ¬ c.outputSide h then split h else 0) +
    (∑ h, ∑ h', if c.outputSide h ∧ ¬ c.inputSide h' ∧ hh h h' then t else 0) +
    (∑ h, ∑ u, if c.outputSide h ∧ ¬ c.portSide u ∧ hu h u then t else 0) +
    (∑ u, if c.portSide u then quota u else 0)

def sourceNetworkSupply {V : Type u} [DecidableEq V] (t : ℕ) (source : V) : V → ℕ :=
  fun h => if h = source then t else 0

def sourceNetworkSplit {V : Type u} [DecidableEq V] (t : ℕ) (source : V) : V → ℕ :=
  fun h => if h = source then t else 1

noncomputable def SingleSourceCutBound [Fintype H] [Fintype U] [DecidableEq H]
    (t : ℕ) (hh : H → H → Prop) (hu : H → U → Prop)
    (quota : U → ℕ) (source : H) : Prop :=
  ∀ c : PacketCut H U,
    t ≤ packetCutCapacity t hh hu
      (sourceNetworkSupply t source) (sourceNetworkSplit t source) quota c

theorem aggregate_cut_capacity_ge [Fintype H] [Fintype U] [DecidableEq H]
    (t : ℕ) (hh : H → H → Prop) (hu : H → U → Prop)
    (quota : U → ℕ) (supply : H → ℕ) (c : PacketCut H U)
    (htotal : t ≤ ∑ h, supply h)
    (heligible : ∀ h, 0 < supply h → SingleSourceCutBound t hh hu quota h) :
    t ≤ packetCutCapacity t hh hu supply (fun h => max 1 (supply h)) quota c := by
  classical
  by_cases hsome : ∃ i, 0 < supply i ∧ c.inputSide i ∧ c.outputSide i
  · obtain ⟨i, hisupply, hin, hout⟩ := hsome
    have hsingle := (heligible i hisupply) c
    have hsource :
        (∑ h, if c.inputSide h then 0 else sourceNetworkSupply t i h) ≤
          ∑ h, if c.inputSide h then 0 else supply h :=
      Finset.sum_le_sum fun h _ => by
        by_cases hhi : h = i
        · subst h; simp [hin]
        · simp [sourceNetworkSupply, hhi]
    have hsplit :
        (∑ h, if c.inputSide h ∧ ¬ c.outputSide h then sourceNetworkSplit t i h else 0) ≤
          ∑ h, if c.inputSide h ∧ ¬ c.outputSide h then max 1 (supply h) else 0 :=
      Finset.sum_le_sum fun h _ => by
        by_cases hhi : h = i
        · subst h; simp [hin, hout]
        · by_cases hcross : c.inputSide h ∧ ¬ c.outputSide h
          · simp [sourceNetworkSplit, hhi, hcross]
          · simp [hcross]
    have hcompare : packetCutCapacity t hh hu
        (sourceNetworkSupply t i) (sourceNetworkSplit t i) quota c ≤
        packetCutCapacity t hh hu supply (fun h => max 1 (supply h)) quota c := by
      unfold packetCutCapacity; dsimp only at hsplit ⊢; omega
    exact le_trans hsingle hcompare
  · have hcharge (h : H) : supply h ≤
        (if c.inputSide h then 0 else supply h) +
        (if c.inputSide h ∧ ¬ c.outputSide h then max 1 (supply h) else 0) := by
      by_cases hz : supply h = 0
      · simp [hz]
      · have hp : 0 < supply h := Nat.pos_of_ne_zero hz
        by_cases hin : c.inputSide h
        · have hout : ¬ c.outputSide h := fun ho => hsome ⟨h, hp, hin, ho⟩
          simp [hin, hout]
        · simp [hin]
    have hcharges : ∑ h, supply h ≤
        (∑ h, if c.inputSide h then 0 else supply h) +
          ∑ h, if c.inputSide h ∧ ¬ c.outputSide h then max 1 (supply h) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun h _ => hcharge h
    have hcap :
        (∑ h, if c.inputSide h then 0 else supply h) +
          (∑ h, if c.inputSide h ∧ ¬ c.outputSide h then max 1 (supply h) else 0) ≤
        packetCutCapacity t hh hu supply (fun h => max 1 (supply h)) quota c := by
      unfold packetCutCapacity; dsimp only; omega
    exact le_trans htotal (le_trans hcharges hcap)

/-! ### Part 2: Split collector network and cut correspondence -/

abbrev NetworkNode (H U : Type*) := (((Unit ⊕ H) ⊕ H) ⊕ U) ⊕ Unit

abbrev netSource : NetworkNode H U := Sum.inl (Sum.inl (Sum.inl (Sum.inl ())))
abbrev netInput (h : H) : NetworkNode H U := Sum.inl (Sum.inl (Sum.inl (Sum.inr h)))
abbrev netOutput (h : H) : NetworkNode H U := Sum.inl (Sum.inl (Sum.inr h))
abbrev netPort (u : U) : NetworkNode H U := Sum.inl (Sum.inr u)
abbrev netSink : NetworkNode H U := Sum.inr ()

noncomputable def networkCapacity
    (t : ℕ) (hh : H → H → Prop) (hu : H → U → Prop)
    (supply split : H → ℕ) (quota : U → ℕ) :
    NetworkNode H U → NetworkNode H U → ℕ := by
  classical
  exact fun x y => match x with
    | .inr _ => 0
    | .inl (.inr u) => match y with | .inr _ => quota u | _ => 0
    | .inl (.inl (.inl (.inr h))) => match y with
        | .inl (.inl (.inr h')) => if h = h' then split h else 0
        | _ => 0
    | .inl (.inl (.inr h)) => match y with
        | .inl (.inl (.inl (.inr h'))) => if hh h h' then t else 0
        | .inl (.inr u) => if hu h u then t else 0
        | _ => 0
    | .inl (.inl (.inl (.inl _))) => match y with
        | .inl (.inl (.inl (.inr h))) => supply h
        | _ => 0

noncomputable def typedCutCapacity [Fintype H] [Fintype U]
    (cap : NetworkNode H U → NetworkNode H U → ℕ)
    (S : Finset (NetworkNode H U)) : ℕ := by
  classical
  exact ∑ x, ∑ y, if x ∈ S ∧ y ∉ S then cap x y else 0

def packetCutOf (S : Finset (NetworkNode H U)) : PacketCut H U where
  inputSide h := netInput h ∈ S
  outputSide h := netOutput h ∈ S
  portSide u := netPort u ∈ S

noncomputable def typedCutOfPacket [Fintype H] [Fintype U]
    (c : PacketCut H U) : Finset (NetworkNode H U) := by
  classical
  exact Finset.univ.filter fun n => match n with
    | .inl (.inl (.inl (.inl ()))) => True
    | .inl (.inl (.inl (.inr h))) => c.inputSide h
    | .inl (.inl (.inr h)) => c.outputSide h
    | .inl (.inr u) => c.portSide u
    | .inr () => False

theorem typedCutOfPacket_terminals [Fintype H] [Fintype U] (c : PacketCut H U) :
    netSource ∈ typedCutOfPacket c ∧ netSink ∉ typedCutOfPacket c := by
  classical
  simp [typedCutOfPacket, netSource, netSink]

theorem packetCutOf_typedCutOfPacket [Fintype H] [Fintype U] (c : PacketCut H U) :
    packetCutOf (typedCutOfPacket c) = c := by
  classical
  cases c; simp [packetCutOf, typedCutOfPacket, netInput, netOutput, netPort]

private theorem sum_networkNode [Fintype H] [Fintype U] (f : NetworkNode H U → ℕ) :
    (∑ x, f x) = f netSource + (∑ h, f (netInput h)) +
      (∑ h, f (netOutput h)) + (∑ u, f (netPort u)) + f netSink := by
  classical
  simp only [Fintype.sum_sum_type, Fintype.univ_unit, Finset.sum_singleton,
    netSource, netInput, netOutput, netPort, netSink]

private noncomputable def networkCutRow [Fintype H] [Fintype U]
    (cap : NetworkNode H U → NetworkNode H U → ℕ)
    (S : Finset (NetworkNode H U)) (x : NetworkNode H U) : ℕ := by
  classical
  exact ∑ y, if x ∈ S ∧ y ∉ S then cap x y else 0

theorem typedCutCapacity_eq_packetCut [Fintype H] [Fintype U] [DecidableEq H] [DecidableEq U]
    (t : ℕ) (hh : H → H → Prop) (hu : H → U → Prop)
    (supply split : H → ℕ) (quota : U → ℕ)
    (S : Finset (NetworkNode H U)) (hsource : netSource ∈ S) (hsink : netSink ∉ S) :
    typedCutCapacity (networkCapacity t hh hu supply split quota) S =
      packetCutCapacity t hh hu supply split quota (packetCutOf S) := by
  classical
  have hrowEq : typedCutCapacity (networkCapacity t hh hu supply split quota) S =
      ∑ x, networkCutRow (networkCapacity t hh hu supply split quota) S x := by
    unfold typedCutCapacity networkCutRow
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [hrowEq, sum_networkNode]
  have hS : networkCutRow (networkCapacity t hh hu supply split quota) S netSource =
      ∑ h, if (packetCutOf S).inputSide h then 0 else supply h := by
    unfold networkCutRow; rw [sum_networkNode]
    have hs' : (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())) :
      (((Unit ⊕ H) ⊕ H) ⊕ U)) : NetworkNode H U) ∈ S := hsource
    simp only [networkCapacity, hs', true_and, ite_self, ite_true, ite_false,
      Finset.sum_const_zero, zero_add, add_zero]
    exact Finset.sum_congr rfl fun h _ => by
      by_cases hin : netInput h ∈ S <;> simp [hin, packetCutOf]
  have hI (h : H) : networkCutRow (networkCapacity t hh hu supply split quota) S (netInput h) =
      if (packetCutOf S).inputSide h ∧ ¬ (packetCutOf S).outputSide h then split h else 0 := by
    unfold networkCutRow; rw [sum_networkNode]
    simp only [networkCapacity, ite_self, Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single h]
    · by_cases hin : netInput h ∈ S <;> by_cases hout : netOutput h ∈ S <;>
        simp [packetCutOf, netInput, netOutput, hin, hout]
    · intro h' _ hne
      simp [Ne.symm hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ h))
  have hO (h : H) : networkCutRow (networkCapacity t hh hu supply split quota) S (netOutput h) =
      (∑ h', if (packetCutOf S).outputSide h ∧ ¬ (packetCutOf S).inputSide h' ∧ hh h h' then t else 0) +
      (∑ u, if (packetCutOf S).outputSide h ∧ ¬ (packetCutOf S).portSide u ∧ hu h u then t else 0) := by
    unfold networkCutRow; rw [sum_networkNode]
    simp only [networkCapacity, ite_self, Finset.sum_const_zero, zero_add, add_zero]
    congr 1
    · exact Finset.sum_congr rfl fun h' _ => by
        by_cases ho : netOutput h ∈ S <;> by_cases hi : netInput h' ∈ S <;>
          by_cases hr : hh h h' <;> simp [ho, hi, hr, packetCutOf, netOutput, netInput]
    · exact Finset.sum_congr rfl fun u _ => by
        by_cases ho : netOutput h ∈ S <;> by_cases hp : netPort u ∈ S <;>
          by_cases hr : hu h u <;> simp [ho, hp, hr, packetCutOf, netOutput, netPort]
  have hP (u : U) : networkCutRow (networkCapacity t hh hu supply split quota) S (netPort u) =
      if (packetCutOf S).portSide u then quota u else 0 := by
    unfold networkCutRow; rw [sum_networkNode]
    have hk' : (Sum.inr () : NetworkNode H U) ∉ S := hsink
    by_cases hp : netPort u ∈ S
    · simp [networkCapacity, hk', hp, packetCutOf, netPort]
    · simp [networkCapacity, hk', hp, packetCutOf, netPort]
  have hK : networkCutRow (networkCapacity t hh hu supply split quota) S netSink = 0 := by
    unfold networkCutRow; rw [sum_networkNode]; simp [networkCapacity]
  rw [hS, hK]
  simp_rw [hI, hO, hP, Finset.sum_add_distrib]
  unfold packetCutCapacity; omega

/-! ### Part 3: Support-fixed collector relations, typed route fans, and physical decoding -/

variable {V : Type u} [Fintype V] [DecidableEq V]

local instance : BEq (NetworkNode V V) := instBEqOfDecidableEq
local instance : LawfulBEq (NetworkNode V V) := inferInstance

def supportCollectorHelperAdj (G : SimpleGraph V) (S B tail : Finset V) (x y : V) : Prop :=
  x ∉ B ∧ x ∉ tail ∧ x ∈ S ∧ y ∉ B ∧ y ∉ tail ∧ y ∈ S ∧ G.Adj x y

def supportCollectorPortAdj (G : SimpleGraph V) (S B tail : Finset V) (x u : V) : Prop :=
  x ∉ B ∧ x ∉ tail ∧ x ∈ S ∧ u ∈ B ∧ G.Adj x u

def HasSingleSourceNetworkFlow
    (t : ℕ) (hh hu : V → V → Prop) (quota : V → ℕ) (source : V) : Prop :=
  ∃ f : NetworkNode V V → NetworkNode V V → ℕ,
    (∀ x y, x ≠ y →
      f x y ≤ networkCapacity t hh hu
        (sourceNetworkSupply t source) (sourceNetworkSplit t source) quota x y) ∧
    (∀ x, f x x = 0) ∧
    DirectedFlowBalance f netSource netSink t

private theorem directedCut_eq_typedCut [Fintype H] [Fintype U] [DecidableEq H] [DecidableEq U]
    (cap : NetworkNode H U → NetworkNode H U → ℕ) (S : Finset (NetworkNode H U)) :
    directedCutCapacity cap S = typedCutCapacity cap S := by
  unfold directedCutCapacity typedCutCapacity
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

theorem singleSourceNetworkFlow_implies_cutBound
    (t : ℕ) (hh hu : V → V → Prop) (quota : V → ℕ) (source : V)
    (hflow : HasSingleSourceNetworkFlow t hh hu quota source) :
    SingleSourceCutBound t hh hu quota source := by
  classical
  rcases hflow with ⟨f, hcap, _, hbal⟩
  intro c
  have hcut := flow_satisfies_cutBounds
    (networkCapacity t hh hu (sourceNetworkSupply t source) (sourceNetworkSplit t source) quota)
    f netSource netSink t hcap hbal (typedCutOfPacket c)
    (typedCutOfPacket_terminals c).1 (typedCutOfPacket_terminals c).2
  rw [directedCut_eq_typedCut,
      typedCutCapacity_eq_packetCut t hh hu _ _ _ _
        (typedCutOfPacket_terminals c).1 (typedCutOfPacket_terminals c).2,
      packetCutOf_typedCutOfPacket] at hcut
  exact hcut

inductive TypedEdgeChain {α : Type*} : α → α → List (α × α) → Prop where
  | nil (a : α) : TypedEdgeChain a a []
  | cons {a b c : α} {es : List (α × α)} :
      TypedEdgeChain b c es → TypedEdgeChain a c ((a, b) :: es)

private theorem typedEdgeChain_append {α : Type*} {a b c : α} {xs ys : List (α × α)}
    (hx : TypedEdgeChain a b xs) (hy : TypedEdgeChain b c ys) :
    TypedEdgeChain a c (xs ++ ys) := by
  induction hx generalizing c ys with
  | nil => simpa using hy
  | cons _ ih => simp only [List.cons_append]; exact TypedEdgeChain.cons (ih hy)

theorem pathEdges_typed_chain [Quiver (NetworkNode V V)] {a b : NetworkNode V V}
    (p : Quiver.Path a b) : TypedEdgeChain a b (pathEdges p) := by
  induction p with
  | nil => simp [pathEdges]; exact TypedEdgeChain.nil _
  | cons _ _ ih =>
      simpa only [pathEdges] using typedEdgeChain_append ih (TypedEdgeChain.cons (TypedEdgeChain.nil _))

private theorem typedEdgeChain_balance {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    {a b : α} {es : List (α × α)} (hchain : TypedEdgeChain a b es) (x : α) :
    (es.map Prod.fst).count x + (if x = b then 1 else 0) =
      (es.map Prod.snd).count x + (if x = a then 1 else 0) := by
  induction hchain with
  | nil => simp
  | @cons a b c es _ ih =>
      have h1 : (((a, b) :: es).map Prod.fst).count x = (es.map Prod.fst).count x + if x = a then 1 else 0 := by
        by_cases h : x = a <;> simp [List.map_cons, h, eq_comm]
      have h2 : (((a, b) :: es).map Prod.snd).count x = (es.map Prod.snd).count x + if x = b then 1 else 0 := by
        by_cases h : x = b <;> simp [List.map_cons, h, eq_comm]
      rw [h1, h2]; omega

structure TypedRouteFan (t : ℕ) (hh hu : V → V → Prop) (quota : V → ℕ) (source : V) where
  routes : Fin t → List (NetworkNode V V × NetworkNode V V)
  chain : ∀ i, TypedEdgeChain netSource netSink (routes i)
  route_edges_nodup : ∀ i, (routes i).Nodup
  actual_capacity : ∀ i x y, (x, y) ∈ routes i →
    0 < networkCapacity t hh hu
      (sourceNetworkSupply t source) (sourceNetworkSplit t source) quota x y
  helper_split_disjoint : ∀ h, h ≠ source → ∀ i j, i ≠ j →
    (netInput h, netOutput h) ∈ routes i → (netInput h, netOutput h) ∈ routes j → False
  ports : Fin t → V
  port_terminal_exact : ∀ i u, (netPort u, netSink) ∈ routes i ↔ ports i = u
  port_quota : ∀ u, (Finset.univ.filter fun i => ports i = u).card ≤ quota u

noncomputable def fanEdgeMultiplicity {t : ℕ} {hh hu : V → V → Prop}
    {quota : V → ℕ} {source : V} (fan : TypedRouteFan t hh hu quota source)
    (x y : NetworkNode V V) : ℕ :=
  ∑ i, traceMultiplicity (fan.routes i) x y

private theorem edgeMultiplicity_eq_card {t : ℕ} {hh hu : V → V → Prop}
    {quota : V → ℕ} {source : V} (fan : TypedRouteFan t hh hu quota source)
    (x y : NetworkNode V V) :
    fanEdgeMultiplicity fan x y = (Finset.univ.filter fun i : Fin t => (x, y) ∈ fan.routes i).card := by
  classical
  unfold fanEdgeMultiplicity
  simp_rw [show ∀ i, traceMultiplicity (fan.routes i) x y =
      if (x, y) ∈ fan.routes i then 1 else 0 from fun i => by
    by_cases hmem : (x, y) ∈ fan.routes i
    · simp [traceMultiplicity, hmem, List.count_eq_one_of_mem (fan.route_edges_nodup i) hmem]
    · simp [traceMultiplicity, hmem, List.count_eq_zero_of_not_mem hmem]]
  simp [Finset.sum_ite]

theorem singleSource_capacity_classification (t : ℕ) (hh hu : V → V → Prop) (quota : V → ℕ)
    (s : V) (x y : NetworkNode V V)
    (hpos : 0 < networkCapacity t hh hu (sourceNetworkSupply t s) (sourceNetworkSplit t s) quota x y) :
    networkCapacity t hh hu (sourceNetworkSupply t s) (sourceNetworkSplit t s) quota x y = t ∨
    (∃ h, h ≠ s ∧ x = netInput h ∧ y = netOutput h ∧
      networkCapacity t hh hu (sourceNetworkSupply t s) (sourceNetworkSplit t s) quota x y = 1) ∨
    (∃ u, x = netPort u ∧ y = netSink ∧
      networkCapacity t hh hu (sourceNetworkSupply t s) (sourceNetworkSplit t s) quota x y = quota u) := by
  classical
  cases x with
  | inr _ => simp [networkCapacity] at hpos
  | inl a => cases a with
    | inr u => cases y with
      | inr _ => exact Or.inr (Or.inr ⟨u, rfl, rfl, by simp [networkCapacity, netPort, netSink]⟩)
      | inl _ => simp [networkCapacity] at hpos
    | inl b => cases b with
      | inr h => cases y with
        | inr _ => simp [networkCapacity] at hpos
        | inl c => cases c with
          | inr u =>
            left; by_cases hr : hu h u <;> simp [networkCapacity, netOutput, netPort, hr] at hpos ⊢
          | inl d => cases d with
            | inr _ => simp [networkCapacity] at hpos
            | inl e => cases e with
              | inr h' =>
                left; by_cases hr : hh h h' <;> simp [networkCapacity, netOutput, netInput, hr] at hpos ⊢
              | inl _ => simp [networkCapacity] at hpos
      | inl c => cases c with
        | inr h => cases y with
          | inr _ => simp [networkCapacity] at hpos
          | inl d => cases d with
            | inr _ => simp [networkCapacity] at hpos
            | inl e => cases e with
              | inr h' =>
                by_cases heq : h = h'
                · subst h'
                  by_cases hs : h = s
                  · left; simp [networkCapacity, sourceNetworkSplit, hs]
                  · exact Or.inr (Or.inl ⟨h, hs, rfl, rfl,
                      by simp [networkCapacity, sourceNetworkSplit, hs]⟩)
                · simp [networkCapacity, heq] at hpos
              | inl f => cases f <;> simp [networkCapacity] at hpos
        | inl _ => cases y with
          | inr _ => simp [networkCapacity] at hpos
          | inl d => cases d with
            | inr _ => simp [networkCapacity] at hpos
            | inl e => cases e with
              | inr _ => simp [networkCapacity] at hpos
              | inl f => cases f with
                | inr h =>
                  by_cases hs : h = s
                  · left; simp [networkCapacity, sourceNetworkSupply, hs]
                  · simp [networkCapacity, sourceNetworkSupply, hs] at hpos
                | inl _ => simp [networkCapacity] at hpos

theorem typedRouteFan_networkFlow (t : ℕ) (hh hu : V → V → Prop) (quota : V → ℕ)
    (source : V) (fan : TypedRouteFan t hh hu quota source) :
    HasSingleSourceNetworkFlow t hh hu quota source := by
  classical
  let f := fanEdgeMultiplicity fan
  have hzero : ∀ x y, networkCapacity t hh hu (sourceNetworkSupply t source)
      (sourceNetworkSplit t source) quota x y = 0 → f x y = 0 := by
    intro x y hc
    rw [show f = fanEdgeMultiplicity fan from rfl, edgeMultiplicity_eq_card]
    apply Finset.card_eq_zero.mpr; apply Finset.filter_eq_empty_iff.mpr
    intro i _ hmem; have hp := fan.actual_capacity i x y hmem; rw [hc] at hp; omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y _
    by_cases hc : networkCapacity t hh hu (sourceNetworkSupply t source)
        (sourceNetworkSplit t source) quota x y = 0
    · rw [hc, hzero x y hc]
    · rcases singleSource_capacity_classification t hh hu quota source x y
          (Nat.pos_of_ne_zero hc) with ht | ⟨h, hne, rfl, rfl, hv⟩ | ⟨u, rfl, rfl, hv⟩
      · rw [ht, show f = fanEdgeMultiplicity fan from rfl, edgeMultiplicity_eq_card]
        exact le_trans (Finset.card_le_univ _) (by simp)
      · rw [hv, show f = fanEdgeMultiplicity fan from rfl, edgeMultiplicity_eq_card]
        exact Finset.card_le_one.mpr fun i hi j hj => by
          by_contra hij
          exact fan.helper_split_disjoint h hne i j hij
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      · rw [hv, show f = fanEdgeMultiplicity fan from rfl, edgeMultiplicity_eq_card]
        rw [show (Finset.univ.filter fun i : Fin t => (netPort u, netSink) ∈ fan.routes i) =
            Finset.univ.filter fun i => fan.ports i = u by ext i; simp [fan.port_terminal_exact]]
        exact fan.port_quota u
  · intro x
    apply hzero x x
    cases x with
    | inr _ => simp [networkCapacity]
    | inl a => cases a with
      | inr _ => simp [networkCapacity]
      | inl b => cases b with
        | inr _ => simp [networkCapacity]
        | inl c => cases c <;> simp [networkCapacity]
  · intro x
    have hout : (∑ y, f x y) = ∑ i, traceOutgoing (fan.routes i) x := by
      show (∑ y, ∑ i, traceMultiplicity (fan.routes i) x y) = _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => sum_traceMultiplicity_left (fan.routes i) x
    have hin : (∑ y, f y x) = ∑ i, traceIncoming (fan.routes i) x := by
      show (∑ y, ∑ i, traceMultiplicity (fan.routes i) y x) = _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => sum_traceMultiplicity_right (fan.routes i) x
    rw [hout, hin]
    have hleft : (∑ i, traceOutgoing (fan.routes i) x) + (if x = netSink then t else 0) =
        ∑ i, (traceOutgoing (fan.routes i) x + (if x = netSink then 1 else 0)) := by
      by_cases h : x = netSink <;> simp [h, Finset.sum_add_distrib]
    have hright : (∑ i, traceIncoming (fan.routes i) x) + (if x = netSource then t else 0) =
        ∑ i, (traceIncoming (fan.routes i) x + (if x = netSource then 1 else 0)) := by
      by_cases h : x = netSource <;> simp [h, Finset.sum_add_distrib]
    rw [hleft, hright]
    exact Finset.sum_congr rfl fun i _ => typedEdgeChain_balance (fan.chain i) x

/-! ### Part 4: Physical helper paths and bidirectional encoding/decoding -/

inductive ActualHelperPath (G : SimpleGraph V) : V → V → List V → Prop where
  | direct {s p} (hAdj : G.Adj s p) : ActualHelperPath G s p []
  | step {s h p} {hs : List V} (hAdj : G.Adj s h) (rest : ActualHelperPath G h p hs) :
      ActualHelperPath G s p (h :: hs)

def physicalPathEdges : V → V → List V → List (NetworkNode V V × NetworkNode V V)
  | s, p, [] => [(netOutput s, netPort p)]
  | s, p, h :: hs =>
      (netOutput s, netInput h) :: (netInput h, netOutput h) :: physicalPathEdges h p hs

def encodedRoute (s p : V) (hs : List V) : List (NetworkNode V V × NetworkNode V V) :=
  (netSource, netInput s) :: (netInput s, netOutput s) ::
    (physicalPathEdges s p hs ++ [(netPort p, netSink)])

theorem physicalPathEdges_chain {G : SimpleGraph V} {s p : V} {hs : List V}
    (path : ActualHelperPath G s p hs) :
    TypedEdgeChain (netOutput s) (netPort p) (physicalPathEdges s p hs) := by
  induction path with
  | direct => simp [physicalPathEdges]; exact TypedEdgeChain.cons (TypedEdgeChain.nil _)
  | step _ _ ih => simp only [physicalPathEdges]; exact TypedEdgeChain.cons (TypedEdgeChain.cons ih)

theorem encodedRoute_chain {G : SimpleGraph V} {s p : V} {hs : List V}
    (path : ActualHelperPath G s p hs) :
    TypedEdgeChain netSource netSink (encodedRoute s p hs) :=
  TypedEdgeChain.cons (TypedEdgeChain.cons
    (typedEdgeChain_append (physicalPathEdges_chain path) (TypedEdgeChain.cons (TypedEdgeChain.nil _))))

private theorem physical_split_edge_mem {G : SimpleGraph V} {s p h : V} {hs : List V}
    (path : ActualHelperPath G s p hs) :
    (netInput h, netOutput h) ∈ physicalPathEdges s p hs ↔ h ∈ hs := by
  induction path with
  | direct => simp [physicalPathEdges, netInput, netOutput]
  | step _ _ ih => simp [physicalPathEdges, netInput, netOutput, ih]

private theorem physicalPathEdges_origin {s p x : V} {y : NetworkNode V V} {hs : List V}
    (hmem : (netOutput x, y) ∈ physicalPathEdges s p hs) : x = s ∨ x ∈ hs := by
  induction hs generalizing s with
  | nil =>
      simp only [physicalPathEdges, List.mem_singleton] at hmem
      exact Or.inl (by simpa [netOutput] using (Prod.mk.inj hmem).1)
  | cons h hs ih =>
      simp only [physicalPathEdges, List.mem_cons] at hmem
      rcases hmem with hfirst | hsplit | hrest
      · exact Or.inl (by simpa [netOutput] using (Prod.mk.inj hfirst).1)
      · simp [netInput, netOutput] at hsplit
      · rcases ih hrest with hx | hx
        · exact Or.inr (by simp [hx])
        · exact Or.inr (by simp [hx])

private theorem physicalPathEdges_nodup {s p : V} {hs : List V} {G : SimpleGraph V}
    (path : ActualHelperPath G s p hs) (hnd : hs.Nodup) (hsn : s ∉ hs) :
    (physicalPathEdges s p hs).Nodup := by
  induction path with
  | direct => simp [physicalPathEdges]
  | @step s h p hs _ rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd⟩
      apply List.nodup_cons.mpr
      refine ⟨fun hmem => ?_, List.nodup_cons.mpr ⟨fun hmem => hnot ((physical_split_edge_mem rest).mp hmem), ih hnd hnot⟩⟩
      simp only [physicalPathEdges, List.mem_cons] at hmem
      rcases hmem with hsplit | hrest
      · simp [netInput, netOutput] at hsplit
      · rcases physicalPathEdges_origin hrest with hx | hx
        · exact hsn (by simp [hx])
        · exact hsn (by simp [hx])

private theorem physicalPathEdges_noPortSink {s p u : V} (hs : List V) :
    (netPort u, netSink) ∉ physicalPathEdges s p hs := by
  induction hs generalizing s with
  | nil => simp [physicalPathEdges, netPort, netSink]
  | cons _ _ ih => simp [physicalPathEdges, netPort, netSink, ih]

private theorem physicalPathEdges_noSourceArc {s p v : V} (hs : List V) :
    (netSource, netInput v) ∉ physicalPathEdges s p hs := by
  induction hs generalizing s with
  | nil => simp [physicalPathEdges, netSource, netInput, netOutput]
  | cons _ _ ih => simp [physicalPathEdges, netSource, netInput, netOutput, ih]

private theorem encodedRoute_nodup {G : SimpleGraph V} {s p : V} {hs : List V}
    (path : ActualHelperPath G s p hs) (hnd : hs.Nodup) (hsn : s ∉ hs) :
    (encodedRoute s p hs).Nodup := by
  have hphys := physicalPathEdges_nodup path hnd hsn
  have happend : (physicalPathEdges s p hs ++ [(netPort p, netSink)]).Nodup :=
    List.Nodup.append hphys (by simp) (List.disjoint_iff_ne.mpr fun e he b hb heq => by
      subst b; have hpeq : e = (netPort p, netSink) := by simpa using hb
      exact physicalPathEdges_noPortSink hs (hpeq ▸ he))
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, happend⟩⟩
  · intro hmem; simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hs | hp | hpt
    · simp [netSource, netInput, netOutput] at hs
    · exact physicalPathEdges_noSourceArc hs hp
    · simp [netSource, netInput, netPort, netSink] at hpt
  · intro hmem; simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hp | hpt
    · exact hsn ((physical_split_edge_mem path).mp hp)
    · simp [netInput, netOutput, netPort, netSink] at hpt

private theorem encodedRoute_port_terminal_exact {G : SimpleGraph V} {s p u : V} {hs : List V}
    (path : ActualHelperPath G s p hs) : (netPort u, netSink) ∈ encodedRoute s p hs ↔ p = u := by
  induction path with
  | direct => simp [encodedRoute, physicalPathEdges, netPort, netSink, eq_comm]
  | step _ rest ih =>
      simp [encodedRoute, physicalPathEdges, physicalPathEdges_noPortSink, netPort, netSink, ih, eq_comm]

private theorem encodedRoute_helper_split_mem {G : SimpleGraph V} {s p h : V} {hs : List V}
    (path : ActualHelperPath G s p hs) (hne : h ≠ s) :
    (netInput h, netOutput h) ∈ encodedRoute s p hs ↔ h ∈ hs := by
  simp [encodedRoute, physical_split_edge_mem path, netInput, netOutput, netSource, netPort, netSink, hne]

private theorem physicalPathEdges_nodup_implies_helpers_nodup {G : SimpleGraph V} {s p : V} {hs : List V}
    (path : ActualHelperPath G s p hs) (hnd : (physicalPathEdges s p hs).Nodup) : hs.Nodup := by
  induction path with
  | direct => simp
  | step _ rest ih =>
      have h₁ := List.nodup_cons.mp hnd
      have h₂ := List.nodup_cons.mp h₁.2
      exact List.nodup_cons.mpr ⟨fun hh => h₂.1 ((physical_split_edge_mem rest).2 hh), ih h₂.2⟩

private theorem encodedRoute_source_not_helper {G : SimpleGraph V} {s p : V} {hs : List V}
    (path : ActualHelperPath G s p hs) (hnd : (encodedRoute s p hs).Nodup) : s ∉ hs := by
  have h₂ := List.nodup_cons.mp (List.nodup_cons.mp hnd).2
  intro hsMem; apply h₂.1
  simp [List.mem_append, (physical_split_edge_mem path).2 hsMem]

structure SupportPhysicalPath (t : ℕ) (G : SimpleGraph V) (S B tail : Finset V) (source : V) where
  port : V
  helpers : List V
  path : ActualHelperPath G source port helpers
  helpers_nodup : helpers.Nodup
  source_not_helper : source ∉ helpers
  port_not_helper : port ∉ helpers
  helper_in_support : ∀ h, h ∈ helpers → h ∈ S
  helper_outside_B : ∀ h, h ∈ helpers → h ∉ B
  helper_outside_tail : ∀ h, h ∈ helpers → h ∉ tail
  port_in_B : port ∈ B

structure SupportPhysicalPathFan (t : ℕ) (G : SimpleGraph V) (S B tail : Finset V) (source : V) where
  paths : Fin t → SupportPhysicalPath t G S B tail source
  helper_disjoint : ∀ h, h ≠ source → ∀ i j, i ≠ j →
    h ∈ (paths i).helpers → h ∈ (paths j).helpers → False

private theorem physicalPathEdges_capacity {G : SimpleGraph V}
    (t : ℕ) (source : V) (S B tail : Finset V) {s p : V} {hs : List V}
    (path : ActualHelperPath G s p hs) (hT : 0 < t)
    (hsS : s ∈ S) (hsB : s ∉ B) (hsTail : s ∉ tail) (hpB : p ∈ B)
    (hSupport : ∀ h, h ∈ hs → h ∈ S) (hOutsideB : ∀ h, h ∈ hs → h ∉ B)
    (hOutsideTail : ∀ h, h ∈ hs → h ∉ tail) (hNotSource : ∀ h, h ∈ hs → h ≠ source) :
    ∀ x y, (x, y) ∈ physicalPathEdges s p hs →
      0 < networkCapacity t (supportCollectorHelperAdj G S B tail)
        (supportCollectorPortAdj G S B tail)
        (sourceNetworkSupply t source) (sourceNetworkSplit t source)
        (fun u => if u ∈ B then t else 0) x y := by
  induction path with
  | direct hadj =>
      intro x y hmem; simp [physicalPathEdges] at hmem; rcases hmem with ⟨rfl, rfl⟩
      simp [networkCapacity, supportCollectorPortAdj, hsS, hsB, hsTail, hpB, hadj, hT]
  | @step s h p hs hadj _ ih =>
      intro x y hmem; simp only [physicalPathEdges, List.mem_cons] at hmem
      rcases hmem with hFirst | hSplit | hRest
      · rcases hFirst with ⟨rfl, rfl⟩
        simp [networkCapacity, supportCollectorHelperAdj, hsS, hsB, hsTail,
          hSupport h (by simp), hOutsideB h (by simp), hOutsideTail h (by simp), hadj, hT]
      · rcases hSplit with ⟨rfl, rfl⟩
        simp [networkCapacity, sourceNetworkSplit, hNotSource h (by simp)]
      · exact ih (hSupport h (by simp)) (hOutsideB h (by simp)) (hOutsideTail h (by simp)) hpB
          (fun z hz => hSupport z (by simp [hz])) (fun z hz => hOutsideB z (by simp [hz]))
          (fun z hz => hOutsideTail z (by simp [hz])) (fun z hz => hNotSource z (by simp [hz]))
          x y hRest

noncomputable def typedRouteFan_of_supportPhysicalPaths
    (G : SimpleGraph V) (S B tail : Finset V) (t : ℕ) (source : V)
    (hT : 0 < t) (hsourceS : source ∈ S) (hsourceB : source ∉ B) (hsourceTail : source ∉ tail)
    (fan : SupportPhysicalPathFan t G S B tail source) :
    TypedRouteFan t (supportCollectorHelperAdj G S B tail)
      (supportCollectorPortAdj G S B tail) (fun u => if u ∈ B then t else 0) source where
  routes i := encodedRoute source (fan.paths i).port (fan.paths i).helpers
  chain i := encodedRoute_chain (fan.paths i).path
  route_edges_nodup i := encodedRoute_nodup (fan.paths i).path
    (fan.paths i).helpers_nodup (fan.paths i).source_not_helper
  actual_capacity i x y hmem := by
    simp only [encodedRoute, List.mem_cons, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hsrc | hspl | hphys | hport
    · rcases Prod.mk.inj hsrc with ⟨rfl, rfl⟩
      simp [networkCapacity, sourceNetworkSupply, hT]
    · rcases Prod.mk.inj hspl with ⟨rfl, rfl⟩
      simp [networkCapacity, sourceNetworkSplit, hT]
    · exact physicalPathEdges_capacity t source S B tail (fan.paths i).path hT
        hsourceS hsourceB hsourceTail (fan.paths i).port_in_B
        (fan.paths i).helper_in_support (fan.paths i).helper_outside_B
        (fan.paths i).helper_outside_tail
        (fun h hh heq => (fan.paths i).source_not_helper (heq ▸ hh)) x y hphys
    · rcases hport with hport | hbad
      · rcases Prod.mk.inj hport with ⟨rfl, rfl⟩
        simp [networkCapacity, (fan.paths i).port_in_B, hT]
      · cases hbad
  helper_split_disjoint h hne i j hij hi hj :=
    fan.helper_disjoint h hne i j hij
      ((encodedRoute_helper_split_mem (fan.paths i).path hne).mp hi)
      ((encodedRoute_helper_split_mem (fan.paths j).path hne).mp hj)
  ports i := (fan.paths i).port
  port_terminal_exact i _ := encodedRoute_port_terminal_exact (fan.paths i).path
  port_quota u := by
    by_cases hu : u ∈ B
    · simp only [if_pos hu]; exact le_trans (Finset.card_le_univ _) (by simp)
    · have hempty : (Finset.univ.filter fun i : Fin t => (fan.paths i).port = u) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq; exact hu (heq ▸ (fan.paths i).port_in_B)
      simp [hempty, hu]

/-! ### Part 5: Reverse decoding from integral flow / cut bound to physical path fan -/

private noncomputable def fixedSourceCapacity
    (t : ℕ) (G : SimpleGraph V) (S B tail : Finset V) (source : V) :
    NetworkNode V V → NetworkNode V V → ℕ :=
  networkCapacity t (supportCollectorHelperAdj G S B tail)
    (supportCollectorPortAdj G S B tail)
    (sourceNetworkSupply t source) (sourceNetworkSplit t source)
    (fun u => if u ∈ B then t else 0)

theorem positive_output_arc_shape (t : ℕ) (G : SimpleGraph V) (S B tail : Finset V)
    (source h : V) (y : NetworkNode V V)
    (hpos : 0 < fixedSourceCapacity t G S B tail source (netOutput h) y) :
    (∃ h', y = netInput h' ∧ supportCollectorHelperAdj G S B tail h h') ∨
    (∃ u, y = netPort u ∧ supportCollectorPortAdj G S B tail h u) := by
  cases y with
  | inr _ => simp [fixedSourceCapacity, networkCapacity, netOutput] at hpos
  | inl z => cases z with
    | inr u =>
      right; refine ⟨u, rfl, ?_⟩
      by_contra hn; simp [fixedSourceCapacity, networkCapacity, netOutput, netPort, hn] at hpos
    | inl z => cases z with
      | inr _ => simp [fixedSourceCapacity, networkCapacity, netOutput] at hpos
      | inl z => cases z with
        | inr h' =>
          left; refine ⟨h', rfl, ?_⟩
          by_contra hn; simp [fixedSourceCapacity, networkCapacity, netOutput, netInput, hn] at hpos
        | inl _ => simp [fixedSourceCapacity, networkCapacity, netOutput] at hpos

theorem positive_input_arc_target (t : ℕ) (G : SimpleGraph V) (S B tail : Finset V)
    (source h : V) (y : NetworkNode V V)
    (hpos : 0 < fixedSourceCapacity t G S B tail source (netInput h) y) :
    y = netOutput h := by
  cases y with
  | inr _ => simp [fixedSourceCapacity, networkCapacity, netInput] at hpos
  | inl z => cases z with
    | inr _ => simp [fixedSourceCapacity, networkCapacity, netInput] at hpos
    | inl z => cases z with
      | inr h' =>
        by_cases heq : h = h'
        · subst h'; rfl
        · simp [fixedSourceCapacity, networkCapacity, netInput, netOutput, heq] at hpos
      | inl z => cases z <;> simp [fixedSourceCapacity, networkCapacity, netInput] at hpos

theorem positive_port_arc_target (t : ℕ) (G : SimpleGraph V) (S B tail : Finset V)
    (source u : V) (y : NetworkNode V V)
    (hpos : 0 < fixedSourceCapacity t G S B tail source (netPort u) y) :
    y = netSink := by
  cases y with
  | inr _ => rfl
  | inl _ => simp [fixedSourceCapacity, networkCapacity, netPort] at hpos

theorem positive_fixed_source_target (t : ℕ) (G : SimpleGraph V) (S B tail : Finset V)
    (source : V) (y : NetworkNode V V)
    (hpos : 0 < fixedSourceCapacity t G S B tail source netSource y) :
    y = netInput source := by
  cases y with
  | inr _ => simp [fixedSourceCapacity, networkCapacity, netSource] at hpos
  | inl z => cases z with
    | inr _ => simp [fixedSourceCapacity, networkCapacity, netSource] at hpos
    | inl z => cases z with
      | inr _ => simp [fixedSourceCapacity, networkCapacity, netSource] at hpos
      | inl z => cases z with
        | inr h =>
          have hs : h = source := by
            by_contra hne
            simp [fixedSourceCapacity, networkCapacity, netSource, netInput, sourceNetworkSupply, hne] at hpos
          simp [hs]
        | inl _ => simp [fixedSourceCapacity, networkCapacity, netSource] at hpos

theorem decode_output_chain (t : ℕ) (G : SimpleGraph V) (S B tail : Finset V) (source h : V)
    {edges : List (NetworkNode V V × NetworkNode V V)}
    (chain : TypedEdgeChain (netOutput h) netSink edges)
    (hpos : ∀ e ∈ edges, 0 < fixedSourceCapacity t G S B tail source e.1 e.2) :
    ∃ port helpers, ActualHelperPath G h port helpers ∧
      (h ∈ S ∧ h ∉ B ∧ h ∉ tail) ∧
      (∀ z, z ∈ helpers → z ∈ S ∧ z ∉ B ∧ z ∉ tail) ∧
      port ∈ B ∧
      edges = physicalPathEdges h port helpers ++ [(netPort port, netSink)] := by
  cases chain with
  | @cons _ b _ es rest =>
      have hab := hpos (netOutput h, b) (by simp)
      have htail : ∀ e ∈ es, 0 < fixedSourceCapacity t G S B tail source e.1 e.2 :=
        fun e he => hpos e (by simp [he])
      rcases positive_output_arc_shape t G S B tail source h b hab with
        ⟨h', rfl, hadj⟩ | ⟨port, rfl, hadj⟩
      · cases rest with
        | @cons _ z _ es₂ rest₂ =>
            have hz := positive_input_arc_target t G S B tail source h' z
              (htail (netInput h', z) (by simp))
            subst z
            obtain ⟨port, helpers, hpath, _, hroles, hpB, heq⟩ :=
              decode_output_chain t G S B tail source h' rest₂ (fun e he => htail e (by simp [he]))
            rcases hadj with ⟨hB, hTail, hS, h'B, h'Tail, h'S, hAdj⟩
            refine ⟨port, h' :: helpers, ActualHelperPath.step hAdj hpath,
              ⟨hS, hB, hTail⟩, ?_, hpB, by simp [physicalPathEdges, heq]⟩
            intro z hz; simp only [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ⟨h'S, h'B, h'Tail⟩
            · exact hroles z hz
      · cases rest with
        | @cons _ z _ es₂ rest₂ =>
            have hz := positive_port_arc_target t G S B tail source port z
              (htail (netPort port, z) (by simp))
            subst z
            cases rest₂ with
            | nil =>
                rcases hadj with ⟨hB, hTail, hS, hpB, hAdj⟩
                exact ⟨port, [], ActualHelperPath.direct hAdj, ⟨hS, hB, hTail⟩,
                  by simp, hpB, by simp [physicalPathEdges]⟩
            | @cons _ w _ _ _ =>
                have hbad := htail (netSink, w) (by simp)
                simp [fixedSourceCapacity, networkCapacity, netSink] at hbad
termination_by edges.length

theorem decode_source_chain (t : ℕ) (G : SimpleGraph V) (S B tail : Finset V) (source : V)
    {edges : List (NetworkNode V V × NetworkNode V V)}
    (chain : TypedEdgeChain netSource netSink edges)
    (hpos : ∀ e ∈ edges, 0 < fixedSourceCapacity t G S B tail source e.1 e.2) :
    ∃ port helpers, ActualHelperPath G source port helpers ∧
      (source ∈ S ∧ source ∉ B ∧ source ∉ tail) ∧
      (∀ z, z ∈ helpers → z ∈ S ∧ z ∉ B ∧ z ∉ tail) ∧
      port ∈ B ∧ edges = encodedRoute source port helpers := by
  cases chain with
  | @cons _ b _ es rest =>
      have hb := positive_fixed_source_target t G S B tail source b
        (hpos (netSource, b) (by simp))
      subst b
      cases rest with
      | @cons _ z _ es₂ rest₂ =>
          have hz := positive_input_arc_target t G S B tail source source z
            (hpos (netInput source, z) (by simp))
          subst z
          obtain ⟨port, helpers, hpath, hrole, hroles, hpB, heq⟩ :=
            decode_output_chain t G S B tail source source rest₂
              (fun e he => hpos e (by simp [he]))
          exact ⟨port, helpers, hpath, hrole, hroles, hpB, by simp [encodedRoute, heq]⟩

theorem pathEdges_nodup_of_vertices_nodup [Quiver (NetworkNode V V)]
    {a b : NetworkNode V V} (p : Quiver.Path a b) (hnd : p.vertices.Nodup) :
    (pathEdges p).Nodup := by
  have hdrop : p.vertices.dropLast.Nodup :=
    List.Nodup.sublist (List.dropLast_sublist p.vertices) hnd
  rw [← pathEdges_map_fst p] at hdrop
  exact List.Nodup.of_map Prod.fst hdrop

private theorem pathMultiplicity_pos_of_edge_mem [Quiver (NetworkNode V V)]
    {a b : NetworkNode V V} (p : Quiver.Path a b) {x y : NetworkNode V V}
    (hmem : (x, y) ∈ pathEdges p) : 0 < pathMultiplicity p x y :=
  List.count_pos_iff.mpr hmem

private theorem pathEdges_pos_of_relationQuiver
    (f : NetworkNode V V → NetworkNode V V → ℕ) :
    letI : Quiver (NetworkNode V V) := relationQuiver (fun x y => 0 < f x y)
    ∀ {a b : NetworkNode V V} (p : Quiver.Path a b), ∀ e ∈ pathEdges p, 0 < f e.1 e.2 := by
  letI : Quiver (NetworkNode V V) := relationQuiver (fun x y => 0 < f x y)
  intro a b p
  induction p with
  | nil => simp [pathEdges]
  | cons _ edge ih =>
      intro e he; simp only [pathEdges, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact ih e he
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩; exact edge.down

/-- Every single-source integral flow yields an actual physical path fan
satisfying helper disjointness and port quota bounds. Requires `0 < t` to
extract the true source support/exclusion roles from at least one path. -/
theorem singleSourceFlow_to_supportPhysicalPathFan
    (t : ℕ) (hT : 0 < t) (G : SimpleGraph V) (S B tail : Finset V) (source : V)
    (hflow : HasSingleSourceNetworkFlow t
      (supportCollectorHelperAdj G S B tail)
      (supportCollectorPortAdj G S B tail)
      (fun u => if u ∈ B then t else 0) source) :
    ∃ fan : SupportPhysicalPathFan t G S B tail source,
      source ∈ S ∧ source ∉ B ∧ source ∉ tail ∧
      ∀ u, (Finset.univ.filter fun i : Fin t => (fan.paths i).port = u).card ≤
        (if u ∈ B then t else 0) := by
  classical
  rcases hflow with ⟨f, hcap, hdiag, hbal⟩
  letI : Quiver (NetworkNode V V) := relationQuiver (fun x y => 0 < f x y)
  obtain ⟨paths, hsimp, hdom⟩ :=
    exists_simple_unit_fin_path_decomposition f netSource netSink t (by simp [netSource, netSink]) hbal
  have hdecoded : ∀ i : Fin t, ∃ port helpers, ActualHelperPath G source port helpers ∧
      (source ∈ S ∧ source ∉ B ∧ source ∉ tail) ∧
      (∀ z, z ∈ helpers → z ∈ S ∧ z ∉ B ∧ z ∉ tail) ∧
      port ∈ B ∧ helpers.Nodup ∧ source ∉ helpers ∧ port ∉ helpers ∧
      pathEdges (paths i) = encodedRoute source port helpers := by
    intro i
    have hpos : ∀ e ∈ pathEdges (paths i), 0 < fixedSourceCapacity t G S B tail source e.1 e.2 := by
      intro e he
      have hpe := pathEdges_pos_of_relationQuiver f (paths i) e he
      have hne : e.1 ≠ e.2 := fun heq => by rw [← heq, hdiag] at hpe; omega
      exact lt_of_lt_of_le hpe (hcap e.1 e.2 hne)
    obtain ⟨port, helpers, hpath, hsrcRole, hroles, hpB, heq⟩ :=
      decode_source_chain t G S B tail source (pathEdges_typed_chain (paths i)) hpos
    have hrouteNodup : (encodedRoute source port helpers).Nodup :=
      heq ▸ pathEdges_nodup_of_vertices_nodup (paths i) (hsimp i)
    have hphys : (physicalPathEdges source port helpers).Nodup :=
      (List.nodup_append'.mp (List.nodup_cons.mp (List.nodup_cons.mp hrouteNodup).2).2).1
    exact ⟨port, helpers, hpath, hsrcRole, hroles, hpB,
      physicalPathEdges_nodup_implies_helpers_nodup hpath hphys,
      encodedRoute_source_not_helper hpath hrouteNodup,
      fun hz => (hroles port hz).2.1 hpB, heq⟩
  choose ports hports using hdecoded
  choose helpers hdata using hports
  have hsourceRole := (hdata ⟨0, hT⟩).2.1
  let physical : Fin t → SupportPhysicalPath t G S B tail source := fun i =>
    let d := hdata i
    ⟨ports i, helpers i, d.1, d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2.1,
     fun h hh => (d.2.2.1 h hh).1, fun h hh => (d.2.2.1 h hh).2.1,
     fun h hh => (d.2.2.1 h hh).2.2, d.2.2.2.1⟩
  refine ⟨⟨physical, ?_⟩, hsourceRole.1, hsourceRole.2.1, hsourceRole.2.2, ?_⟩
  · intro h hne i j hij hmemi hmemj
    have hei : (netInput h, netOutput h) ∈ pathEdges (paths i) := by
      rw [(hdata i).2.2.2.2.2.2.2]
      exact (encodedRoute_helper_split_mem (hdata i).1 hne).2 hmemi
    have hej : (netInput h, netOutput h) ∈ pathEdges (paths j) := by
      rw [(hdata j).2.2.2.2.2.2.2]
      exact (encodedRoute_helper_split_mem (hdata j).1 hne).2 hmemj
    have hpi := pathMultiplicity_pos_of_edge_mem (paths i) hei
    have hpj := pathMultiplicity_pos_of_edge_mem (paths j) hej
    have hmulti : 2 ≤ finPathFamilyMultiplicity paths (netInput h) (netOutput h) := by
      let s : Finset (Fin t) := {i, j}
      have hsumle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (f := fun k => pathMultiplicity (paths k) (netInput h) (netOutput h))
        (fun _ _ _ => Nat.zero_le _)
      have hsum : (∑ k ∈ s, pathMultiplicity (paths k) (netInput h) (netOutput h)) =
          pathMultiplicity (paths i) (netInput h) (netOutput h) +
          pathMultiplicity (paths j) (netInput h) (netOutput h) := by simp [s, hij]
      change _ ≤ ∑ k, _; omega
    have hcapArc : f (netInput h) (netOutput h) ≤
        fixedSourceCapacity t G S B tail source (netInput h) (netOutput h) :=
      hcap (netInput h) (netOutput h) (by simp [netInput, netOutput])
    have hdomArc := hdom (netInput h) (netOutput h)
    have hsplitcap : fixedSourceCapacity t G S B tail source (netInput h) (netOutput h) = 1 := by
      simp [fixedSourceCapacity, networkCapacity, sourceNetworkSplit, hne]
    rw [hsplitcap] at hcapArc; omega
  · intro u
    have hmult : ∀ i, pathMultiplicity (paths i) (netPort u) netSink =
        if ports i = u then 1 else 0 := by
      intro i
      have hterm : (netPort u, netSink) ∈ pathEdges (paths i) ↔ ports i = u := by
        rw [(hdata i).2.2.2.2.2.2.2]
        exact encodedRoute_port_terminal_exact (hdata i).1
      by_cases hpu : ports i = u
      · have hp := pathMultiplicity_pos_of_edge_mem (paths i) (hterm.mpr hpu)
        have hle := simplePathMultiplicity_le_one (paths i) (hsimp i) (netPort u) netSink
        simp [hpu]; omega
      · have hz : pathMultiplicity (paths i) (netPort u) netSink = 0 :=
          List.count_eq_zero_of_not_mem (fun hm => hpu (hterm.mp hm))
        simp [hpu, hz]
    have hcard : (Finset.univ.filter fun i : Fin t => (physical i).port = u).card =
        finPathFamilyMultiplicity paths (netPort u) netSink := by
      show (Finset.univ.filter fun i : Fin t => ports i = u).card = _
      simp [finPathFamilyMultiplicity, hmult]
    by_cases hu : u ∈ B
    · have hcapArc : f (netPort u) netSink ≤
          fixedSourceCapacity t G S B tail source (netPort u) netSink :=
        hcap (netPort u) netSink (by simp [netPort, netSink])
      have hdomArc := hdom (netPort u) netSink
      have hportcap : fixedSourceCapacity t G S B tail source (netPort u) netSink = t := by
        simp [fixedSourceCapacity, networkCapacity, hu]
      rw [hportcap] at hcapArc; simp [hu]; omega
    · have hempty : (Finset.univ.filter fun i : Fin t => (physical i).port = u) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro heq; exact hu (heq ▸ (physical i).port_in_B)
      simp [hempty, hu]

/-- Reverse realization theorem: for `0 < t`, all-packet-cut single-source
eligibility implies existence of an actual physical path fan with verified
source roles and port quotas. -/
theorem singleSourceCutBound_to_supportPhysicalPathFan
    (t : ℕ) (hT : 0 < t) (G : SimpleGraph V) (S B tail : Finset V) (source : V)
    (hEligible : SingleSourceCutBound t
      (supportCollectorHelperAdj G S B tail)
      (supportCollectorPortAdj G S B tail)
      (fun u => if u ∈ B then t else 0) source) :
    ∃ fan : SupportPhysicalPathFan t G S B tail source,
      source ∈ S ∧ source ∉ B ∧ source ∉ tail ∧
      ∀ u, (Finset.univ.filter fun i : Fin t => (fan.paths i).port = u).card ≤
        (if u ∈ B then t else 0) := by
  classical
  let cap := fixedSourceCapacity t G S B tail source
  have hcut : ∀ T : Finset (NetworkNode V V),
      netSource ∈ T → netSink ∉ T → t ≤ directedCutCapacity cap T := by
    intro T hsource hsink
    rw [directedCut_eq_typedCut]
    dsimp only [cap, fixedSourceCapacity]
    rw [typedCutCapacity_eq_packetCut t _ _ _ _ _ T hsource hsink]
    exact hEligible (packetCutOf T)
  obtain ⟨f, hcap, hdiag, hbal⟩ := exists_integralFlow_of_cutBounds cap netSource netSink t hcut
  exact singleSourceFlow_to_supportPhysicalPathFan t hT G S B tail source ⟨f, hcap, hdiag, hbal⟩

/-- Exact certificate-language equivalence for fixed support and positive quota `t > 0`. -/
theorem singleSourceCutBound_iff_physicalPathFan
    (t : ℕ) (hT : 0 < t) (G : SimpleGraph V) (S B tail : Finset V) (source : V) :
    SingleSourceCutBound t
        (supportCollectorHelperAdj G S B tail)
        (supportCollectorPortAdj G S B tail)
        (fun u => if u ∈ B then t else 0) source ↔
      ∃ fan : SupportPhysicalPathFan t G S B tail source,
        source ∈ S ∧ source ∉ B ∧ source ∉ tail ∧
        ∀ u, (Finset.univ.filter fun i : Fin t => (fan.paths i).port = u).card ≤
          (if u ∈ B then t else 0) := by
  constructor
  · exact singleSourceCutBound_to_supportPhysicalPathFan t hT G S B tail source
  · rintro ⟨fan, hsourceS, hsourceB, hsourceTail, _⟩
    exact singleSourceNetworkFlow_implies_cutBound t _ _ _ source
      (typedRouteFan_networkFlow t _ _ _ source
        (typedRouteFan_of_supportPhysicalPaths G S B tail t source hT
          hsourceS hsourceB hsourceTail fan))

end PaperT3.Collector
