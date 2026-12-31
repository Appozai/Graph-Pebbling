import SelectedFanOptimality

/-! Bounded integral supersolution row systems and shared-stock families of
failure certificates for selected one-fan architectures.
Scope: a failure certificate rules out precisely the listed selected
architecture(s); ordinary unsolvability over all legal plays requires a
separate completeness theorem. -/

namespace PaperT3.Fan

open PaperT3
open PaperT3.Trees
open PaperT3.Trees.DirectedOptimality

universe u
variable {V : Type u}

/-! ### Arithmetic mass bounds -/

mutual
  def physicalTreeMass (C : Config V) : RootedTree V → ℕ
    | .node v children => C v + physicalForestMass C children
  def physicalForestMass (C : Config V) : RootedForest V → ℕ
    | .nil => 0
    | .cons tree rest => physicalTreeMass C tree + physicalForestMass C rest
end

mutual
  theorem physicalTreeMass_eq_vertices [DecidableEq V] (C : Config V)
      (tree : RootedTree V) :
      physicalTreeMass C tree = ((treeVertices tree).map C).sum := by
    cases tree with
    | node _ children =>
        simp [physicalTreeMass, treeVertices, physicalForestMass_eq_vertices]
  theorem physicalForestMass_eq_vertices [DecidableEq V] (C : Config V)
      (forest : RootedForest V) :
      physicalForestMass C forest = ((forestVertices forest).map C).sum := by
    cases forest with
    | nil => rfl
    | cons tree rest =>
        change physicalTreeMass C tree + physicalForestMass C rest =
          ((treeVertices tree ++ forestVertices rest).map C).sum
        simp only [List.map_append, List.sum_append]
        rw [physicalTreeMass_eq_vertices, physicalForestMass_eq_vertices]
end

mutual
  def fanTreeMass : FanTree → ℕ
    | .node stock _ children => stock + fanForestMass children
  def fanForestMass : List FanTree → ℕ
    | [] => 0
    | child :: rest => fanTreeMass child + fanForestMass rest
end

mutual
  theorem fanTreeMass_encodePhysical [DecidableEq V] (C : Config V) (targets : List V)
      (tree : RootedTree V) :
      fanTreeMass (encodePhysicalTree C targets tree) = physicalTreeMass C tree := by
    cases tree with
    | node _ children =>
        simp [encodePhysicalTree, fanTreeMass, physicalTreeMass, physicalForestMass_encodePhysical]
  theorem physicalForestMass_encodePhysical [DecidableEq V] (C : Config V)
      (targets : List V) (forest : RootedForest V) :
      fanForestMass (encodePhysicalForest C targets forest) = physicalForestMass C forest := by
    cases forest with
    | nil => rfl
    | cons tree rest =>
        change fanTreeMass (encodePhysicalTree C targets tree) +
          fanForestMass (encodePhysicalForest C targets rest) =
          physicalTreeMass C tree + physicalForestMass C rest
        rw [fanTreeMass_encodePhysical, physicalForestMass_encodePhysical]
end

theorem fanForestMass_drop_le (children : List FanTree) (n : ℕ) :
    fanForestMass (children.drop n) ≤ fanForestMass children := by
  induction children generalizing n with
  | nil => simp [fanForestMass]
  | cons _ rest ih =>
      cases n with
      | zero => simp [fanForestMass]
      | succ n =>
          have h := ih n
          simp only [List.drop, fanForestMass] at h ⊢; omega

def suffixOfLen (children : List FanTree) (i : ℕ) : List FanTree :=
  children.drop (children.length - i)

theorem suffixOfLen_full (children : List FanTree) :
    suffixOfLen children children.length = children := by simp [suffixOfLen]

theorem suffixOfLen_cons_tail (child : FanTree) (rest : List FanTree) :
    suffixOfLen (child :: rest) rest.length = rest := by simp [suffixOfLen]

theorem suffixOfLen_cons_eq (child : FanTree) (rest : List FanTree) {i : ℕ}
    (hi : i ≤ rest.length) :
    suffixOfLen (child :: rest) i = suffixOfLen rest i := by
  have hlen : (child :: rest).length = rest.length + 1 := by simp
  have hsub : rest.length + 1 - i = rest.length - i + 1 := by omega
  simp [suffixOfLen, hlen, hsub]

mutual
  theorem fanAllocationOutput_le_mass_budget {tree : FanTree}
      (allocation : FanAllocation tree) :
      fanAllocationOutput allocation ≤ fanTreeMass tree + fanAllocationBudget allocation := by
    cases tree with
    | node _ _ _ =>
        cases allocation with
        | node _ kids =>
            have hk := fanForestOutput_le_mass_budget kids
            simp only [fanAllocationOutput, fanAllocationBudget, fanTreeMass]; omega
  theorem fanForestOutput_le_mass_budget {children : List FanTree}
      (allocation : FanForestAllocation children) :
      fanForestOutput allocation ≤ fanForestMass children + fanForestBudget allocation := by
    cases children with
    | nil => cases allocation; simp [fanForestOutput, fanForestMass, fanForestBudget]
    | cons _ _ =>
        cases allocation with
        | cons head tail =>
            have hh := fanAllocationOutput_le_mass_budget head
            have ht := fanForestOutput_le_mass_budget tail
            simp only [fanForestOutput, fanForestMass, fanForestBudget]; omega
end

theorem response_le_mass_add_budget (tree : FanTree) (b : ℕ) :
    response tree b ≤ fanTreeMass tree + b := by
  obtain ⟨allocation, _, hbudget, houtput⟩ := fanAllocation_attained tree b
  rw [← houtput]
  exact le_trans (fanAllocationOutput_le_mass_budget allocation) (Nat.add_le_add_left hbudget _)

theorem childResponse_le_mass_add_budget (children : List FanTree) (b : ℕ) :
    childResponse children b ≤ fanForestMass children + b := by
  induction children generalizing b with
  | nil => simp [childResponse, fanForestMass]
  | cons child rest ih =>
      obtain ⟨k, _, hmax⟩ := maxUpTo_attained
        (fun k => childResponse rest (b - k) + response child k / 2) b
      change maxUpTo (fun k => childResponse rest (b - k) + response child k / 2) b ≤ _
      rw [← hmax]
      have hr := ih (b - k)
      have hc := response_le_mass_add_budget child k
      simp only [fanForestMass]; omega

/-! ### Exact feeder floor rows -/

mutual
  inductive FeederRows : FanTree → Type where
    | node {stock : ℕ} {target : Bool} {children : List FanTree}
        (harvest half : ℕ) (kids : FeederForestRows children) :
        FeederRows (.node stock target children)
  inductive FeederForestRows : List FanTree → Type where
    | nil : FeederForestRows []
    | cons {child : FanTree} {rest : List FanTree}
        (head : FeederRows child) (tail : FeederForestRows rest) :
        FeederForestRows (child :: rest)
end

mutual
  def feederRowsHarvest : {tree : FanTree} → FeederRows tree → ℕ
    | _, .node h _ _ => h
  def feederRowsHalf : {tree : FanTree} → FeederRows tree → ℕ
    | _, .node _ z _ => z
  def feederForestHalves : {children : List FanTree} → FeederForestRows children → ℕ
    | _, .nil => 0
    | _, .cons head tail => feederRowsHalf head + feederForestHalves tail
end

mutual
  def feederRowsGood : (tree : FanTree) → FeederRows tree → ℕ → Prop
    | .node stock _ children, .node h z kids, M =>
        h ≤ M ∧ z ≤ M / 2 ∧ 2 * z ≤ h ∧ h ≤ 2 * z + 1 ∧
        h = stock + feederForestHalves kids ∧ feederForestRowsGood children kids M
  def feederForestRowsGood : (children : List FanTree) →
      FeederForestRows children → ℕ → Prop
    | [], .nil, _ => True
    | child :: rest, .cons head tail, M =>
        feederRowsGood child head M ∧ feederForestRowsGood rest tail M
end

mutual
  def greedyFanTreeStock : FanTree → ℕ
    | .node stock _ children => stock + greedyFanForestStock children
  def greedyFanForestStock : List FanTree → ℕ
    | [] => 0
    | child :: rest => greedyFanTreeStock child / 2 + greedyFanForestStock rest
end

mutual
  theorem greedyFanTreeStock_le_mass (tree : FanTree) :
      greedyFanTreeStock tree ≤ fanTreeMass tree := by
    cases tree with
    | node stock _ children =>
        simp only [greedyFanTreeStock, fanTreeMass]
        exact Nat.add_le_add_left (greedyFanForestStock_le_mass children) stock
  theorem greedyFanForestStock_le_mass (children : List FanTree) :
      greedyFanForestStock children ≤ fanForestMass children := by
    cases children with
    | nil => rfl
    | cons child rest =>
        simp only [greedyFanForestStock, fanForestMass]
        have hc := greedyFanTreeStock_le_mass child
        have hr := greedyFanForestStock_le_mass rest; omega
end

mutual
  theorem feederRowsGood_exact {tree : FanTree} (rows : FeederRows tree) (M : ℕ)
      (hrows : feederRowsGood tree rows M) :
      feederRowsHarvest rows = greedyFanTreeStock tree ∧
      feederRowsHalf rows = greedyFanTreeStock tree / 2 := by
    cases tree with
    | node stock target children =>
        cases rows with
        | node h z kids =>
            rcases hrows with ⟨_, _, hzlo, hzhi, heq, hkids⟩
            have hh : h = greedyFanTreeStock (.node stock target children) := by
              rw [heq, feederForestRowsGood_halves_eq kids M hkids]; rfl
            exact ⟨hh, by simp only [feederRowsHalf]; rw [← hh]; omega⟩
  theorem feederForestRowsGood_halves_eq {children : List FanTree}
      (rows : FeederForestRows children) (M : ℕ)
      (hrows : feederForestRowsGood children rows M) :
      feederForestHalves rows = greedyFanForestStock children := by
    cases children with
    | nil => cases rows; rfl
    | cons child rest =>
        cases rows with
        | cons head tail =>
            simp only [feederForestHalves, greedyFanForestStock]
            rw [(feederRowsGood_exact head M hrows.1).2,
                feederForestRowsGood_halves_eq tail M hrows.2]
end

theorem feederRowsGood_harvest_bound {tree : FanTree} (rows : FeederRows tree)
    (M : ℕ) (hrows : feederRowsGood tree rows M) : feederRowsHarvest rows ≤ M := by
  cases tree; cases rows; exact hrows.1

mutual
  def exactFeederRows : (tree : FanTree) → FeederRows tree
    | .node stock target children =>
        .node (greedyFanTreeStock (.node stock target children))
          (greedyFanTreeStock (.node stock target children) / 2)
          (exactFeederForestRows children)
  def exactFeederForestRows : (children : List FanTree) → FeederForestRows children
    | [] => .nil
    | child :: rest => .cons (exactFeederRows child) (exactFeederForestRows rest)
end

theorem exactFeederForestRows_halves (children : List FanTree) :
    feederForestHalves (exactFeederForestRows children) = greedyFanForestStock children := by
  induction children with
  | nil => rfl
  | cons child _ ih =>
      cases child
      simp [exactFeederForestRows, exactFeederRows, feederForestHalves,
        feederRowsHalf, greedyFanForestStock, ih]

mutual
  theorem exactFeederRows_good (tree : FanTree) (M : ℕ)
      (hmass : fanTreeMass tree ≤ M) :
      feederRowsGood tree (exactFeederRows tree) M := by
    cases tree with
    | node stock target children =>
        have hk := exactFeederForestRows_good children M (by simp only [fanTreeMass] at hmass; omega)
        have hg := greedyFanTreeStock_le_mass (.node stock target children)
        simp only [exactFeederRows, feederRowsGood]
        refine ⟨by omega, Nat.div_le_div_right (le_trans hg hmass), by omega, by omega, ?_, hk⟩
        simp only [greedyFanTreeStock]; rw [exactFeederForestRows_halves]
  theorem exactFeederForestRows_good (children : List FanTree) (M : ℕ)
      (hmass : fanForestMass children ≤ M) :
      feederForestRowsGood children (exactFeederForestRows children) M := by
    cases children with
    | nil => simp [exactFeederForestRows, feederForestRowsGood]
    | cons child rest =>
        simp only [fanForestMass] at hmass
        simp only [exactFeederForestRows, feederForestRowsGood]
        exact ⟨exactFeederRows_good child M (by omega), exactFeederForestRows_good rest M (by omega)⟩
end

mutual
  theorem greedyFanTreeStock_encodePhysical [DecidableEq V] (C : Config V)
      (targets : List V) (tree : RootedTree V) :
      greedyFanTreeStock (encodePhysicalTree C targets tree) = greedyTreeStock C tree := by
    cases tree with
    | node _ children =>
        simp only [encodePhysicalTree, greedyFanTreeStock, greedyTreeStock]
        rw [greedyFanForestStock_encodePhysical]
  theorem greedyFanForestStock_encodePhysical [DecidableEq V] (C : Config V)
      (targets : List V) (forest : RootedForest V) :
      greedyFanForestStock (encodePhysicalForest C targets forest) =
        greedyForestGain C forest := by
    cases forest with
    | nil => rfl
    | cons tree rest =>
        simp only [encodePhysicalForest, greedyFanForestStock, greedyForestGain]
        rw [greedyFanTreeStock_encodePhysical, greedyFanForestStock_encodePhysical,
          floorHalf_eq_div_two]
end

/-! ### Typed downstream supersolution rows -/

mutual
  inductive FanResponseRows : FanTree → Type where
    | node {stock : ℕ} {target : Bool} {children : List FanTree}
        (q z : ℕ → ℕ) (h : ℕ → ℕ → ℕ)
        (kids : FanResponseForestRows children) :
        FanResponseRows (.node stock target children)
  inductive FanResponseForestRows : List FanTree → Type where
    | nil : FanResponseForestRows []
    | cons {child : FanTree} {rest : List FanTree}
        (head : FanResponseRows child) (tail : FanResponseForestRows rest) :
        FanResponseForestRows (child :: rest)
end

mutual
  def responseRowsQ : {tree : FanTree} → FanResponseRows tree → ℕ → ℕ
    | _, .node q _ _ _ => q
  def responseRowsZ : {tree : FanTree} → FanResponseRows tree → ℕ → ℕ
    | _, .node _ z _ _ => z
end

mutual
  def responsePrefixRowsGood : (children : List FanTree) →
      FanResponseForestRows children → (ℕ → ℕ → ℕ) → ℕ → Prop
    | [], .nil, h, J => ∀ b, b ≤ J → h 0 b = 0
    | child :: rest, .cons head tail, h, J =>
        (∀ b, b ≤ J → ∀ k, k ≤ b →
          h (child :: rest).length b ≥ h rest.length (b - k) + responseRowsZ head k) ∧
        responsePrefixRowsGood rest tail h J
  def responseForestRowsGood : (children : List FanTree) →
      FanResponseForestRows children → ℕ → ℕ → Prop
    | [], .nil, _, _ => True
    | child :: rest, .cons head tail, J, K =>
        responseRowsGood child head J K ∧ responseForestRowsGood rest tail J K
  def responseRowsGood : (tree : FanTree) → FanResponseRows tree → ℕ → ℕ → Prop
    | .node stock target children, .node q z h kids, J, K =>
        (∀ b, b ≤ J → q b ≤ K ∧ z b ≤ K / 2 ∧
          2 * z b ≤ q b ∧ q b ≤ 2 * z b + 1) ∧
        (∀ b, b ≤ J → ∀ i, i ≤ children.length → h i b ≤ K) ∧
        responsePrefixRowsGood children kids h J ∧
        (∀ b, b ≤ J →
          if target then
            ∀ a, a ≤ b → stock + a + h children.length (b - a) ≤ q b
          else stock + h children.length b ≤ q b) ∧
        responseForestRowsGood children kids J K
end

theorem responsePrefixRowsGood_congr (children : List FanTree)
    (rows : FanResponseForestRows children) (h h' : ℕ → ℕ → ℕ) (J : ℕ)
    (heq : ∀ i, i ≤ children.length → ∀ b, b ≤ J → h i b = h' i b)
    (hgood : responsePrefixRowsGood children rows h J) :
    responsePrefixRowsGood children rows h' J := by
  induction children with
  | nil =>
      cases rows; intro b hb; rw [← heq 0 (by simp) b hb]; exact hgood b hb
  | cons child rest ih =>
      cases rows with
      | cons head tail =>
          refine ⟨fun b hb k hk => ?_, ih tail (fun i hi b hb => heq i (by simp; omega) b hb) hgood.2⟩
          rw [← heq (child :: rest).length (by simp) b hb]
          rw [← heq rest.length (by simp) (b - k) (by omega)]
          exact hgood.1 b hb k hk

mutual
  def exactResponseRows : (tree : FanTree) → FanResponseRows tree
    | .node stock target children =>
        .node (fun b => response (.node stock target children) b)
          (fun b => response (.node stock target children) b / 2)
          (fun i b => childResponse (suffixOfLen children i) b)
          (exactResponseForestRows children)
  def exactResponseForestRows : (children : List FanTree) → FanResponseForestRows children
    | [] => .nil
    | child :: rest => .cons (exactResponseRows child) (exactResponseForestRows rest)
end

theorem responseRowsQ_exact (tree : FanTree) (b : ℕ) :
    responseRowsQ (exactResponseRows tree) b = response tree b := by cases tree; rfl

theorem responseRowsZ_exact (tree : FanTree) (b : ℕ) :
    responseRowsZ (exactResponseRows tree) b = response tree b / 2 := by cases tree; rfl

theorem exactResponsePrefixRowsGood (children : List FanTree) (J : ℕ) :
    responsePrefixRowsGood children (exactResponseForestRows children)
      (fun i b => childResponse (suffixOfLen children i) b) J := by
  induction children with
  | nil => intro b _; simp [suffixOfLen, childResponse]
  | cons child rest ih =>
      let hfull : ℕ → ℕ → ℕ := fun i b => childResponse (suffixOfLen (child :: rest) i) b
      have htail : responsePrefixRowsGood rest (exactResponseForestRows rest) hfull J :=
        responsePrefixRowsGood_congr rest (exactResponseForestRows rest)
          (fun i b => childResponse (suffixOfLen rest i) b) hfull J
          (fun i hi b _ => congrArg (fun xs => childResponse xs b)
            (suffixOfLen_cons_eq child rest hi).symm) ih
      refine ⟨fun b _ k hk => ?_, htail⟩
      change childResponse (suffixOfLen (child :: rest) (child :: rest).length) b ≥
        childResponse (suffixOfLen (child :: rest) rest.length) (b - k) +
          responseRowsZ (exactResponseRows child) k
      rw [suffixOfLen_full, suffixOfLen_cons_tail, responseRowsZ_exact]
      exact sharedConvolution_upper (childResponse rest) (fun k => response child k / 2) hk

mutual
  theorem exactResponseRows_good (tree : FanTree) (M J : ℕ)
      (hmass : fanTreeMass tree ≤ M) (hJ : J ≤ M / 2) :
      responseRowsGood tree (exactResponseRows tree) J (M + J) := by
    cases tree with
    | node stock target children =>
        have hchildMass : fanForestMass children ≤ M := by simp only [fanTreeMass] at hmass; omega
        have hqbound : ∀ b, b ≤ J → response (.node stock target children) b ≤ M + J :=
          fun b hb => le_trans (response_le_mass_add_budget _ _) (by omega)
        refine ⟨?_, ?_, exactResponsePrefixRowsGood children J, ?_,
                exactResponseForestRows_good children M J hchildMass hJ⟩
        · intro b hb
          dsimp only
          have hq := hqbound b hb
          exact ⟨hq, Nat.div_le_div_right hq, by omega, by omega⟩
        · intro b hb i _
          have hms : fanForestMass (suffixOfLen children i) ≤ M :=
            le_trans (by simpa [suffixOfLen] using fanForestMass_drop_le children (children.length - i)) hchildMass
          exact le_trans (childResponse_le_mass_add_budget _ b) (by omega)
        · intro b _
          dsimp only
          rw [response_node_eq]
          cases target with
          | false => simp [suffixOfLen_full]
          | true =>
              intro a ha
              have hmax := maxUpTo_upper (fun a => a + childResponse children (b - a))
                (b := b) (k := a) ha
              simp only [suffixOfLen_full, ite_true]; omega

  theorem exactResponseForestRows_good (children : List FanTree) (M J : ℕ)
      (hmass : fanForestMass children ≤ M) (hJ : J ≤ M / 2) :
      responseForestRowsGood children (exactResponseForestRows children) J (M + J) := by
    cases children with
    | nil => trivial
    | cons child rest =>
        simp only [fanForestMass] at hmass
        exact ⟨exactResponseRows_good child M J (by omega) hJ,
               exactResponseForestRows_good rest M J (by omega) hJ⟩
end

theorem responseRowsGood_floor {tree : FanTree} (rows : FanResponseRows tree)
    (J K : ℕ) (hrows : responseRowsGood tree rows J K) {b : ℕ} (hb : b ≤ J) :
    2 * responseRowsZ rows b ≤ responseRowsQ rows b ∧
      responseRowsQ rows b ≤ 2 * responseRowsZ rows b + 1 := by
  cases tree; cases rows; exact (hrows.1 b hb).2.2

theorem responseRowsGood_q_bound {tree : FanTree} (rows : FanResponseRows tree)
    (J K : ℕ) (hrows : responseRowsGood tree rows J K) {b : ℕ} (hb : b ≤ J) :
    responseRowsQ rows b ≤ K := by
  cases tree; cases rows; exact (hrows.1 b hb).1

mutual
  theorem responseRowsGood_dominate (tree : FanTree) (rows : FanResponseRows tree)
      (J K : ℕ) (hrows : responseRowsGood tree rows J K) :
      ∀ b, b ≤ J → response tree b ≤ responseRowsQ rows b := by
    cases tree with
    | node stock target children =>
        cases rows with
        | node q z h kids =>
            rcases hrows with ⟨_, _, hprefix, hnode, hkids⟩
            intro b hb
            cases target with
            | false =>
                simp only [response, responseRowsQ]
                exact le_trans (Nat.add_le_add_left
                  (responseForestRowsGood_dominate children kids h J K hkids hprefix b hb) stock)
                  (hnode b hb)
            | true =>
                simp only [ite_true] at hnode
                simp only [response, responseRowsQ, ite_true]
                have hpoint : ∀ a, a ≤ b → a + childResponse children (b - a) ≤ q b - stock := by
                  intro a ha
                  have hforest := responseForestRowsGood_dominate children kids h J K
                    hkids hprefix (b - a) (by omega)
                  have hrow := hnode b hb a ha; omega
                have hmax := maxUpTo_le_of_forall_le
                  (fun a => a + childResponse children (b - a)) b (q b - stock) hpoint
                have hzeroRow := hnode b hb 0 (by omega); omega

  theorem responseForestRowsGood_dominate (children : List FanTree)
      (rows : FanResponseForestRows children) (h : ℕ → ℕ → ℕ) (J K : ℕ)
      (hrows : responseForestRowsGood children rows J K)
      (hprefix : responsePrefixRowsGood children rows h J) :
      ∀ b, b ≤ J → childResponse children b ≤ h children.length b := by
    cases children with
    | nil => cases rows; intro b hb; simp [childResponse, hprefix b hb]
    | cons child rest =>
        cases rows with
        | cons head tail =>
            intro b hb
            change maxUpTo (fun k => childResponse rest (b - k) + response child k / 2) b ≤
              h (child :: rest).length b
            apply maxUpTo_le_of_forall_le
            intro k hk
            have hrest := responseForestRowsGood_dominate rest tail h J K
              hrows.2 hprefix.2 (b - k) (by omega)
            have hchild := responseRowsGood_dominate child head J K hrows.1 k (by omega)
            have hpair := responseRowsGood_floor head J K hrows.1 (b := k) (by omega)
            have hstep := hprefix.1 b hb k hk
            omega
end

/-! ### Bounded one-hot failure certificates and shared-stock families -/

def selectedBudgetDelta (selected i : ℕ) : ℕ := if i = selected then 1 else 0

theorem half_eq_of_floor_bounds {b n : ℕ} (hlo : 2 * b ≤ n) (hhi : n ≤ 2 * b + 1) :
    b = n / 2 := by omega

/-- Bounded integral supersolution row system with exact feeder floors and a
big-M one-hot selector activating half the feeder harvest. -/
structure BoundedFailureCertificate (feeder downstream : FanTree) (M : ℕ) where
  feederRows : FeederRows feeder
  responseRows : FanResponseRows downstream
  budget : ℕ
  budget_le : budget ≤ M / 2
  feeder_good : feederRowsGood feeder feederRows M
  response_good : responseRowsGood downstream responseRows (M / 2) (M + M / 2)
  selected_floor_low : 2 * budget ≤ feederRowsHarvest feederRows
  selected_floor_high : feederRowsHarvest feederRows ≤ 2 * budget + 1
  selector_rows : ∀ i, i ≤ M / 2 →
    2 * i ≤ feederRowsHarvest feederRows + (M + 1) * (1 - selectedBudgetDelta budget i) ∧
    feederRowsHarvest feederRows ≤ 2 * i + 1 + (M + 1) * (1 - selectedBudgetDelta budget i) ∧
    responseRowsQ responseRows i ≤ (M + M / 2) * (1 - selectedBudgetDelta budget i)

theorem boundedFailureCertificate_iff_response_zero
    (feeder downstream : FanTree) (M : ℕ)
    (hmass : fanTreeMass feeder + fanTreeMass downstream ≤ M) :
    Nonempty (BoundedFailureCertificate feeder downstream M) ↔
      response downstream (greedyFanTreeStock feeder / 2) = 0 := by
  constructor
  · rintro ⟨cert⟩
    have hexact := feederRowsGood_exact cert.feederRows M cert.feeder_good
    have hbudget : cert.budget = greedyFanTreeStock feeder / 2 :=
      half_eq_of_floor_bounds (by simpa [hexact.1] using cert.selected_floor_low)
        (by simpa [hexact.1] using cert.selected_floor_high)
    have hsel := cert.selector_rows cert.budget cert.budget_le
    simp only [selectedBudgetDelta, ↓reduceIte, Nat.sub_self, Nat.mul_zero] at hsel
    have hdom := responseRowsGood_dominate downstream cert.responseRows
      (M / 2) (M + M / 2) cert.response_good cert.budget cert.budget_le
    rw [hbudget] at hdom hsel; omega
  · intro hzero
    let fr := exactFeederRows feeder
    let rr := exactResponseRows downstream
    let b := greedyFanTreeStock feeder / 2
    have hfg := exactFeederRows_good feeder M (by omega)
    have hrg := exactResponseRows_good downstream M (M / 2) (by omega) le_rfl
    have hb : b ≤ M / 2 :=
      Nat.div_le_div_right (le_trans (greedyFanTreeStock_le_mass feeder) (by omega))
    have hharvest : feederRowsHarvest fr = greedyFanTreeStock feeder :=
      (feederRowsGood_exact fr M hfg).1
    refine ⟨⟨fr, rr, b, hb, hfg, hrg, by rw [hharvest]; omega, by rw [hharvest]; omega, ?_⟩⟩
    intro i hi
    by_cases heq : i = b
    · subst i
      have hq : responseRowsQ rr b = 0 := by simpa [rr, b, responseRowsQ_exact] using hzero
      simp only [selectedBudgetDelta, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      exact ⟨by rw [hharvest]; omega, by rw [hharvest]; omega, by omega⟩
    · have hqbound := responseRowsGood_q_bound rr (M / 2) (M + M / 2) hrg hi
      have hharvestBound := feederRowsGood_harvest_bound fr M hfg
      simp only [selectedBudgetDelta, heq, ↓reduceIte, Nat.sub_zero, Nat.mul_one]
      exact ⟨by omega, by omega, by omega⟩

theorem encodedPhysicalTrees_mass_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Config V) (targets : List V)
    (feeder downstream : RootedTree V)
    (feederValid : TreeValid G feeder) (downstreamValid : TreeValid G downstream)
    (hdisjoint : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder)
    {M : ℕ} (hmass : mass C ≤ M) :
    fanTreeMass (encodePhysicalTree C targets feeder) +
      fanTreeMass (encodePhysicalTree C targets downstream) ≤ M := by
  let vertices := treeVertices feeder ++ treeVertices downstream
  have hnodup : vertices.Nodup := List.nodup_append.mpr
    ⟨treeVertices_nodup_of_valid feeder feederValid,
     treeVertices_nodup_of_valid downstream downstreamValid,
     fun a ha b hb hab => hdisjoint a (hab ▸ hb) ha⟩
  have hencode : fanTreeMass (encodePhysicalTree C targets feeder) +
      fanTreeMass (encodePhysicalTree C targets downstream) = (vertices.map C).sum := by
    simp only [fanTreeMass_encodePhysical, physicalTreeMass_eq_vertices]
    dsimp [vertices]; simp [List.map_append, List.sum_append]
  have hlist : (vertices.map C).sum = ∑ v ∈ vertices.toFinset, C v :=
    (List.sum_toFinset C hnodup).symm
  rw [hencode, hlist]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Nat.zero_le _)) hmass

/-- Loss means every run in the explicitly selected feeder/fan/downstream move
class leaves zero stock at the downstream root. -/
def SelectedArchitectureLoses [DecidableEq V] (G : SimpleGraph V) (C : Config V)
    (feeder downstream : RootedTree V) (fan : V) (targets : List V) : Prop :=
  ∀ D (moves : List (SelectedFanMove G feeder downstream fan targets)),
    SelectedFanRun G feeder downstream fan targets C moves D →
      D (treeRoot downstream) = 0

theorem selectedArchitectureLoses_iff_response_zero [DecidableEq V]
    {G : SimpleGraph V} (C : Config V) (fan : V) (targets : List V)
    (feeder downstream : RootedTree V)
    (feederValid : TreeValid G feeder) (downstreamValid : TreeValid G downstream)
    (hfeederRoot : treeRoot feeder = fan)
    (hdisjoint : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder)
    (htargets : ∀ v, v ∈ targets → v ∈ treeVertices downstream)
    (hfanOutside : fan ∉ treeVertices downstream)
    (htargetEdge : ∀ v, v ∈ targets → G.Adj fan v) :
    SelectedArchitectureLoses G C feeder downstream fan targets ↔
      response (encodePhysicalTree C targets downstream) (greedyTreeStock C feeder / 2) = 0 := by
  constructor
  · intro hlose
    obtain ⟨D, moves, hrun, hvalue⟩ := selectedFanRun_response_attained C fan targets
      feeder downstream feederValid downstreamValid hfeederRoot hdisjoint htargets
      hfanOutside htargetEdge
    have hzero := hlose D moves hrun
    rw [hvalue] at hzero
    simpa [floorHalf_eq_div_two] using hzero
  · intro hzero D moves hrun
    have hupper := selectedFanRun_response_upper feederValid downstreamValid hfeederRoot
      hdisjoint htargets hfanOutside hrun
    rw [floorHalf_eq_div_two, hzero] at hupper; omega

theorem boundedFailureCertificate_iff_selectedArchitectureLoses
    [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Config V) (fan : V) (targets : List V)
    (feeder downstream : RootedTree V) (M : ℕ)
    (feederValid : TreeValid G feeder) (downstreamValid : TreeValid G downstream)
    (hfeederRoot : treeRoot feeder = fan)
    (hdisjoint : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder)
    (htargets : ∀ v, v ∈ targets → v ∈ treeVertices downstream)
    (hfanOutside : fan ∉ treeVertices downstream)
    (htargetEdge : ∀ v, v ∈ targets → G.Adj fan v)
    (hmass : mass C ≤ M) :
    Nonempty (BoundedFailureCertificate
      (encodePhysicalTree C targets feeder) (encodePhysicalTree C targets downstream) M) ↔
    SelectedArchitectureLoses G C feeder downstream fan targets := by
  rw [boundedFailureCertificate_iff_response_zero
    (encodePhysicalTree C targets feeder) (encodePhysicalTree C targets downstream) M
    (encodedPhysicalTrees_mass_le C targets feeder downstream feederValid downstreamValid
      hdisjoint hmass)]
  rw [selectedArchitectureLoses_iff_response_zero C fan targets feeder downstream
    feederValid downstreamValid hfeederRoot hdisjoint htargets hfanOutside htargetEdge]
  rw [greedyFanTreeStock_encodePhysical]

/-- Packaged graph and tree data for one selected one-fan architecture. -/
structure PhysicalOneFanArchitecture {G : SimpleGraph V} where
  fan : V
  targets : List V
  feeder : RootedTree V
  downstream : RootedTree V
  feederValid : TreeValid G feeder
  downstreamValid : TreeValid G downstream
  feederRoot : treeRoot feeder = fan
  disjoint : ∀ v, v ∈ treeVertices downstream → v ∉ treeVertices feeder
  targetsInside : ∀ v, v ∈ targets → v ∈ treeVertices downstream
  fanOutside : fan ∉ treeVertices downstream
  targetEdges : ∀ v, v ∈ targets → G.Adj fan v

def physicalArchitectureCertificate [DecidableEq V] {G : SimpleGraph V}
    (C : Config V) (M : ℕ) (A : PhysicalOneFanArchitecture (V := V) (G := G)) :=
  BoundedFailureCertificate (encodePhysicalTree C A.targets A.feeder)
    (encodePhysicalTree C A.targets A.downstream) M

def physicalArchitectureLoses [DecidableEq V] {G : SimpleGraph V}
    (C : Config V) (A : PhysicalOneFanArchitecture (V := V) (G := G)) : Prop :=
  SelectedArchitectureLoses G C A.feeder A.downstream A.fan A.targets

/-- Single-architecture certificate equivalence. -/
theorem physicalArchitectureCertificate_iff_loses
    [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Config V) (M : ℕ) (A : PhysicalOneFanArchitecture (V := V) (G := G))
    (hmass : mass C ≤ M) :
    Nonempty (physicalArchitectureCertificate C M A) ↔ physicalArchitectureLoses C A :=
  boundedFailureCertificate_iff_selectedArchitectureLoses C A.fan A.targets
    A.feeder A.downstream M A.feederValid A.downstreamValid A.feederRoot
    A.disjoint A.targetsInside A.fanOutside A.targetEdges hmass

/-- A finite family of row systems (each with its own variables) is jointly
feasible iff every listed architecture loses on the same stock `C`. -/
theorem finiteArchitectureCertificates_iff_all_lose
    [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] {G : SimpleGraph V}
    (C : Config V) (M : ℕ) (family : ι → PhysicalOneFanArchitecture (V := V) (G := G))
    (hmass : mass C ≤ M) :
    Nonempty (∀ i, physicalArchitectureCertificate C M (family i)) ↔
      ∀ i, physicalArchitectureLoses C (family i) := by
  constructor
  · rintro ⟨certs⟩ i
    exact (physicalArchitectureCertificate_iff_loses C M (family i) hmass).mp ⟨certs i⟩
  · intro loses
    classical
    exact ⟨fun i => Classical.choice
      ((physicalArchitectureCertificate_iff_loses C M (family i) hmass).mpr (loses i))⟩

/-- Shared mass, support, and coordinate-box constraints on one stock `C`. -/
structure SharedStockBounds [Fintype V] [DecidableEq V] (C : Config V) (M : ℕ)
    (support : Finset V) (lower upper : V → ℕ) : Prop where
  massBound : mass C ≤ M
  supportBound : ∀ v, 0 < C v → v ∈ support
  lowerBound : ∀ v, lower v ≤ C v
  upperBound : ∀ v, C v ≤ upper v

/-- Shared-stock existential equivalence under an arbitrary side predicate and
explicit mass, support, and coordinate interval constraints. -/
theorem sharedStockFamily_exists_iff
    [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] {G : SimpleGraph V}
    (P : Config V → Prop) (M : ℕ) (support : Finset V)
    (lower upper : V → ℕ)
    (family : ι → PhysicalOneFanArchitecture (V := V) (G := G)) :
    (∃ C, P C ∧ SharedStockBounds C M support lower upper ∧
      Nonempty (∀ i, physicalArchitectureCertificate C M (family i))) ↔
    (∃ C, P C ∧ SharedStockBounds C M support lower upper ∧
      ∀ i, physicalArchitectureLoses C (family i)) := by
  constructor
  · rintro ⟨C, hP, hbounds, hcerts⟩
    exact ⟨C, hP, hbounds,
      (finiteArchitectureCertificates_iff_all_lose C M family hbounds.massBound).mp hcerts⟩
  · rintro ⟨C, hP, hbounds, hloses⟩
    exact ⟨C, hP, hbounds,
      (finiteArchitectureCertificates_iff_all_lose C M family hbounds.massBound).mpr hloses⟩

end PaperT3.Fan
