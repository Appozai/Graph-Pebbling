import Mathlib.Data.List.Nodup
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.MinMax

/-! Arithmetic single-fan shared-budget response calculus and explicit finite
injection allocations (no graph-schedule realization claim in this module). -/

namespace PaperT3.Fan

/-- Finite rooted stock tree. `target` marks whether a vertex may receive fan
arrivals from the single external fan source. -/
inductive FanTree where
  | node (stock : ℕ) (target : Bool) (children : List FanTree) : FanTree
  deriving Repr

/-- Maximum of a function on the finite interval `{0, 1, ..., b}`. -/
def maxUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | b + 1 => max (maxUpTo f b) (f (b + 1))

theorem maxUpTo_upper (f : ℕ → ℕ) : ∀ {b k}, k ≤ b → f k ≤ maxUpTo f b := by
  intro b
  induction b with
  | zero =>
      intro k hk
      have : k = 0 := by omega
      subst k
      simp [maxUpTo]
  | succ b ih =>
      intro k hk
      by_cases hlast : k = b + 1
      · subst k; simp [maxUpTo]
      · exact le_trans (ih (by omega)) (le_max_left _ _)

theorem maxUpTo_attained (f : ℕ → ℕ) (b : ℕ) :
    ∃ k, k ≤ b ∧ f k = maxUpTo f b := by
  induction b with
  | zero => exact ⟨0, by omega, by simp [maxUpTo]⟩
  | succ b ih =>
      rcases ih with ⟨k, hk, hval⟩
      by_cases h : maxUpTo f b ≤ f (b + 1)
      · exact ⟨b + 1, by omega, by simp [maxUpTo, max_eq_right h]⟩
      · exact ⟨k, by omega, by simp [maxUpTo, max_eq_left (Nat.le_of_not_ge h), hval]⟩

theorem maxUpTo_mono_pointwise {f g : ℕ → ℕ} (b : ℕ)
    (hfg : ∀ k, k ≤ b → f k ≤ g k) : maxUpTo f b ≤ maxUpTo g b := by
  obtain ⟨k, hk, hmax⟩ := maxUpTo_attained f b
  rw [← hmax]
  exact le_trans (hfg k hk) (maxUpTo_upper g hk)

theorem maxUpTo_const (value bound : ℕ) :
    maxUpTo (fun _ : ℕ => value) bound = value := by
  induction bound with
  | zero => rfl
  | succ _ ih => simp [maxUpTo, ih]

theorem maxUpTo_le_of_forall_le (f : ℕ → ℕ) (bound value : ℕ)
    (h : ∀ k, k ≤ bound → f k ≤ value) : maxUpTo f bound ≤ value := by
  calc
    maxUpTo f bound ≤ maxUpTo (fun _ => value) bound := maxUpTo_mono_pointwise bound h
    _ = value := maxUpTo_const value bound

/-- Child-prefix convolution under one shared at-most budget. -/
def sharedConvolution (left right : ℕ → ℕ) (b : ℕ) : ℕ :=
  maxUpTo (fun k => left (b - k) + right k) b

theorem sharedConvolution_mono_left (left right : ℕ → ℕ)
    (hleft : Monotone left) : Monotone (sharedConvolution left right) := by
  intro b c hbc
  obtain ⟨k, hk, hmax⟩ := maxUpTo_attained (fun k => left (b - k) + right k) b
  change maxUpTo (fun k => left (b - k) + right k) b ≤ _
  rw [← hmax]
  exact le_trans (Nat.add_le_add_right (hleft (Nat.sub_le_sub_right hbc k)) _)
    (maxUpTo_upper (fun k => left (c - k) + right k) (by omega))

theorem sharedConvolution_upper (left right : ℕ → ℕ) {b k : ℕ} (hk : k ≤ b) :
    left (b - k) + right k ≤ sharedConvolution left right b := by
  simpa [sharedConvolution] using maxUpTo_upper (fun k => left (b - k) + right k) hk

theorem sharedConvolution_attained (left right : ℕ → ℕ) (b : ℕ) :
    ∃ k, k ≤ b ∧ left (b - k) + right k = sharedConvolution left right b :=
  maxUpTo_attained (fun k => left (b - k) + right k) b

mutual
  /-- Exact shared-budget response recurrence at a rooted fan tree. -/
  def response : FanTree → ℕ → ℕ
    | .node stock target children, b =>
        stock + if target then
          maxUpTo (fun a => a + childResponse children (b - a)) b
        else childResponse children b

  /-- Exact shared-budget response of an ordered child forest. -/
  def childResponse : List FanTree → ℕ → ℕ
    | [], _ => 0
    | child :: rest, b =>
        sharedConvolution (childResponse rest) (fun k => response child k / 2) b
end

theorem targetContribution_mono (children : List FanTree)
    (hchildren : Monotone (childResponse children)) :
    Monotone (fun b => maxUpTo (fun a => a + childResponse children (b - a)) b) := by
  intro b c hbc
  obtain ⟨a, ha, hmax⟩ := maxUpTo_attained (fun a => a + childResponse children (b - a)) b
  change maxUpTo (fun a => a + childResponse children (b - a)) b ≤ _
  rw [← hmax]
  exact le_trans (Nat.add_le_add_left (hchildren (Nat.sub_le_sub_right hbc a)) _)
    (maxUpTo_upper (fun a => a + childResponse children (c - a)) (by omega))

mutual
  theorem response_mono_budget (tree : FanTree) : Monotone (response tree) := by
    cases tree with
    | node stock target children =>
        intro b c hbc
        simp only [response]
        cases target with
        | false => exact Nat.add_le_add_left (childResponse_mono_budget children hbc) _
        | true =>
            exact Nat.add_le_add_left
              (targetContribution_mono children (childResponse_mono_budget children) hbc) _

  theorem childResponse_mono_budget (children : List FanTree) :
      Monotone (childResponse children) := by
    cases children with
    | nil => intro _ _ _; rfl
    | cons child rest =>
        exact sharedConvolution_mono_left (childResponse rest)
          (fun k => response child k / 2) (childResponse_mono_budget rest)
end

theorem response_target_allocation_attained (children : List FanTree) (b : ℕ) :
    ∃ a, a ≤ b ∧ a + childResponse children (b - a) =
      maxUpTo (fun a => a + childResponse children (b - a)) b :=
  maxUpTo_attained (fun a => a + childResponse children (b - a)) b

theorem childResponse_head_allocation_attained (child : FanTree)
    (rest : List FanTree) (b : ℕ) :
    ∃ k, k ≤ b ∧ childResponse rest (b - k) + response child k / 2 =
      childResponse (child :: rest) b :=
  sharedConvolution_attained (childResponse rest) (fun k => response child k / 2) b

theorem childResponse_head_allocation_upper (child : FanTree)
    (rest : List FanTree) {b k : ℕ} (hk : k ≤ b) :
    childResponse rest (b - k) + response child k / 2 ≤
      childResponse (child :: rest) b :=
  sharedConvolution_upper (childResponse rest) (fun j => response child j / 2) hk

theorem response_node_eq (stock : ℕ) (target : Bool) (children : List FanTree)
    (b : ℕ) :
    response (.node stock target children) b =
      stock + if target then
        maxUpTo (fun a => a + childResponse children (b - a)) b
      else childResponse children b := rfl

theorem maxUpTo_id (b : ℕ) : maxUpTo (fun x => x) b = b := by
  induction b with
  | zero => rfl
  | succ _ ih => simp [maxUpTo, ih]

theorem maxUpTo_half (b : ℕ) : maxUpTo (fun x => x / 2) b = b / 2 := by
  apply Nat.le_antisymm
  · obtain ⟨k, hk, heq⟩ := maxUpTo_attained (fun x => x / 2) b
    rw [← heq]; exact Nat.div_le_div_right hk
  · exact maxUpTo_upper (fun x => x / 2) (b := b) (k := b) (by omega)

theorem maxUpTo_splitHalf (b : ℕ) :
    maxUpTo (fun k => (b - k) / 2 + k / 2) b = b / 2 := by
  apply Nat.le_antisymm
  · obtain ⟨k, hk, heq⟩ := maxUpTo_attained (fun k => (b - k) / 2 + k / 2) b
    rw [← heq]; omega
  · have hzero := maxUpTo_upper (fun k => (b - k) / 2 + k / 2) (b := b) (k := 0) (by omega)
    simpa using hzero

theorem maxUpTo_halfRemainder (b : ℕ) :
    maxUpTo (fun a => a + (b - a) / 2) b = b := by
  apply Nat.le_antisymm
  · obtain ⟨a, ha, hval⟩ := maxUpTo_attained (fun a => a + (b - a) / 2) b
    rw [← hval]; omega
  · have hlast := maxUpTo_upper (fun a => a + (b - a) / 2) (b := b) (k := b) (by omega)
    simpa using hlast

theorem target_leaf_response (c b : ℕ) : response (.node c true []) b = c + b := by
  simp only [response, childResponse, Nat.add_zero, ite_true]
  rw [maxUpTo_id]

theorem singleton_target_children (b : ℕ) :
    childResponse [.node 0 true []] b = b / 2 := by
  simp only [childResponse, sharedConvolution, target_leaf_response, Nat.zero_add]
  rw [maxUpTo_half]

/-- Two target leaves under one non-target parent share one budget `b`, giving `⌊b/2⌋`. -/
theorem two_target_leaves_response (b : ℕ) :
    childResponse [.node 0 true [], .node 0 true []] b = b / 2 := by
  simp only [childResponse, sharedConvolution, target_leaf_response, Nat.zero_add]
  simp_rw [maxUpTo_half]
  rw [maxUpTo_splitHalf]

/-- Nested target sites still share one budget: sending all `b` directly dominates splitting. -/
theorem nested_two_target_response (b : ℕ) :
    response (.node 0 true [.node 0 true []]) b = b := by
  simp only [response, singleton_target_children, maxUpTo_halfRemainder, ite_true, Nat.zero_add]

/-! ### Explicit finite injection allocations -/

mutual
  inductive FanAllocation : FanTree → Type where
    | node {stock : ℕ} {target : Bool} {children : List FanTree}
        (arrivals : ℕ) (kids : FanForestAllocation children) :
        FanAllocation (.node stock target children)

  inductive FanForestAllocation : List FanTree → Type where
    | nil : FanForestAllocation []
    | cons {child : FanTree} {rest : List FanTree}
        (head : FanAllocation child) (tail : FanForestAllocation rest) :
        FanForestAllocation (child :: rest)
end

mutual
  def fanAllocationBudget : {tree : FanTree} → FanAllocation tree → ℕ
    | _, .node arrivals kids => arrivals + fanForestBudget kids
  def fanForestBudget : {children : List FanTree} → FanForestAllocation children → ℕ
    | _, .nil => 0
    | _, .cons head tail => fanAllocationBudget head + fanForestBudget tail
end

mutual
  def fanAllocationOutput : {tree : FanTree} → FanAllocation tree → ℕ
    | .node stock _ _, .node arrivals kids => stock + arrivals + fanForestOutput kids
  def fanForestOutput : {children : List FanTree} → FanForestAllocation children → ℕ
    | _, .nil => 0
    | _, .cons head tail => fanAllocationOutput head / 2 + fanForestOutput tail
end

mutual
  def fanAllocationLegal : {tree : FanTree} → FanAllocation tree → Prop
    | .node _ target _, .node arrivals kids =>
        (target = true ∨ arrivals = 0) ∧ fanForestLegal kids
  def fanForestLegal : {children : List FanTree} → FanForestAllocation children → Prop
    | _, .nil => True
    | _, .cons head tail => fanAllocationLegal head ∧ fanForestLegal tail
end

mutual
  theorem fanAllocationOutput_le_response {tree : FanTree}
      (allocation : FanAllocation tree) (b : ℕ)
      (hlegal : fanAllocationLegal allocation)
      (hbudget : fanAllocationBudget allocation ≤ b) :
      fanAllocationOutput allocation ≤ response tree b := by
    cases tree with
    | node stock target children =>
        cases allocation with
        | node arrivals kids =>
            rcases hlegal with ⟨hlocal, hkids⟩
            simp only [fanAllocationOutput, response]
            cases target with
            | false =>
                have havg : arrivals = 0 := by simpa using hlocal.resolve_left (by decide)
                subst arrivals
                have hkidsBudget : fanForestBudget kids ≤ b := by
                  simpa [fanAllocationBudget, Nat.zero_add] using hbudget
                have hout := fanForestOutput_le_childResponse kids b hkids hkidsBudget
                simpa [Nat.zero_add] using Nat.add_le_add_left hout stock
            | true =>
                have hparts : arrivals + fanForestBudget kids ≤ b := by
                  simpa [fanAllocationBudget] using hbudget
                have hout := fanForestOutput_le_childResponse kids (b - arrivals) hkids (by omega)
                have hmax := maxUpTo_upper
                  (fun a => a + childResponse children (b - a)) (b := b) (k := arrivals) (by omega)
                have hinner : arrivals + fanForestOutput kids ≤
                    maxUpTo (fun a => a + childResponse children (b - a)) b :=
                  le_trans (Nat.add_le_add_left hout arrivals) hmax
                simpa [Nat.add_assoc] using Nat.add_le_add_left hinner stock

  theorem fanForestOutput_le_childResponse {children : List FanTree}
      (allocation : FanForestAllocation children) (b : ℕ)
      (hlegal : fanForestLegal allocation)
      (hbudget : fanForestBudget allocation ≤ b) :
      fanForestOutput allocation ≤ childResponse children b := by
    cases children with
    | nil => cases allocation; simp [fanForestOutput, childResponse]
    | cons child rest =>
        cases allocation with
        | cons head tail =>
            rcases hlegal with ⟨hheadLegal, htailLegal⟩
            have hheadBudget : fanAllocationBudget head ≤ b := by
              simp only [fanForestBudget] at hbudget; omega
            have htailBudget : fanForestBudget tail ≤ b - fanAllocationBudget head := by
              simp only [fanForestBudget] at hbudget; omega
            have hhead := fanAllocationOutput_le_response head
              (fanAllocationBudget head) hheadLegal le_rfl
            have htail := fanForestOutput_le_childResponse tail
              (b - fanAllocationBudget head) htailLegal htailBudget
            have hsplit := childResponse_head_allocation_upper child rest
              (b := b) (k := fanAllocationBudget head) hheadBudget
            have hval : fanAllocationOutput head / 2 + fanForestOutput tail ≤
                childResponse rest (b - fanAllocationBudget head) +
                  response child (fanAllocationBudget head) / 2 := by
              calc
                fanAllocationOutput head / 2 + fanForestOutput tail ≤
                    response child (fanAllocationBudget head) / 2 +
                    childResponse rest (b - fanAllocationBudget head) :=
                  Nat.add_le_add (Nat.div_le_div_right hhead) htail
                _ = _ := Nat.add_comm _ _
            simpa [fanForestOutput] using le_trans hval hsplit
end

mutual
  theorem fanAllocation_attained (tree : FanTree) (b : ℕ) :
      ∃ allocation : FanAllocation tree,
        fanAllocationLegal allocation ∧ fanAllocationBudget allocation ≤ b ∧
          fanAllocationOutput allocation = response tree b := by
    cases tree with
    | node stock target children =>
        cases target with
        | false =>
            obtain ⟨kids, hkidsLegal, hkidsBudget, hkidsOutput⟩ :=
              fanForestAllocation_attained children b
            refine ⟨.node 0 kids, ⟨Or.inr rfl, hkidsLegal⟩, ?_, ?_⟩
            · simpa [fanAllocationBudget, Nat.zero_add] using hkidsBudget
            · simp [fanAllocationOutput, hkidsOutput, response]
        | true =>
            obtain ⟨a, ha, hmax⟩ := response_target_allocation_attained children b
            obtain ⟨kids, hkidsLegal, hkidsBudget, hkidsOutput⟩ :=
              fanForestAllocation_attained children (b - a)
            refine ⟨.node a kids, ⟨Or.inl rfl, hkidsLegal⟩, ?_, ?_⟩
            · simp only [fanAllocationBudget]; omega
            · simpa [fanAllocationOutput, response, Nat.add_assoc, hkidsOutput] using
                congrArg (fun x => stock + x) hmax

  theorem fanForestAllocation_attained (children : List FanTree) (b : ℕ) :
      ∃ allocation : FanForestAllocation children,
        fanForestLegal allocation ∧ fanForestBudget allocation ≤ b ∧
          fanForestOutput allocation = childResponse children b := by
    cases children with
    | nil =>
        exact ⟨.nil, True.intro, by simp [fanForestBudget], by simp [fanForestOutput, childResponse]⟩
    | cons child rest =>
        obtain ⟨k, hk, hsplit⟩ := childResponse_head_allocation_attained child rest b
        obtain ⟨head, hheadLegal, hheadBudget, hheadOutput⟩ := fanAllocation_attained child k
        obtain ⟨tail, htailLegal, htailBudget, htailOutput⟩ := fanForestAllocation_attained rest (b - k)
        refine ⟨.cons head tail, ⟨hheadLegal, htailLegal⟩, ?_, ?_⟩
        · simp only [fanForestBudget]; omega
        · calc
            fanForestOutput (.cons head tail) =
                response child k / 2 + childResponse rest (b - k) := by
                  simp [fanForestOutput, hheadOutput, htailOutput]
            _ = childResponse rest (b - k) + response child k / 2 := Nat.add_comm _ _
            _ = childResponse (child :: rest) b := hsplit
end

end PaperT3.Fan
