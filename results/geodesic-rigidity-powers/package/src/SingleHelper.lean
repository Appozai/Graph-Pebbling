import MetricAndDelivery
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
Exact single-helper pebbling threshold, geodesic-interval rigidity (necessary
condition), helper-at-root specialization, off-geodesic obstruction, and the
octahedron `K_{2,2,2}` witness showing the converse of interval rigidity fails at `k = 1`.
-/
namespace PaperR4.SingleHelper

open PaperR4
open PaperR4.Metric

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A token ancestry tree records a source leaf, the unique possible helper leaf,
or a legal physical merge of two tokens at one donor. -/
inductive Tree (G : SimpleGraph V) (z v : V) : V → Type u where
  | source : Tree G z v z
  | helper : Tree G z v v
  | fire {a b : V} (edge : G.Adj a b) (left right : Tree G z v a) :
      Tree G z v b

def sourceLeaves {G : SimpleGraph V} {z v x : V} : Tree G z v x → ℕ
  | .source => 1
  | .helper => 0
  | .fire _ left right => sourceLeaves left + sourceLeaves right

def helperLeaves {G : SimpleGraph V} {z v x : V} : Tree G z v x → ℕ
  | .source => 0
  | .helper => 1
  | .fire _ left right => helperLeaves left + helperLeaves right

def treeStock {G : SimpleGraph V} {z v x : V} : Tree G z v x → Config V
  | .source => purePile z 1
  | .helper => purePile v 1
  | .fire _ left right => configAdd (treeStock left) (treeStock right)

theorem treeStock_leaf_counts {G : SimpleGraph V} {z v x : V}
    (hne : z ≠ v) (t : Tree G z v x) :
    treeStock t = configAdd (purePile z (sourceLeaves t))
      (purePile v (helperLeaves t)) := by
  induction t with
  | source =>
      funext w
      by_cases hw : w = z
      · subst w; simp [treeStock, sourceLeaves, helperLeaves, purePile, configAdd, hne]
      · by_cases hwv : w = v
        · subst w; simp [treeStock, sourceLeaves, helperLeaves, purePile, configAdd, hne]
        · simp [treeStock, sourceLeaves, helperLeaves, purePile, configAdd, hw, hwv]
  | helper =>
      funext w
      by_cases hw : w = v
      · subst w; simp [treeStock, sourceLeaves, helperLeaves, purePile, configAdd, hne]
      · by_cases hwz : w = z
        · subst w; simp [treeStock, sourceLeaves, helperLeaves, purePile, configAdd, hne]
        · simp [treeStock, sourceLeaves, helperLeaves, purePile, configAdd, hw, hwz]
  | @fire a b _ left right ihl ihr =>
      rw [treeStock, ihl, ihr]
      funext w
      by_cases hwz : w = z
      · subst w; simp [configAdd, purePile, sourceLeaves, helperLeaves, hne, Nat.add_assoc]
      · by_cases hwv : w = v
        · subst w; simp [configAdd, purePile, sourceLeaves, helperLeaves, hne.symm, Nat.add_assoc]
        · simp [configAdd, purePile, sourceLeaves, helperLeaves, hwz, hwv]

theorem treeStock_reaches_root {G : SimpleGraph V} {z v x : V}
    (t : Tree G z v x) : CanReachK G (treeStock t) x 1 := by
  induction t with
  | source => exact canReachK_of_stock G (treeStock Tree.source) z 1 (by simp [treeStock, purePile])
  | helper => exact canReachK_of_stock G (treeStock Tree.helper) v 1 (by simp [treeStock, purePile])
  | @fire a b edge left right ihl ihr =>
      obtain ⟨A, hAsteps, hA⟩ := ihl
      obtain ⟨B, hBsteps, hB⟩ := ihr
      have hleft : Steps G (configAdd (treeStock left) (treeStock right))
          (configAdd A (treeStock right)) := steps_add_reserve G hAsteps
      have hright : Steps G (configAdd A (treeStock right)) (configAdd A B) :=
        steps_add_reserve_left G A _ _ hBsteps
      have htwo : 2 ≤ configAdd A B a := by
        have hAl : 1 ≤ A a := by simpa using hA
        have hBl : 1 ≤ B a := by simpa using hB
        simp only [configAdd_apply]
        omega
      let E := stepUpdate (configAdd A B) a b
      have hmove : PebblingStep G (configAdd A B) E :=
        stepUpdate_legal G (configAdd A B) edge htwo
      refine ⟨E, Steps.trans (Steps.trans hleft hright) (Steps.single hmove), ?_⟩
      change 1 ≤ stepUpdate (configAdd A B) a b b
      rw [stepUpdate_target _ (G.ne_of_adj edge)]
      exact Nat.le_add_left 1 _

structure TrailStep (G : SimpleGraph V) (z v : V) where
  donor : V
  recipient : V
  edge : G.Adj donor recipient
  sibling : Tree G z v donor
  siblingPure : helperLeaves sibling = 0

inductive HelperTrail {G : SimpleGraph V} {z v : V} :
    {x : V} → Tree G z v x → List (TrailStep G z v) → Prop where
  | helper : HelperTrail Tree.helper []
  | fireLeft {a b : V} {edge : G.Adj a b} {left right : Tree G z v a}
      {trail : List (TrailStep G z v)}
      (htrail : HelperTrail left trail) (hpure : helperLeaves right = 0) :
      HelperTrail (Tree.fire edge left right)
        (trail ++ [⟨a, b, edge, right, hpure⟩])
  | fireRight {a b : V} {edge : G.Adj a b} {left right : Tree G z v a}
      {trail : List (TrailStep G z v)}
      (htrail : HelperTrail right trail) (hpure : helperLeaves left = 0) :
      HelperTrail (Tree.fire edge left right)
        (trail ++ [⟨a, b, edge, left, hpure⟩])

def trailSourceSum {G : SimpleGraph V} {z v : V} : List (TrailStep G z v) → ℕ
  | [] => 0
  | x :: xs => sourceLeaves x.sibling + trailSourceSum xs

noncomputable def trailPowerSum {G : SimpleGraph V} {z v : V} (z' : V) :
    List (TrailStep G z v) → ℕ
  | [] => 0
  | x :: xs => 2 ^ G.dist z' x.donor + trailPowerSum z' xs

noncomputable def trailHasNonIncrease {G : SimpleGraph V} {z v : V} (z' : V) :
    List (TrailStep G z v) → Prop
  | [] => False
  | x :: xs => G.dist z' x.recipient ≤ G.dist z' x.donor ∨
      trailHasNonIncrease z' xs

noncomputable def trailStrictlyIncreasing {G : SimpleGraph V} {z v : V} (z' : V) :
    List (TrailStep G z v) → Prop
  | [] => True
  | x :: xs => G.dist z' x.donor < G.dist z' x.recipient ∧
      trailStrictlyIncreasing z' xs

inductive TrailWalk {G : SimpleGraph V} {z v : V} :
    V → V → List (TrailStep G z v) → Prop where
  | nil (x : V) : TrailWalk x x []
  | cons {x y r : V} {step : TrailStep G z v} {rest : List (TrailStep G z v)}
      (hd : step.donor = x) (hr : step.recipient = y)
      (tail : TrailWalk y r rest) : TrailWalk x r (step :: rest)

theorem trailWalk_append {G : SimpleGraph V} {z v x y r : V}
    {xs ys : List (TrailStep G z v)} (h₁ : TrailWalk x y xs)
    (h₂ : TrailWalk y r ys) : TrailWalk x r (xs ++ ys) := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons _ _ _ _ _ hd hr _ ih =>
      simpa [List.cons_append] using TrailWalk.cons hd hr (ih h₂)

theorem helperTrail_walk {G : SimpleGraph V} {z v x : V}
    {t : Tree G z v x} {trail : List (TrailStep G z v)}
    (h : HelperTrail t trail) : TrailWalk v x trail := by
  induction h with
  | helper => exact TrailWalk.nil v
  | @fireLeft a b edge _ right _ _ hpure ih =>
      let step : TrailStep G z v := ⟨a, b, edge, right, hpure⟩
      have hsingle : TrailWalk a b [step] := TrailWalk.cons rfl rfl (TrailWalk.nil b)
      simpa [step] using trailWalk_append ih hsingle
  | @fireRight a b edge left _ _ _ hpure ih =>
      let step : TrailStep G z v := ⟨a, b, edge, left, hpure⟩
      have hsingle : TrailWalk a b [step] := TrailWalk.cons rfl rfl (TrailWalk.nil b)
      simpa [step] using trailWalk_append ih hsingle

theorem trailNoBad_strict {G : SimpleGraph V} {z v z' : V}
    (trail : List (TrailStep G z v)) (hbad : ¬ trailHasNonIncrease z' trail) :
    trailStrictlyIncreasing z' trail := by
  induction trail with
  | nil => trivial
  | cons step rest ih =>
      have hhead : ¬ G.dist z' step.recipient ≤ G.dist z' step.donor :=
        fun h => hbad (Or.inl h)
      have htail : ¬ trailHasNonIncrease z' rest :=
        fun h => hbad (Or.inr h)
      exact ⟨Nat.lt_of_not_ge hhead, ih htail⟩

theorem trailSourceSum_append {G : SimpleGraph V} {z v : V}
    (xs ys : List (TrailStep G z v)) :
    trailSourceSum (xs ++ ys) = trailSourceSum xs + trailSourceSum ys := by
  induction xs with
  | nil => simp [trailSourceSum]
  | cons _ _ ih => simp [trailSourceSum, ih, Nat.add_assoc]

theorem helperTrail_sourceSum {G : SimpleGraph V} {z v x : V}
    {t : Tree G z v x} {trail : List (TrailStep G z v)}
    (h : HelperTrail t trail) : trailSourceSum trail = sourceLeaves t := by
  induction h with
  | helper => rfl
  | @fireLeft _ _ _ _ _ _ _ _ ih =>
      rw [trailSourceSum_append, ih]
      simp [trailSourceSum, sourceLeaves, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  | @fireRight _ _ _ _ _ _ _ _ ih =>
      rw [trailSourceSum_append, ih]
      simp [trailSourceSum, sourceLeaves, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- A tree with exactly one helper leaf decomposes into a helper-to-root walk
and off-walk subtrees consisting solely of source leaves. -/
theorem oneHelper_tree_has_trail {G : SimpleGraph V} {z v x : V}
    (t : Tree G z v x) (hone : helperLeaves t = 1) :
    ∃ trail, HelperTrail t trail := by
  induction t with
  | source => simp [helperLeaves] at hone
  | helper => exact ⟨[], HelperTrail.helper⟩
  | @fire a b edge left right ihl ihr =>
      simp only [helperLeaves] at hone
      by_cases hleft : helperLeaves left = 1
      · have hright : helperLeaves right = 0 := by omega
        obtain ⟨trail, htrail⟩ := ihl hleft
        exact ⟨trail ++ [⟨a, b, edge, right, hright⟩],
          HelperTrail.fireLeft htrail hright⟩
      · have hleft0 : helperLeaves left = 0 := by omega
        have hright : helperLeaves right = 1 := by omega
        obtain ⟨trail, htrail⟩ := ihr hright
        exact ⟨trail ++ [⟨a, b, edge, left, hleft0⟩],
          HelperTrail.fireRight htrail hleft0⟩

abbrev TreeForest (G : SimpleGraph V) (z v : V) :=
  ∀ x, List (Tree G z v x)

def forestConfig {G : SimpleGraph V} {z v : V} (T : TreeForest G z v) : Config V :=
  fun x => (T x).length

def listTreeCost {G : SimpleGraph V} {z v x : V} :
    List (Tree G z v x) → V → ℕ
  | [], _ => 0
  | t :: ts, s => treeStock t s + listTreeCost ts s

def forestCostAt {G : SimpleGraph V} {z v : V} (T : TreeForest G z v) (s : V) : ℕ :=
  ∑ x ∈ Finset.univ, listTreeCost (T x) s

def initialTreeForest {G : SimpleGraph V} {z v : V}
    (P : ℕ) (hne : z ≠ v) : TreeForest G z v := by
  classical
  intro x
  by_cases hx : x = z
  · exact hx.symm ▸ List.replicate P Tree.source
  · by_cases hv : x = v
    · exact hv.symm ▸ [Tree.helper]
    · exact []

def fireTreeForest {G : SimpleGraph V} {z v : V} (T : TreeForest G z v)
    (donor recipient : V) (edge : G.Adj donor recipient)
    (a b : Tree G z v donor) (rest : List (Tree G z v donor)) : TreeForest G z v :=
  fun x => if hd : x = donor then hd.symm ▸ rest else
    if hr : x = recipient then hr.symm ▸ (Tree.fire edge a b :: T recipient) else T x

theorem listTreeCost_replicate {G : SimpleGraph V} {z v x : V}
    (n : ℕ) (t : Tree G z v x) (s : V) :
    listTreeCost (List.replicate n t) s = n * treeStock t s := by
  induction n with
  | zero => simp [listTreeCost]
  | succ _ ih => simp [List.replicate_succ, listTreeCost, ih, Nat.succ_mul, Nat.add_comm]

private theorem listTreeCost_mem_le {G : SimpleGraph V} {z v x : V}
    (xs : List (Tree G z v x)) (t : Tree G z v x) (s : V) (ht : t ∈ xs) :
    treeStock t s ≤ listTreeCost xs s := by
  induction xs with
  | nil => simp at ht
  | cons y ys ih =>
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp [listTreeCost]
      · exact (ih ht).trans (Nat.le_add_left _ _)

theorem initialTreeForest_projection {G : SimpleGraph V} {z v : V} (P : ℕ)
    (hne : z ≠ v) :
    forestConfig (initialTreeForest (G := G) (z := z) (v := v) P hne) =
      configAdd (purePile z P) (purePile v 1) := by
  funext x
  by_cases hx : x = z
  · subst x; simp [forestConfig, initialTreeForest, hne, purePile, configAdd]
  · by_cases hv : x = v
    · subst x; simp [forestConfig, initialTreeForest, hne.symm, purePile, configAdd]
    · simp [forestConfig, initialTreeForest, hx, hv, purePile, configAdd]

theorem fireTreeForest_matches_step {G : SimpleGraph V} {z v : V}
    (T : TreeForest G z v) (C D : Config V) (donor recipient : V)
    (edge : G.Adj donor recipient) (a b : Tree G z v donor)
    (rest : List (Tree G z v donor)) (hparts : T donor = a :: b :: rest)
    (hproj : forestConfig T = C) (hsource : D donor = C donor - 2)
    (htarget : D recipient = C recipient + 1)
    (hother : ∀ x, x ≠ donor → x ≠ recipient → D x = C x) :
    forestConfig (fireTreeForest T donor recipient edge a b rest) = D := by
  have hne : donor ≠ recipient := G.ne_of_adj edge
  have hdonor : fireTreeForest T donor recipient edge a b rest donor = rest := by
    simp [fireTreeForest]
  have hrecipient : fireTreeForest T donor recipient edge a b rest recipient =
      Tree.fire edge a b :: T recipient := by
    simp [fireTreeForest, hne.symm]
  funext x
  by_cases hd : x = donor
  · subst x
    have hp := congrFun hproj donor
    simp only [forestConfig] at hp
    change (fireTreeForest T donor recipient edge a b rest donor).length = D donor
    rw [hdonor]
    rw [hparts] at hp
    simp only [List.length_cons] at hp
    rw [hsource]
    omega
  · by_cases hr : x = recipient
    · subst x
      have hp := congrFun hproj recipient
      simp only [forestConfig] at hp
      change (fireTreeForest T donor recipient edge a b rest recipient).length = D recipient
      rw [hrecipient, htarget, ← hp]
      simp
    · have hp := congrFun hproj x
      simp only [forestConfig] at hp
      change (fireTreeForest T donor recipient edge a b rest x).length = D x
      simp [fireTreeForest, hd, hr]
      rw [hother x hd hr, hp]

theorem fireTreeForest_cost_conservation {G : SimpleGraph V} {z v : V}
    (T : TreeForest G z v) (donor recipient s : V) (edge : G.Adj donor recipient)
    (a b : Tree G z v donor) (rest : List (Tree G z v donor))
    (hparts : T donor = a :: b :: rest) :
    forestCostAt T s = forestCostAt (fireTreeForest T donor recipient edge a b rest) s := by
  classical
  let T' := fireTreeForest T donor recipient edge a b rest
  let f := fun x => listTreeCost (T x) s
  let f' := fun x => listTreeCost (T' x) s
  have hne := G.ne_of_adj edge
  have hdonor : T' donor = rest := by simp [T', fireTreeForest]
  have hrecipient : T' recipient = Tree.fire edge a b :: T recipient := by
    simp [T', fireTreeForest, hne.symm]
  have hlocal : f donor + f recipient = f' donor + f' recipient := by
    simp only [f, f', T', hparts, hdonor, hrecipient, listTreeCost, treeStock, configAdd_apply]
    omega
  have hrest :
      (∑ x ∈ (Finset.univ.erase donor).erase recipient, f x) =
      (∑ x ∈ (Finset.univ.erase donor).erase recipient, f' x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hmem := Finset.mem_erase.mp hx
    have hxr : x ≠ recipient := hmem.1
    have hxd : x ≠ donor := (Finset.mem_erase.mp hmem.2).1
    simp [f, f', T', fireTreeForest, hxd, hxr]
  have hsplitOld := sum_univ_split_two f donor recipient hne
  have hsplitNew := sum_univ_split_two f' donor recipient hne
  unfold forestCostAt
  change (∑ x ∈ Finset.univ, f x) = (∑ x ∈ Finset.univ, f' x)
  rw [hsplitOld, hsplitNew, hlocal, hrest]

private theorem takeTwoTrees {G : SimpleGraph V} {z v x : V}
    (xs : List (Tree G z v x)) (h : 2 ≤ xs.length) :
    ∃ a b rest, xs = a :: b :: rest := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => simp at h
    | cons b rest => exact ⟨a, b, rest, rfl⟩

theorem oneStepTreeForest {G : SimpleGraph V} {z v : V}
    (T : TreeForest G z v) (C D : Config V) (hproj : forestConfig T = C)
    (hstep : PebblingStep G C D) :
    ∃ (T' : TreeForest G z v), forestConfig T' = D ∧
      ∀ s, forestCostAt T s = forestCostAt T' s := by
  cases hstep with
  | move donor recipient _ _ edge hstock hsource htarget hother =>
      have hlen : 2 ≤ (T donor).length := by
        rw [show (T donor).length = C donor by exact congrFun hproj donor]
        exact hstock
      obtain ⟨a, b, rest, hparts⟩ := takeTwoTrees (T donor) hlen
      let T' := fireTreeForest T donor recipient edge a b rest
      refine ⟨T', ?_, ?_⟩
      · exact fireTreeForest_matches_step T C D donor recipient edge a b rest
          hparts hproj hsource htarget hother
      · intro s
        exact fireTreeForest_cost_conservation T donor recipient s edge a b rest hparts

theorem stepsTreeForest {G : SimpleGraph V} {z v : V}
    (T : TreeForest G z v) (C D : Config V) (hproj : forestConfig T = C)
    (hsteps : Steps G C D) :
    ∃ (T' : TreeForest G z v), forestConfig T' = D ∧
      ∀ s, forestCostAt T s = forestCostAt T' s := by
  induction hsteps generalizing T with
  | refl => exact ⟨T, hproj, fun _ => rfl⟩
  | @step C E D hfirst _ ih =>
      obtain ⟨Tmid, hmid, hcost⟩ := oneStepTreeForest T C E hproj hfirst
      obtain ⟨Tfinal, hfinal, hcostRest⟩ := ih Tmid hmid
      exact ⟨Tfinal, hfinal, fun s => (hcost s).trans (hcostRest s)⟩

theorem initialTreeForest_costAt {G : SimpleGraph V} {z v : V} (P : ℕ)
    (hne : z ≠ v) (s : V) :
    forestCostAt (initialTreeForest (G := G) (z := z) (v := v) P hne) s =
      configAdd (purePile z P) (purePile v 1) s := by
  classical
  let T := initialTreeForest (G := G) (z := z) (v := v) P hne
  have hpoint : ∀ x, listTreeCost (T x) s =
      (if x = z then P * purePile z 1 s else 0) +
      (if x = v then purePile v 1 s else 0) := by
    intro x
    by_cases hx : x = z
    · subst x; simp [T, initialTreeForest, listTreeCost_replicate, treeStock, purePile, hne]
    · by_cases hv : x = v
      · subst x; simp [T, initialTreeForest, listTreeCost, treeStock, purePile, hne.symm]
      · simp [T, initialTreeForest, hx, hv, listTreeCost]
  unfold forestCostAt
  calc
    (∑ x ∈ Finset.univ, listTreeCost (T x) s) =
        ∑ x ∈ Finset.univ,
          ((if x = z then P * purePile z 1 s else 0) +
            (if x = v then purePile v 1 s else 0)) := by
              apply Finset.sum_congr rfl; intro x _; exact hpoint x
    _ = (if s = z then P else 0) + (if s = v then 1 else 0) := by
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, purePile, hne]
    _ = configAdd (purePile z P) (purePile v 1) s := by
      simp [configAdd, purePile]

theorem trace_has_ancestry_tree {G : SimpleGraph V} {z v : V} (P : ℕ)
    (hne : z ≠ v) (D : Config V)
    (hsteps : Steps G (configAdd (purePile z P) (purePile v 1)) D) :
    ∃ T : TreeForest G z v, forestConfig T = D ∧
      ∀ s, forestCostAt T s = configAdd (purePile z P) (purePile v 1) s := by
  obtain ⟨T, hproj, hcost⟩ := stepsTreeForest
    (initialTreeForest (G := G) (z := z) (v := v) P hne)
    (configAdd (purePile z P) (purePile v 1)) D
    (initialTreeForest_projection P hne) hsteps
  exact ⟨T, hproj, fun s => (hcost s).symm.trans (initialTreeForest_costAt P hne s)⟩

/-- Any winning trace from `P e_z + e_v` yields a root token ancestry tree with
at most `P` source leaves and at most `1` helper leaf. -/
theorem actual_trace_has_bounded_tree {G : SimpleGraph V} {z v r : V}
    (P : ℕ) (hne : z ≠ v)
    (hreach : CanReachK G (configAdd (purePile z P) (purePile v 1)) r 1) :
    ∃ t : Tree G z v r, helperLeaves t ≤ 1 ∧ sourceLeaves t ≤ P ∧
      CanReachK G (treeStock t) r 1 := by
  obtain ⟨D, hsteps, hroot⟩ := hreach
  obtain ⟨T, hproj, hcost⟩ := trace_has_ancestry_tree P hne D hsteps
  have hlen : 1 ≤ (T r).length := by
    change 1 ≤ forestConfig T r
    rw [congrFun hproj r]
    exact hroot
  cases hlist : T r with
  | nil => simp [hlist] at hlen
  | cons t _ =>
      have hmem : t ∈ T r := by rw [hlist]; simp
      have hcostZ : forestCostAt T z = P := by rw [hcost z]; simp [configAdd, purePile, hne]
      have hcostV : forestCostAt T v = 1 := by rw [hcost v]; simp [configAdd, purePile, hne.symm]
      have hforestZ : listTreeCost (T r) z ≤ forestCostAt T z :=
        Finset.single_le_sum (f := fun x => listTreeCost (T x) z)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have hforestV : listTreeCost (T r) v ≤ forestCostAt T v :=
        Finset.single_le_sum (f := fun x => listTreeCost (T x) v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have htokenZ : treeStock t z ≤ listTreeCost (T r) z := listTreeCost_mem_le (T r) t z hmem
      have htokenV : treeStock t v ≤ listTreeCost (T r) v := listTreeCost_mem_le (T r) t v hmem
      have hsource : sourceLeaves t ≤ P := by
        have htree : treeStock t z = sourceLeaves t := by
          rw [treeStock_leaf_counts hne t]; simp [configAdd, purePile, hne]
        rw [← htree]; exact htokenZ.trans (hforestZ.trans (by omega))
      have hhelper : helperLeaves t ≤ 1 := by
        have htree : treeStock t v = helperLeaves t := by
          rw [treeStock_leaf_counts hne t]; simp [configAdd, purePile, hne.symm]
        rw [← htree]; exact htokenV.trans (hforestV.trans (by omega))
      exact ⟨t, hhelper, hsource, treeStock_reaches_root t⟩

private theorem pureTree_sibling_bound {G : SimpleGraph V} {z v x : V}
    (hne : z ≠ v) (t : Tree G z v x) (hpure : helperLeaves t = 0) :
    2 ^ G.dist z x ≤ sourceLeaves t := by
  have hstock : treeStock t = purePile z (sourceLeaves t) := by
    rw [treeStock_leaf_counts hne t]
    funext y
    by_cases hyz : y = z
    · subst y; simp [configAdd, purePile, hne]
    · by_cases hyv : y = v
      · subst y; simp [configAdd, purePile, hne.symm, hpure]
      · simp [configAdd, purePile, hyz, hyv]
  have hdel := treeStock_reaches_root t
  rw [hstock] at hdel
  exact purePile_reach_lower_bound _ hdel

theorem trailPower_le_sourceSum {G : SimpleGraph V} {z v : V}
    (hne : z ≠ v) (trail : List (TrailStep G z v)) :
    trailPowerSum z trail ≤ trailSourceSum trail := by
  induction trail with
  | nil => simp [trailPowerSum, trailSourceSum]
  | cons s _ ih =>
      have hs := pureTree_sibling_bound hne s.sibling s.siblingPure
      simp only [trailPowerSum, trailSourceSum]
      exact Nat.add_le_add hs ih

theorem trailPowerSum_add_start {G : SimpleGraph V} {z v z' start finish : V}
    {trail : List (TrailStep G z v)} (hG : G.Connected)
    (hwalk : TrailWalk start finish trail) :
    trailPowerSum z' trail + 2 ^ G.dist z' start ≥ 2 ^ G.dist z' finish := by
  induction hwalk with
  | nil _ => simp [trailPowerSum]
  | @cons x y r s _ hd hr _ ih =>
      have hed : G.dist s.donor s.recipient = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr s.edge
      have htri := hG.dist_triangle (u := z') (v := s.donor) (w := s.recipient)
      have hdist : G.dist z' s.recipient ≤ G.dist z' s.donor + 1 := by
        simpa [hed] using htri
      have hpow : 2 ^ G.dist z' s.recipient ≤ 2 * 2 ^ G.dist z' s.donor := by
        calc
          2 ^ G.dist z' s.recipient ≤ 2 ^ (G.dist z' s.donor + 1) :=
            Nat.pow_le_pow_right (by decide) hdist
          _ = 2 * 2 ^ G.dist z' s.donor := by simp [pow_succ, Nat.mul_comm]
      subst x; subst y
      simp only [trailPowerSum]
      have htail : trailPowerSum z' _ + 2 ^ G.dist z' s.recipient ≥ 2 ^ G.dist z' r := ih
      omega

theorem trailPowerSum_ge_finish_of_nonincrease
    {G : SimpleGraph V} {z v z' start finish : V}
    {trail : List (TrailStep G z v)} (hG : G.Connected)
    (hwalk : TrailWalk start finish trail)
    (hbad : trailHasNonIncrease z' trail) :
    2 ^ G.dist z' finish ≤ trailPowerSum z' trail := by
  induction hwalk with
  | nil _ => simp [trailHasNonIncrease] at hbad
  | @cons x y r s _ hd hr tail ih =>
      simp only [trailHasNonIncrease] at hbad
      simp only [trailPowerSum]
      rcases hbad with hhead | htail
      · have hpow : 2 ^ G.dist z' s.recipient ≤ 2 ^ G.dist z' s.donor :=
          Nat.pow_le_pow_right (by decide) hhead
        have htailWeak := trailPowerSum_add_start (z' := z') hG tail
        subst x; subst y; omega
      · exact (ih htail).trans (Nat.le_add_left _ _)

theorem trail_distance_le_length {G : SimpleGraph V} {z v start finish : V}
    {trail : List (TrailStep G z v)} (hG : G.Connected)
    (hwalk : TrailWalk start finish trail) :
    G.dist start finish ≤ trail.length := by
  induction hwalk with
  | nil _ => simp
  | @cons x y r s _ hd hr _ ih =>
      have hed : G.dist x y = 1 := by
        subst x; subst y; exact SimpleGraph.dist_eq_one_iff_adj.mpr s.edge
      have htri := hG.dist_triangle (u := x) (v := y) (w := r)
      rw [hed] at htri
      simpa [List.length, Nat.add_comm] using htri.trans (Nat.add_le_add_left ih 1)

theorem trailStrict_distance_eq {G : SimpleGraph V} {z v start finish : V}
    {trail : List (TrailStep G z v)} (hG : G.Connected)
    (hwalk : TrailWalk start finish trail)
    (hstrict : trailStrictlyIncreasing z trail) :
    G.dist z finish = G.dist z start + trail.length := by
  induction hwalk with
  | nil _ => simp [trailStrictlyIncreasing]
  | @cons x y _ s _ hd hr _ ih =>
      rcases hstrict with ⟨hinc, htail⟩
      have hed : G.dist s.donor s.recipient = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr s.edge
      have htri := hG.dist_triangle (u := z) (v := s.donor) (w := s.recipient)
      have hupper : G.dist z s.recipient ≤ G.dist z s.donor + 1 := by
        simpa [hed] using htri
      have heq : G.dist z s.recipient = G.dist z s.donor + 1 := by omega
      subst x; subst y
      rw [ih htail, heq]
      simp only [List.length_cons]
      omega

theorem trailStrict_implies_geodesic_interval
    {G : SimpleGraph V} {z v r : V} {trail : List (TrailStep G z v)}
    (hG : G.Connected) (hwalk : TrailWalk v r trail)
    (hstrict : trailStrictlyIncreasing z trail) :
    G.dist z v + G.dist v r = G.dist z r := by
  have hdist := trailStrict_distance_eq hG hwalk hstrict
  have hroute := trail_distance_le_length hG hwalk
  have htri := hG.dist_triangle (u := z) (v := v) (w := r)
  omega

/-- Lower bound for one helper pebble at a distinct vertex `v ≠ z`. -/
theorem singleHelper_source_lower_bound {G : SimpleGraph V} {z v r : V}
    (hG : G.Connected) (hne : z ≠ v) (P : ℕ)
    (hreach : CanReachK G (configAdd (purePile z P) (purePile v 1)) r 1) :
    if G.dist z v + G.dist v r = G.dist z r then
      2 ^ G.dist z r - 2 ^ G.dist z v ≤ P
    else 2 ^ G.dist z r ≤ P := by
  obtain ⟨t, hhelper, hsource, htoken⟩ := actual_trace_has_bounded_tree P hne hreach
  have hhelperCases : helperLeaves t = 0 ∨ helperLeaves t = 1 := by omega
  rcases hhelperCases with hzero | hone
  · have hstock : treeStock t = purePile z (sourceLeaves t) := by
      rw [treeStock_leaf_counts hne t]
      funext y
      by_cases hyz : y = z
      · subst y; simp [configAdd, purePile, hne]
      · by_cases hyv : y = v
        · subst y; simp [configAdd, purePile, hne.symm, hzero]
        · simp [configAdd, purePile, hyz, hyv]
    have hpure := purePile_reach_lower_bound _ (by simpa [hstock] using htoken)
    by_cases hinterval : G.dist z v + G.dist v r = G.dist z r
    · simp only [if_pos hinterval]
      exact (Nat.sub_le _ _).trans (hpure.trans hsource)
    · simp only [if_neg hinterval]
      exact hpure.trans hsource
  · obtain ⟨trail, htrail⟩ := oneHelper_tree_has_trail t hone
    have hwalk : TrailWalk v r trail := helperTrail_walk htrail
    have hsum : trailSourceSum trail = sourceLeaves t := helperTrail_sourceSum htrail
    have hpowLe : trailPowerSum z trail ≤ sourceLeaves t := by
      rw [← hsum]; exact trailPower_le_sourceSum hne trail
    by_cases hinterval : G.dist z v + G.dist v r = G.dist z r
    · simp only [if_pos hinterval]
      have hbase : trailPowerSum z trail + 2 ^ G.dist z v ≥ 2 ^ G.dist z r := by
        simpa using trailPowerSum_add_start (z' := z) hG hwalk
      omega
    · simp only [if_neg hinterval]
      have hbad : trailHasNonIncrease z trail := by
        by_contra hno
        exact hinterval (trailStrict_implies_geodesic_interval hG hwalk (trailNoBad_strict trail hno))
      have hstrong := trailPowerSum_ge_finish_of_nonincrease (z' := z) hG hwalk hbad
      omega

theorem singleHelper_geodesic_interval_sufficient {G : SimpleGraph V} {z v r : V}
    (hG : G.Connected) (_hne : z ≠ v)
    (hinterval : G.dist z v + G.dist v r = G.dist z r) (P : ℕ)
    (hP : 2 ^ G.dist z r - 2 ^ G.dist z v ≤ P) :
    CanReachK G (configAdd (purePile z P) (purePile v 1)) r 1 := by
  let k := G.dist z v
  let ell := G.dist v r
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist z v
  let sent := 2 ^ ell - 1
  have hcost : sent * 2 ^ k = 2 ^ G.dist z r - 2 ^ k := by
    dsimp [sent, ell, k]
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.add_comm (G.dist v r) (G.dist z v), hinterval]
  have hstock : sent * 2 ^ p.length ≤ P := by
    rw [hp]; exact hcost.le.trans hP
  obtain ⟨A, hstepsFirst, hsent⟩ :=
    walk_delivery G p (purePile z P) sent (by simpa [purePile] using hstock)
  have hfirstReserve : Steps G
      (configAdd (purePile z P) (purePile v 1))
      (configAdd A (purePile v 1)) := steps_add_reserve G hstepsFirst
  have hroute : CanReachK G (purePile v (2 ^ ell)) r 1 :=
    geodesic_delivery G (purePile v (2 ^ ell)) v r (hG v r) 1 (by simp [purePile, ell])
  have hstockAtV : 2 ^ ell ≤ configAdd A (purePile v 1) v := by
    have hs : sent + 1 = 2 ^ ell := by
      dsimp [sent]
      have hp : 0 < 2 ^ ell := Nat.pow_pos (by decide)
      omega
    rw [configAdd_apply, purePile]
    simp; omega
  have hrouteStock : ConfigLe (purePile v (2 ^ ell)) (configAdd A (purePile v 1)) := by
    intro x
    by_cases hx : x = v
    · subst x; simpa [purePile] using hstockAtV
    · simp [purePile, configAdd, hx]
  obtain ⟨E, hstepsRoute, hroot⟩ := canReachK_monotone G r 1 hroute hrouteStock
  exact ⟨E, Steps.trans hfirstReserve hstepsRoute, hroot⟩

theorem singleHelper_direct_sufficient {G : SimpleGraph V} {z v r : V}
    (hG : G.Connected) (P : ℕ) (hP : 2 ^ G.dist z r ≤ P) :
    CanReachK G (configAdd (purePile z P) (purePile v 1)) r 1 := by
  have hsource : CanReachK G (purePile z P) r 1 :=
    geodesic_delivery G (purePile z P) z r (hG z r) 1 (by simpa [purePile] using hP)
  have hlarge : ConfigLe (purePile z P) (configAdd (purePile z P) (purePile v 1)) := by
    intro x; simp [configAdd, Nat.le_add_right]
  exact canReachK_monotone G r 1 hsource hlarge

/-- The exact single-helper source-pile threshold function. -/
noncomputable def singleHelperThreshold {G : SimpleGraph V} (z v r : V) : ℕ :=
  if G.dist z v + G.dist v r = G.dist z r then
    2 ^ G.dist z r - 2 ^ G.dist z v
  else 2 ^ G.dist z r

/-- Exact threshold characterization for one helper pebble at `v ≠ z`, including `v = r`. -/
theorem singleHelperThreshold_exact {G : SimpleGraph V} {z v r : V}
    (hG : G.Connected) (hne : z ≠ v) (P : ℕ) :
    CanReachK G (configAdd (purePile z P) (purePile v 1)) r 1 ↔
      singleHelperThreshold (G := G) z v r ≤ P := by
  constructor
  · intro hreach
    have h := singleHelper_source_lower_bound hG hne P hreach
    by_cases hinterval : G.dist z v + G.dist v r = G.dist z r
    · simpa [singleHelperThreshold, hinterval] using h
    · simpa [singleHelperThreshold, hinterval] using h
  · intro hthreshold
    by_cases hinterval : G.dist z v + G.dist v r = G.dist z r
    · apply singleHelper_geodesic_interval_sufficient hG hne hinterval P
      simpa [singleHelperThreshold, hinterval] using hthreshold
    · apply singleHelper_direct_sufficient hG P
      simpa [singleHelperThreshold, hinterval] using hthreshold

/-- Explicit helper-at-root specialization: when `v = r` (with `z ≠ r`), the
threshold evaluates to `0` and `P = 0` already suffices. -/
theorem singleHelperThreshold_helper_at_root {G : SimpleGraph V} {z r : V}
    (hG : G.Connected) (hne : z ≠ r) :
    singleHelperThreshold (G := G) z r r = 0 ∧
      CanReachK G (configAdd (purePile z 0) (purePile r 1)) r 1 := by
  have hth : singleHelperThreshold (G := G) z r r = 0 := by
    simp [singleHelperThreshold]
  refine ⟨hth, (singleHelperThreshold_exact hG hne 0).mpr (by rw [hth])⟩

/-- Explicit off-geodesic helper obstruction: an off-interval helper provides zero discount. -/
theorem singleHelper_off_geodesic_obstruction {G : SimpleGraph V} {z v r : V}
    (hG : G.Connected) (hne : z ≠ v)
    (hoff : G.dist z v + G.dist v r ≠ G.dist z r) (P : ℕ) (hP : P < 2 ^ G.dist z r) :
    ¬ CanReachK G (configAdd (purePile z P) (purePile v 1)) r 1 := by
  intro hwin
  have hth := (singleHelperThreshold_exact hG hne P).mp hwin
  simp only [singleHelperThreshold, if_neg hoff] at hth
  omega

/-- A universal exact-mass `2^dist(z,r)` guarantee forces every vertex into the
geodesic interval between `z` and `r`. -/
theorem universal_mass_power_forces_interval
    (G : SimpleGraph V) (hG : G.Connected) (z r v : V)
    (hMass : ∀ C : Config V, mass C = 2 ^ G.dist z r → CanReachK G C r 1) :
    G.dist z v + G.dist v r = G.dist z r := by
  by_contra hinterval
  by_cases hzv : z = v
  · subst v; simp at hinterval
  · let C := configAdd (purePile z (2 ^ G.dist z r - 1)) (purePile v 1)
    have hmass : mass C = 2 ^ G.dist z r := by
      dsimp [C]
      rw [mass_configAdd, purePile_mass, purePile_mass]
      have hp : 0 < 2 ^ G.dist z r := Nat.pow_pos (by decide)
      omega
    exact singleHelper_off_geodesic_obstruction hG hzv hinterval
      (2 ^ G.dist z r - 1) (by have hp : 0 < 2 ^ G.dist z r := Nat.pow_pos (by decide); omega)
      (hMass C hmass)

/-- Rooted eccentricity form of the necessary interval condition. -/
theorem rooted_universal_power_forces_all_farthest_intervals
    (G : SimpleGraph V) (hG : G.Connected) (r z v : V)
    (hzfar : G.dist z r = (G.eccent r).toNat)
    (hMass : ∀ C : Config V, mass C = 2 ^ (G.eccent r).toNat → CanReachK G C r 1) :
    G.dist z v + G.dist v r = G.dist z r := by
  apply universal_mass_power_forces_interval G hG z r v
  intro C hC
  exact hMass C (by rw [← hzfar]; exact hC)

/-- Necessary geodesic-interval rigidity: `π(G) = 2^diam(G)` forces every vertex
onto some shortest path between every diametric pair. -/
theorem diameter_universal_power_forces_all_diametral_intervals
    (G : SimpleGraph V) (hG : G.Connected) (z r v : V)
    (hzr : G.dist z r = G.diam)
    (hMass : ∀ C : Config V, mass C = 2 ^ G.diam → CanReachK G C r 1) :
    G.dist z v + G.dist v r = G.dist z r := by
  apply universal_mass_power_forces_interval G hG z r v
  intro C hC
  exact hMass C (by rw [← hzr]; exact hC)

/-!
### Non-converse witness: the octahedron `K_{2,2,2}`

The octahedron satisfies the diametric geodesic-interval property with diameter `2`,
yet `π(K_{2,2,2}) = 6 > 4 = 2^2`.
-/

def octahedron : SimpleGraph (Fin 6) where
  Adj a b := a.val / 2 ≠ b.val / 2
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := fun _ h => h rfl

instance : DecidableRel octahedron.Adj :=
  fun a b => inferInstanceAs (Decidable (a.val / 2 ≠ b.val / 2))

theorem octahedron_connected : octahedron.Connected := by
  haveI : Nonempty (Fin 6) := ⟨0⟩
  refine ⟨?_⟩
  intro a b
  by_cases hab : a = b
  · subst b; exact SimpleGraph.Reachable.refl a
  · by_cases hadj : octahedron.Adj a b
    · exact hadj.reachable
    · have hmid : ∃ c : Fin 6, octahedron.Adj a c ∧ octahedron.Adj c b := by
        have hpart : a.val / 2 = b.val / 2 := by
          simp [octahedron] at hadj; exact hadj
        clear hadj
        revert a b hab hpart; decide
      obtain ⟨c, hac, hcb⟩ := hmid
      exact hac.reachable.trans hcb.reachable

theorem octahedron_dist_eq (a b : Fin 6) :
    octahedron.dist a b = if a = b then 0 else if a.val / 2 ≠ b.val / 2 then 1 else 2 := by
  by_cases hab : a = b
  · subst b; simp
  · by_cases hadj : octahedron.Adj a b
    · have h1 : octahedron.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rw [h1]
      have hne : a.val / 2 ≠ b.val / 2 := hadj
      simp [hab, hne]
    · have hpart : a.val / 2 = b.val / 2 := by
        simp [octahedron] at hadj; exact hadj
      have hne0 : octahedron.dist a b ≠ 0 := by
        intro h0
        have := (SimpleGraph.Connected.dist_eq_zero_iff octahedron_connected).mp h0
        exact hab this
      have hne1 : octahedron.dist a b ≠ 1 := by
        intro h1; exact hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      have hmid : ∃ c : Fin 6, octahedron.Adj a c ∧ octahedron.Adj c b := by
        clear hadj hne0 hne1
        revert a b hab hpart; decide
      obtain ⟨c, hac, hcb⟩ := hmid
      have hle : octahedron.dist a b ≤ 2 := by
        have htri := octahedron_connected.dist_triangle (u := a) (v := c) (w := b)
        have h1 : octahedron.dist a c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hac
        have h2 : octahedron.dist c b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcb
        omega
      simp [hab, hpart]; omega

theorem octahedron_diam : octahedron.diam = 2 := by
  have hle : ∀ a b : Fin 6, octahedron.edist a b ≤ (2 : ℕ) := by
    intro a b
    have hr := octahedron_connected.preconnected a b
    have hlt : octahedron.edist a b ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr hr
    have hd : octahedron.dist a b ≤ 2 := by
      rw [octahedron_dist_eq]
      split_ifs <;> omega
    calc
      octahedron.edist a b = (octahedron.dist a b : ℕ∞) := by
        symm; exact ENat.natCast_toNat hlt
      _ ≤ (2 : ℕ) := by exact_mod_cast hd
  have h01 : octahedron.edist 0 1 = (2 : ℕ) := by
    have hlt : octahedron.edist 0 1 ≠ ⊤ :=
      SimpleGraph.edist_ne_top_iff_reachable.mpr (octahedron_connected.preconnected 0 1)
    have hd : octahedron.dist 0 1 = 2 := by
      rw [octahedron_dist_eq]; decide
    rw [← ENat.natCast_toNat hlt]
    exact_mod_cast hd
  have heq : octahedron.ediam = (2 : ℕ) := by
    apply le_antisymm
    · exact SimpleGraph.ediam_le_of_edist_le hle
    · rw [← h01]; exact SimpleGraph.edist_le_ediam
  change octahedron.ediam.toNat = 2
  rw [heq]; rfl

theorem octahedron_interval_property (z r v : Fin 6)
    (hdiam : octahedron.dist z r = octahedron.diam) :
    octahedron.dist z v + octahedron.dist v r = octahedron.dist z r := by
  rw [octahedron_diam] at hdiam
  simp only [octahedron_dist_eq] at hdiam ⊢
  revert z r v hdiam
  decide

/-- `K_{2,2,2}` fails universal reachability at mass `5` (hence at `2^diam = 4`). -/
theorem octahedron_not_universal_at_five : ¬ UniversalAtMass octahedron 5 1 := by
  intro hU
  let C : Config (Fin 6) := fun v => if v = 0 then 0 else 1
  have hmass : (∑ v ∈ Finset.univ, C v) = 5 := by decide
  obtain ⟨D, hsteps, hroot⟩ := hU C hmass 0
  cases hsteps with
  | refl => simp [C] at hroot
  | step hfirst _ =>
      cases hfirst with
      | move u _ _ _ _ hstock _ _ _ =>
          have : C u ≤ 1 := by dsimp [C]; split_ifs <;> omega
          omega

theorem octahedron_not_universal_at_four : ¬ UniversalAtMass octahedron 4 1 := by
  intro hU
  let C : Config (Fin 6) := fun v => if v = 0 then 0 else if v = 1 then 0 else 1
  have hmass : (∑ v ∈ Finset.univ, C v) = 4 := by decide
  obtain ⟨D, hsteps, hroot⟩ := hU C hmass 0
  cases hsteps with
  | refl => simp [C] at hroot
  | step hfirst _ =>
      cases hfirst with
      | move u _ _ _ _ hstock _ _ _ =>
          have : C u ≤ 1 := by dsimp [C]; split_ifs <;> omega
          omega

private theorem octahedron_reach_zero (C : Config (Fin 6))
    (hmass : (∑ v ∈ Finset.univ, C v) = 6) : CanReachK octahedron C 0 1 := by
  by_cases h0 : 1 ≤ C 0
  · exact canReachK_of_stock octahedron C 0 1 h0
  · have hC0 : C 0 = 0 := by omega
    by_cases h2 : 2 ≤ C 2
    · have hadj : octahedron.Adj 2 0 := by decide
      refine ⟨stepUpdate C 2 0, Steps.single (stepUpdate_legal octahedron C hadj h2), ?_⟩
      rw [stepUpdate_target C (octahedron.ne_of_adj hadj)]; omega
    · by_cases h3 : 2 ≤ C 3
      · have hadj : octahedron.Adj 3 0 := by decide
        refine ⟨stepUpdate C 3 0, Steps.single (stepUpdate_legal octahedron C hadj h3), ?_⟩
        rw [stepUpdate_target C (octahedron.ne_of_adj hadj)]; omega
      · by_cases h4 : 2 ≤ C 4
        · have hadj : octahedron.Adj 4 0 := by decide
          refine ⟨stepUpdate C 4 0, Steps.single (stepUpdate_legal octahedron C hadj h4), ?_⟩
          rw [stepUpdate_target C (octahedron.ne_of_adj hadj)]; omega
        · by_cases h5 : 2 ≤ C 5
          · have hadj : octahedron.Adj 5 0 := by decide
            refine ⟨stepUpdate C 5 0, Steps.single (stepUpdate_legal octahedron C hadj h5), ?_⟩
            rw [stepUpdate_target C (octahedron.ne_of_adj hadj)]; omega
          · have hsum : C 0 + C 1 + C 2 + C 3 + C 4 + C 5 = 6 := by
              rw [show (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide] at hmass
              simpa [Nat.add_assoc] using hmass
            by_cases h1ge4 : 4 ≤ C 1
            · exact geodesic_delivery octahedron C 1 0 (octahedron_connected 1 0) 1
                (by rw [octahedron_dist_eq]; simp; omega)
            · have hpos : 1 ≤ C 2 ∨ 1 ≤ C 3 ∨ 1 ≤ C 4 ∨ 1 ≤ C 5 := by omega
              have h1ge2 : 2 ≤ C 1 := by omega
              have step2 (w : Fin 6) (hw1 : octahedron.Adj 1 w) (hw0 : octahedron.Adj w 0)
                  (hw : 1 ≤ C w) : CanReachK octahedron C 0 1 := by
                let C1 := stepUpdate C 1 w
                have hs1 : PebblingStep octahedron C C1 := stepUpdate_legal octahedron C hw1 h1ge2
                have hCw : 2 ≤ C1 w := by
                  rw [show C1 w = C w + 1 from stepUpdate_target C (octahedron.ne_of_adj hw1)]; omega
                let C2 := stepUpdate C1 w 0
                have hs2 : PebblingStep octahedron C1 C2 := stepUpdate_legal octahedron C1 hw0 hCw
                refine ⟨C2, Steps.step hs1 (Steps.single hs2), ?_⟩
                rw [show C2 0 = C1 0 + 1 from stepUpdate_target C1 (octahedron.ne_of_adj hw0)]; omega
              rcases hpos with h | h | h | h
              · exact step2 2 (by decide) (by decide) h
              · exact step2 3 (by decide) (by decide) h
              · exact step2 4 (by decide) (by decide) h
              · exact step2 5 (by decide) (by decide) h

/-- Involutive automorphism of `K_{2,2,2}` swapping vertex `0` with `r`. -/
private def octSym (r x : Fin 6) : Fin 6 :=
  let p := r.val / 2
  let q := x.val / 2
  let q' := if q = 0 then p else if q = p then 0 else q
  let b := x.val % 2
  let b' := if r.val % 2 = 0 then b else 1 - b
  ⟨2 * q' + b', by dsimp [p, q, q', b, b']; split_ifs <;> omega⟩

private theorem octSym_adj : ∀ r a b : Fin 6,
    octahedron.Adj a b → octahedron.Adj (octSym r a) (octSym r b) := by decide

private theorem octSym_zero : ∀ r : Fin 6, octSym r 0 = r := by decide

private theorem octSym_inv : ∀ r x : Fin 6, octSym r (octSym r x) = x := by decide

/-- Symmetry transport shows `π(K_{2,2,2}) = 6`, strictly exceeding `2^diam = 4`. -/
theorem octahedron_universal_at_six : UniversalAtMass octahedron 6 1 := by
  intro C hmass r
  let g := octSym r
  have hg_adj : ∀ a b, octahedron.Adj a b → octahedron.Adj (g a) (g b) := octSym_adj r
  have hg_zero : g 0 = r := octSym_zero r
  have hg_inv : ∀ x, g (g x) = x := octSym_inv r
  let C' : Config (Fin 6) := fun x => C (g x)
  have hsum : (∑ x ∈ Finset.univ, C' x) = 6 := by
    let e : Fin 6 ≃ Fin 6 := ⟨g, g, hg_inv, hg_inv⟩
    calc
      (∑ x ∈ Finset.univ, C (g x)) = ∑ y ∈ Finset.univ, C y :=
        Fintype.sum_equiv e (fun x => C (g x)) C (fun _ => rfl)
      _ = 6 := hmass
  obtain ⟨D, hsteps, hD0⟩ := octahedron_reach_zero C' hsum
  have hlift : ∀ {A B : Config (Fin 6)}, Steps octahedron A B →
      Steps octahedron (fun y => A (g y)) (fun y => B (g y)) := by
    intro A B hs
    induction hs with
    | refl _ => exact Steps.refl _
    | @step A M B hmove _ ih =>
        apply Steps.step _ ih
        cases hmove with
        | move u v _ _ hadj hstock hsrc htgt hother =>
            refine PebblingStep.move (g u) (g v) _ _ (hg_adj u v hadj) ?_ ?_ ?_ ?_
            · simpa [hg_inv] using hstock
            · simpa [hg_inv] using hsrc
            · simpa [hg_inv] using htgt
            · intro w hwu hwv
              apply hother (g w)
              · intro h; apply hwu; rw [← hg_inv w, h]
              · intro h; apply hwv; rw [← hg_inv w, h]
  have hres := hlift hsteps
  have hstart : (fun y => C' (g y)) = C := by funext y; simp [C', hg_inv]
  rw [hstart] at hres
  refine ⟨fun y => D (g y), hres, ?_⟩
  have hgr : g r = 0 := by rw [← hg_zero, hg_inv]
  simpa [hgr] using hD0

end PaperR4.SingleHelper
