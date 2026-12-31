import PaperD2.Basic
import Mathlib.Data.Finset.Dedup

/-! Exact multi-target reachability equivalence via componentwise-minimal
one-pebble demands, ancestral token reconstruction, and reserve composition. -/

namespace PaperD2

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A concrete finite legal trace supplying at least one pebble at `target`. -/
structure TargetSchedule (G : SimpleGraph V) where
  target : V
  initial : Config V
  finish : Config V
  trace : Steps G initial finish
  delivered : 1 ≤ finish target

/-- Pointwise sum of a finite list of configurations. -/
def sumStocks : List (Config V) → Config V
  | [] => fun _ => 0
  | C :: rest => configAdd C (sumStocks rest)

/-- Multiplicity vector counting how many schedules deliver to each vertex. -/
def targetCount (G : SimpleGraph V) : List (TargetSchedule G) → Config V
  | [] => fun _ => 0
  | w :: rest => configAdd (fun v => if v = w.target then 1 else 0) (targetCount G rest)

theorem sumStocks_append (xs ys : List (Config V)) :
    sumStocks (xs ++ ys) = configAdd (sumStocks xs) (sumStocks ys) := by
  induction xs with
  | nil => funext v; simp [sumStocks, configAdd]
  | cons x rest ih => funext v; simp [sumStocks, configAdd, ih, Nat.add_assoc]

theorem supplied_schedules_compose (G : SimpleGraph V) (ws : List (TargetSchedule G)) :
    ∃ D, Steps G (sumStocks (ws.map TargetSchedule.initial)) D ∧
      ConfigLe (targetCount G ws) D := by
  induction ws with
  | nil =>
      refine ⟨sumStocks [], Steps.refl _, ?_⟩
      intro v; exact Nat.zero_le _
  | cons w rest ih =>
      obtain ⟨Drest, hrest, hout⟩ := ih
      let restStock := sumStocks (rest.map TargetSchedule.initial)
      have hfirst : Steps G (configAdd w.initial restStock)
          (configAdd w.finish restStock) := steps_add_reserve G w.trace
      have hsecond := steps_add_reserve_left G w.finish _ _ hrest
      refine ⟨configAdd w.finish Drest, Steps.trans hfirst hsecond, ?_⟩
      intro v
      change (if v = w.target then 1 else 0) + targetCount G rest v ≤
        w.finish v + Drest v
      have hrestv := hout v
      have hw : (if v = w.target then 1 else 0) ≤ w.finish v := by
        by_cases hv : v = w.target
        · simpa [hv] using w.delivered
        · simp [hv]
      omega

/-- A live pebble together with a source stock capable of delivering it to `vertex`. -/
structure SourceToken (G : SimpleGraph V) where
  vertex : V
  cost : Config V
  delivered : CanReachK G cost vertex 1

/-- Merge two live pebbles at a donor by firing across an adjacent edge. -/
def mergeToken (G : SimpleGraph V) (donor recipient : V) (edge : G.Adj donor recipient)
    (a b : SourceToken G) (ha : a.vertex = donor) (hb : b.vertex = donor) : SourceToken G := by
  refine ⟨recipient, configAdd a.cost b.cost, ?_⟩
  obtain ⟨Da, haSteps, haStock⟩ := a.delivered
  obtain ⟨Db, hbSteps, hbStock⟩ := b.delivered
  have hfirst := steps_add_reserve G haSteps (B := b.cost)
  have hsecond := steps_add_reserve_left G Da b.cost Db hbSteps
  have hjoint : Steps G (configAdd a.cost b.cost) (configAdd Da Db) :=
    Steps.trans hfirst hsecond
  have hdonor : 2 ≤ configAdd Da Db donor := by
    change 2 ≤ Da donor + Db donor
    have hA : 1 ≤ Da donor := by simpa [ha] using haStock
    have hB : 1 ≤ Db donor := by simpa [hb] using hbStock
    omega
  have hmove : PebblingStep G (configAdd Da Db) (stepUpdate (configAdd Da Db) donor recipient) :=
    stepUpdate_legal G (configAdd Da Db) edge hdonor
  refine ⟨stepUpdate (configAdd Da Db) donor recipient,
    Steps.trans hjoint (Steps.single hmove), ?_⟩
  rw [stepUpdate_target _ (G.ne_of_adj edge)]
  exact Nat.le_add_left 1 _

/-- Per-vertex lists of live tokens tracking ancestral source stocks. -/
abbrev TokenStock (G : SimpleGraph V) := V → List (SourceToken G)

def tokenStockConfig (G : SimpleGraph V) (T : TokenStock G) : Config V :=
  fun v => (T v).length

def listTokenCost (G : SimpleGraph V) : List (SourceToken G) → V → ℕ
  | [], _ => 0
  | x :: xs, s => x.cost s + listTokenCost G xs s

def tokenCostAt (G : SimpleGraph V) (T : TokenStock G) (s v : V) : ℕ :=
  listTokenCost G (T v) s

def totalTokenCost (G : SimpleGraph V) (T : TokenStock G) (s : V) : ℕ :=
  ∑ v ∈ Finset.univ, tokenCostAt G T s v

def initialToken (G : SimpleGraph V) (v : V) : SourceToken G :=
  ⟨v, fun s => if s = v then 1 else 0, ⟨fun s => if s = v then 1 else 0, Steps.refl _, by simp⟩⟩

def initialTokenStock (G : SimpleGraph V) (C : Config V) : TokenStock G :=
  fun v => List.replicate (C v) (initialToken G v)

def fireTokenStock (G : SimpleGraph V) (T : TokenStock G) (donor recipient : V)
    (edge : G.Adj donor recipient) (a b : SourceToken G) (rest : List (SourceToken G))
    (ha : a.vertex = donor) (hb : b.vertex = donor) : TokenStock G :=
  fun v => if v = donor then rest else if v = recipient then
    mergeToken G donor recipient edge a b ha hb :: T recipient else T v

private theorem listTokenCost_replicate (G : SimpleGraph V) (n : ℕ) (x : SourceToken G) (s : V) :
    listTokenCost G (List.replicate n x) s = n * x.cost s := by
  induction n with
  | zero => simp [listTokenCost]
  | succ n ih =>
      simp only [List.replicate_succ, listTokenCost]
      rw [ih, Nat.succ_mul]
      omega

theorem initialToken_cost_sum (G : SimpleGraph V) (C : Config V) (s : V) :
    totalTokenCost G (initialTokenStock G C) s = C s := by
  classical
  unfold totalTokenCost initialTokenStock tokenCostAt
  simp only [listTokenCost_replicate]
  have hpoint : ∀ v, C v * (if s = v then 1 else 0) = if v = s then C s else 0 := by
    intro v
    by_cases h : v = s
    · subst v; simp
    · simp [h, Ne.symm h]
  calc
    (∑ v ∈ Finset.univ, C v * (if s = v then 1 else 0)) =
        ∑ v ∈ Finset.univ, if v = s then C s else 0 :=
      Finset.sum_congr rfl fun v _ => hpoint v
    _ = C s := by simp [Finset.sum_ite_eq']

private theorem initialTokenStock_projection (G : SimpleGraph V) (C : Config V) (v : V) :
    tokenStockConfig G (initialTokenStock G C) v = C v := by
  simp [tokenStockConfig, initialTokenStock]

private theorem initialTokenStock_location (G : SimpleGraph V) (C : Config V) :
    ∀ v x, x ∈ initialTokenStock G C v → x.vertex = v := by
  intro v x hx
  rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
  rfl

private theorem listTokenCost_append (G : SimpleGraph V) (xs ys : List (SourceToken G)) (s : V) :
    listTokenCost G (xs ++ ys) s = listTokenCost G xs s + listTokenCost G ys s := by
  induction xs with
  | nil => simp [listTokenCost]
  | cons x xs ih => simp only [List.cons_append, listTokenCost]; rw [ih, Nat.add_assoc]

private theorem listTokenCost_take_le (G : SimpleGraph V)
    (xs : List (SourceToken G)) (n : ℕ) (s : V) :
    listTokenCost G (xs.take n) s ≤ listTokenCost G xs s := by
  have hdecomp : listTokenCost G xs s =
      listTokenCost G (xs.take n) s + listTokenCost G (xs.drop n) s := by
    rw [← listTokenCost_append, List.take_append_drop]
  omega

private theorem sum_univ_split_two (f : V → ℕ) (u v : V) (huv : u ≠ v) :
    (∑ x ∈ Finset.univ, f x) =
      f u + f v + (∑ x ∈ (Finset.univ.erase u).erase v, f x) := by
  have hu : u ∈ Finset.univ := Finset.mem_univ u
  have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.sum_erase_add Finset.univ f hu]
  rw [← Finset.sum_erase_add (Finset.univ.erase u) f hv]
  omega

private theorem fireTokenStock_matches_step (G : SimpleGraph V) (T : TokenStock G)
    (C D : Config V) (donor recipient : V) (edge : G.Adj donor recipient)
    (a b : SourceToken G) (rest : List (SourceToken G))
    (ha : a.vertex = donor) (hb : b.vertex = donor)
    (hparts : T donor = a :: b :: rest) (hproj : tokenStockConfig G T = C)
    (hsource : D donor = C donor - 2)
    (htarget : D recipient = C recipient + 1)
    (hother : ∀ v, v ≠ donor → v ≠ recipient → D v = C v) :
    tokenStockConfig G (fireTokenStock G T donor recipient edge a b rest ha hb) = D := by
  have hne : donor ≠ recipient := G.ne_of_adj edge
  funext v
  by_cases hd : v = donor
  · subst v
    have hp := congrFun hproj donor
    simp only [tokenStockConfig] at hp
    simp only [tokenStockConfig, fireTokenStock, ite_true]
    have hlen : (T donor).length = 2 + rest.length := by
      rw [hparts]; simp only [List.length_cons]; omega
    rw [hsource, ← hp, hlen]; omega
  · by_cases hr : v = recipient
    · subst v
      have hp := congrFun hproj recipient
      simp only [tokenStockConfig] at hp
      simp only [tokenStockConfig, fireTokenStock, ite_eq_right (Ne.symm hne), ite_true]
      rw [htarget, ← hp]; simp
    · have hp := congrFun hproj v
      simp only [tokenStockConfig] at hp
      simp only [tokenStockConfig, fireTokenStock, ite_eq_right hd, ite_eq_right hr]
      rw [hother v hd hr, hp]

private theorem fireTokenStock_totalCost (G : SimpleGraph V) (T : TokenStock G)
    (donor recipient s : V) (edge : G.Adj donor recipient)
    (a b : SourceToken G) (rest : List (SourceToken G))
    (ha : a.vertex = donor) (hb : b.vertex = donor)
    (hparts : T donor = a :: b :: rest) :
    totalTokenCost G T s =
      totalTokenCost G (fireTokenStock G T donor recipient edge a b rest ha hb) s := by
  let T' := fireTokenStock G T donor recipient edge a b rest ha hb
  have hne := G.ne_of_adj edge
  have hlocal : tokenCostAt G T s donor + tokenCostAt G T s recipient =
      tokenCostAt G T' s donor + tokenCostAt G T' s recipient := by
    have hd : T' donor = rest := by simp [T', fireTokenStock]
    have hr : T' recipient = mergeToken G donor recipient edge a b ha hb :: T recipient := by
      simp [T', fireTokenStock, hne.symm]
    unfold tokenCostAt
    rw [hparts, hd, hr]
    simp [listTokenCost, mergeToken, configAdd]
    omega
  have hrest : (∑ x ∈ (Finset.univ.erase donor).erase recipient, tokenCostAt G T s x) =
      (∑ x ∈ (Finset.univ.erase donor).erase recipient, tokenCostAt G T' s x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    have hxr : x ≠ recipient := hx'.1
    have hxd : x ≠ donor := (Finset.mem_erase.mp hx'.2).1
    simp [T', tokenCostAt, fireTokenStock, hxd, hxr]
  change (∑ x ∈ Finset.univ, tokenCostAt G T s x) = ∑ x ∈ Finset.univ, tokenCostAt G T' s x
  rw [sum_univ_split_two _ donor recipient hne, sum_univ_split_two _ donor recipient hne, hlocal, hrest]

private theorem takeTwo {α : Type u} (xs : List α) (h : 2 ≤ xs.length) :
    ∃ a b rest, xs = a :: b :: rest := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => simp at h
    | cons b rest => exact ⟨a, b, rest, rfl⟩

private theorem oneStepTokenStock (G : SimpleGraph V) (C D : Config V)
    (T : TokenStock G) (hproj : tokenStockConfig G T = C)
    (hloc : ∀ v x, x ∈ T v → x.vertex = v) (hstep : PebblingStep G C D) :
    ∃ T', tokenStockConfig G T' = D ∧
      (∀ v x, x ∈ T' v → x.vertex = v) ∧
      (∀ v x, x ∈ T' v → CanReachK G x.cost x.vertex 1) ∧
      (∀ s, totalTokenCost G T s = totalTokenCost G T' s) := by
  cases hstep with
  | move donor recipient _ _ edge hstock hsource htarget hother =>
    have hne := G.ne_of_adj edge
    have hlen : 2 ≤ (T donor).length := by
      have hp := congrFun hproj donor
      rw [show (T donor).length = C donor by simpa [tokenStockConfig] using hp]
      exact hstock
    obtain ⟨a, b, rest, hparts⟩ := takeTwo (T donor) hlen
    have ha : a.vertex = donor := hloc donor a (by rw [hparts]; simp)
    have hb : b.vertex = donor := hloc donor b (by rw [hparts]; simp)
    let T' := fireTokenStock G T donor recipient edge a b rest ha hb
    refine ⟨T', ?_, ?_, ?_, ?_⟩
    · exact fireTokenStock_matches_step G T C D donor recipient edge a b rest ha hb
        hparts hproj hsource htarget hother
    · intro v x hx
      by_cases hd : v = donor
      · subst v
        have hx' : x ∈ rest := by simpa [T', fireTokenStock] using hx
        exact hloc donor x (by rw [hparts]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hx'))
      · by_cases hr : v = recipient
        · subst v
          have hx' : x ∈ mergeToken G donor recipient edge a b ha hb :: T recipient := by
            simpa [T', fireTokenStock, hne.symm] using hx
          rcases List.mem_cons.mp hx' with rfl | hx'
          · rfl
          · exact hloc recipient x hx'
        · have hx' : x ∈ T v := by simpa [T', fireTokenStock, hd, hr] using hx
          exact hloc v x hx'
    · intro v x _
      exact x.delivered
    · intro s
      exact fireTokenStock_totalCost G T donor recipient s edge a b rest ha hb hparts

private theorem stepsTokenStock (G : SimpleGraph V) (C D : Config V) (T : TokenStock G)
    (hproj : tokenStockConfig G T = C)
    (hloc : ∀ v x, x ∈ T v → x.vertex = v) (hsteps : Steps G C D) :
    ∃ T', tokenStockConfig G T' = D ∧
      (∀ v x, x ∈ T' v → x.vertex = v) ∧
      (∀ v x, x ∈ T' v → CanReachK G x.cost x.vertex 1) ∧
      (∀ s, totalTokenCost G T s = totalTokenCost G T' s) := by
  induction hsteps generalizing T with
  | refl => exact ⟨T, hproj, hloc, (fun _ x _ => x.delivered), fun _ => rfl⟩
  | step hfirst _ ih =>
    obtain ⟨Tmid, hmid, hlocmid, _, hcost⟩ := oneStepTokenStock G _ _ T hproj hloc hfirst
    obtain ⟨Tfinal, hfinal, hlocfinal, hdfinal, hcostRest⟩ := ih Tmid hmid hlocmid
    exact ⟨Tfinal, hfinal, hlocfinal, hdfinal, fun s => (hcost s).trans (hcostRest s)⟩

/-- Exact ancestral token conservation across any finite legal execution. -/
theorem traceTokenAncestry (G : SimpleGraph V) (C D : Config V) (hsteps : Steps G C D) :
    ∃ T, tokenStockConfig G T = D ∧
      (∀ v x, x ∈ T v → x.vertex = v) ∧
      (∀ v x, x ∈ T v → CanReachK G x.cost x.vertex 1) ∧
      (∀ s, totalTokenCost G T s = C s) := by
  have hp : tokenStockConfig G (initialTokenStock G C) = C := by
    funext v; exact initialTokenStock_projection G C v
  obtain ⟨T, hT, hl, hd, hc⟩ := stepsTokenStock G C D (initialTokenStock G C) hp
    (initialTokenStock_location G C) hsteps
  exact ⟨T, hT, hl, hd, fun s => (hc s).symm.trans (initialToken_cost_sum G C s)⟩

/-- Select exactly `requested v` delivered tokens at each vertex `v`; their
ancestral stocks sum coordinatewise to at most `C`. -/
theorem traceSelectsOutputTokens (G : SimpleGraph V) (C D requested : Config V)
    (hsteps : Steps G C D) (hrequested : ConfigLe requested D) :
    ∃ Selected : TokenStock G,
      (∀ v, (Selected v).length = requested v) ∧
      (∀ v x, x ∈ Selected v → x.vertex = v) ∧
      (∀ v x, x ∈ Selected v → CanReachK G x.cost v 1) ∧
      (∀ s, totalTokenCost G Selected s ≤ C s) := by
  obtain ⟨T, hproj, hloc, hdeliv, hcost⟩ := traceTokenAncestry G C D hsteps
  let Selected : TokenStock G := fun v => (T v).take (requested v)
  refine ⟨Selected, ?_, ?_, ?_, ?_⟩
  · intro v
    have hn : requested v ≤ (T v).length := by
      calc requested v ≤ D v := hrequested v
        _ = (T v).length := (congrFun hproj v).symm
    exact List.length_take_of_le hn
  · intro v x hx
    exact hloc v x (List.mem_of_mem_take hx)
  · intro v x hx
    have hv := hloc v x (List.mem_of_mem_take hx)
    have hd := hdeliv v x (List.mem_of_mem_take hx)
    simpa [hv] using hd
  · intro s
    have hle : totalTokenCost G Selected s ≤ totalTokenCost G T s := by
      unfold totalTokenCost tokenCostAt
      exact Finset.sum_le_sum fun v _ => listTokenCost_take_le G (T v) (requested v) s
    exact le_trans hle (le_of_eq (hcost s))

/-- Componentwise-minimal winning stock delivering one pebble to `t`. -/
def IsMinimalDemand (G : SimpleGraph V) (t : V) (w : Config V) : Prop :=
  CanReachK G w t 1 ∧ ∀ u, CanReachK G u t 1 → ConfigLe u w → ConfigLe w u

/-- The unit stock placing one pebble at `t` and zero elsewhere. -/
def unitDemand (t : V) : Config V := fun v => if v = t then 1 else 0

theorem zero_execution_stays_zero (G : SimpleGraph V) (D : Config V)
    (h : Steps G (fun _ => 0) D) : D = (fun _ => 0) := by
  cases h with
  | refl => rfl
  | step first _ =>
    cases first with
    | move _ _ _ _ _ stock _ _ _ => simp at stock

/-- The unit stock at `t` is always a componentwise-minimal winning demand for `t`. -/
theorem unitDemand_is_minimal (G : SimpleGraph V) (t : V) :
    IsMinimalDemand G t (unitDemand t) := by
  refine ⟨⟨unitDemand t, Steps.refl _, by simp [unitDemand]⟩, ?_⟩
  intro u hu hle v
  have ht : 1 ≤ u t := by
    by_contra hnot
    have htzero : u t = 0 := by omega
    have hzero : u = (fun _ => 0) := by
      funext w
      by_cases hw : w = t
      · subst w; exact htzero
      · have hbound := hle w; simp [unitDemand, hw] at hbound; omega
    obtain ⟨D, run, delivered⟩ := hu
    rw [hzero] at run
    rw [zero_execution_stays_zero G D run] at delivered
    simp at delivered
  by_cases hv : v = t
  · subst v; simpa [unitDemand] using ht
  · simp [unitDemand, hv]

/-- Every minimal winning demand for `t` puts either `0` or `1` pebble at `t`. -/
theorem minimalDemand_target_coord (G : SimpleGraph V) (t : V)
    (w : Config V) (hminimal : IsMinimalDemand G t w) : w t = 0 ∨ w t = 1 := by
  by_cases hpos : 0 < w t
  · have hunitwin : CanReachK G (unitDemand t) t 1 :=
      ⟨unitDemand t, Steps.refl _, by simp [unitDemand]⟩
    have hunitle : ConfigLe (unitDemand t) w := by
      intro v
      by_cases hv : v = t
      · subst v; simpa [unitDemand] using Nat.succ_le_iff.mpr hpos
      · simp [unitDemand, hv]
    have hwunit := hminimal.2 _ hunitwin hunitle
    have hu := hunitle t
    have hw := hwunit t
    simp only [unitDemand, ite_true] at hu hw
    omega
  · left; exact Nat.eq_zero_of_not_pos hpos

/-- Any minimal winning demand placing a positive stock at its own target equals `unitDemand t`. -/
theorem minimalDemand_eq_unit_of_pos (G : SimpleGraph V) (t : V)
    (w : Config V) (hminimal : IsMinimalDemand G t w) (hpos : 0 < w t) :
    w = unitDemand t := by
  have hunitwin : CanReachK G (unitDemand t) t 1 :=
    ⟨unitDemand t, Steps.refl _, by simp [unitDemand]⟩
  have hunitle : ConfigLe (unitDemand t) w := by
    intro v
    by_cases hv : v = t
    · subst v; simpa [unitDemand] using Nat.succ_le_iff.mpr hpos
    · simp [unitDemand, hv]
  have hwunit := hminimal.2 _ hunitwin hunitle
  funext v
  exact Nat.le_antisymm (hwunit v) (hunitle v)

private theorem mass_lt_of_le_not_reverse (A B : Config V)
    (hle : ConfigLe A B) (hnot : ¬ ConfigLe B A) : mass A < mass B := by
  have hlt : ∃ v ∈ Finset.univ, A v < B v := by
    by_contra hn
    apply hnot
    intro v
    by_contra hv
    exact hn ⟨v, Finset.mem_univ v, by omega⟩
  obtain ⟨v, hv, hstrict⟩ := hlt
  exact Finset.sum_lt_sum (fun x _ => hle x) ⟨v, hv, hstrict⟩

private theorem existsMinimalDemandBelow_aux (G : SimpleGraph V) (t : V) :
    ∀ n, ∀ C : Config V, mass C = n → CanReachK G C t 1 →
      ∃ w, IsMinimalDemand G t w ∧ ConfigLe w C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hmass hwin
    by_cases hminimal : ∀ u, CanReachK G u t 1 → ConfigLe u C → ConfigLe C u
    · exact ⟨C, ⟨hwin, hminimal⟩, configLe_refl C⟩
    · push_neg at hminimal
      obtain ⟨u, hwinU, huC, hnotCU⟩ := hminimal
      have hdrop : mass u < n := by
        rw [← hmass]; exact mass_lt_of_le_not_reverse u C huC hnotCU
      obtain ⟨w, hwmin, hwU⟩ := ih (mass u) hdrop u rfl hwinU
      exact ⟨w, hwmin, configLe_trans hwU huC⟩

/-- Every single-pebble winning stock contains a componentwise-minimal winning substock. -/
theorem exists_minimal_demand_below (G : SimpleGraph V) (t : V)
    (C : Config V) (hwin : CanReachK G C t 1) :
    ∃ w, IsMinimalDemand G t w ∧ ConfigLe w C :=
  existsMinimalDemandBelow_aux G t (mass C) C rfl hwin

/-- A delivery schedule whose initial stock is a componentwise-minimal demand for `target`. -/
structure MinimalTargetSchedule (G : SimpleGraph V) where
  target : V
  initial : Config V
  finish : Config V
  trace : Steps G initial finish
  delivered : 1 ≤ finish target
  minimal : IsMinimalDemand G target initial

noncomputable def minimalScheduleOfToken (G : SimpleGraph V) (x : SourceToken G) :
    MinimalTargetSchedule G := by
  let w := Classical.choose (exists_minimal_demand_below G x.vertex x.cost x.delivered)
  have hw := Classical.choose_spec (exists_minimal_demand_below G x.vertex x.cost x.delivered)
  let D := Classical.choose hw.1.1
  have hD := Classical.choose_spec hw.1.1
  exact ⟨x.vertex, w, D, hD.1, hD.2, hw.1⟩

private theorem minimalScheduleOfToken_cost_le (G : SimpleGraph V) (x : SourceToken G) :
    ConfigLe (minimalScheduleOfToken G x).initial x.cost := by
  classical
  unfold minimalScheduleOfToken; dsimp only
  exact (Classical.choose_spec (exists_minimal_demand_below G x.vertex x.cost x.delivered)).2

noncomputable def minimalScheduleList (G : SimpleGraph V) (xs : List (SourceToken G)) :
    List (MinimalTargetSchedule G) := xs.map (minimalScheduleOfToken G)

private theorem minimalScheduleList_resource_le (G : SimpleGraph V)
    (xs : List (SourceToken G)) (s : V) :
    sumStocks ((minimalScheduleList G xs).map MinimalTargetSchedule.initial) s ≤
      listTokenCost G xs s := by
  induction xs with
  | nil => simp [minimalScheduleList, sumStocks, listTokenCost]
  | cons x rest ih =>
    change (minimalScheduleOfToken G x).initial s +
        sumStocks ((minimalScheduleList G rest).map MinimalTargetSchedule.initial) s ≤
      x.cost s + listTokenCost G rest s
    exact Nat.add_le_add (minimalScheduleOfToken_cost_le G x s) ih

private theorem sum_map_univ_eq_finset_sum (f : V → ℕ) :
    (Finset.univ.toList.map f).sum = ∑ v ∈ Finset.univ, f v := by
  rw [← List.sum_toFinset f (Finset.nodup_toList Finset.univ), Finset.toList_toFinset]

private theorem listTokenCost_flatten (G : SimpleGraph V)
    (rows : List (List (SourceToken G))) (s : V) :
    listTokenCost G rows.flatten s = (rows.map fun xs => listTokenCost G xs s).sum := by
  induction rows with
  | nil => simp [listTokenCost]
  | cons row rest ih =>
    simp only [List.flatten_cons, listTokenCost_append, List.map_cons, List.sum_cons, ih]

noncomputable def flattenTokenStock (G : SimpleGraph V) (T : TokenStock G) : List (SourceToken G) :=
  (Finset.univ.toList.map T).flatten

private theorem flattenTokenStock_cost (G : SimpleGraph V) (T : TokenStock G) (s : V) :
    listTokenCost G (flattenTokenStock G T) s = totalTokenCost G T s := by
  rw [flattenTokenStock, listTokenCost_flatten]
  simp [totalTokenCost, tokenCostAt]

private def toSupplied (G : SimpleGraph V) (w : MinimalTargetSchedule G) : TargetSchedule G :=
  ⟨w.target, w.initial, w.finish, w.trace, w.delivered⟩

private theorem minimalScheduleList_output (G : SimpleGraph V)
    (xs : List (SourceToken G)) (t : V) :
    targetCount G ((minimalScheduleList G xs).map (toSupplied G)) t =
      (xs.filter fun x => x.vertex = t).length := by
  induction xs with
  | nil => simp [minimalScheduleList, targetCount]
  | cons x rest ih =>
    have htarget : (minimalScheduleOfToken G x).target = x.vertex := rfl
    change (if t = (minimalScheduleOfToken G x).target then 1 else 0) +
        targetCount G ((minimalScheduleList G rest).map (toSupplied G)) t =
      ((x :: rest).filter (fun y => y.vertex = t)).length
    rw [htarget, ih]
    simp only [List.filter_cons]
    by_cases h : t = x.vertex
    · subst t; simp; exact Nat.add_comm _ _
    · simp [h, Ne.symm h]

private theorem filter_length_eq_of_all_at (G : SimpleGraph V)
    (xs : List (SourceToken G)) (v : V)
    (hat : ∀ x, x ∈ xs → x.vertex = v) (t : V) :
    (xs.filter fun x => x.vertex = t).length = if v = t then xs.length else 0 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx := hat x (List.Mem.head rest)
    have htail : ∀ y, y ∈ rest → y.vertex = v := fun y hy => hat y (List.Mem.tail x hy)
    by_cases hv : v = t
    · subst t; simp [hx, ih htail]
    · simp [hx, hv, ih htail]

private theorem filter_flatten_length {α : Type u} (rows : List (List α)) (p : α → Bool) :
    (rows.flatten.filter p).length = (rows.map fun xs => (xs.filter p).length).sum := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change ((row ++ rest.flatten).filter p).length =
      (row.filter p).length + (rest.map fun xs => (xs.filter p).length).sum
    rw [List.filter_append, List.length_append, ih]

private theorem flattenTokenStock_output (G : SimpleGraph V) (T : TokenStock G)
    (hloc : ∀ v x, x ∈ T v → x.vertex = v) (t : V) :
    ((flattenTokenStock G T).filter fun x => x.vertex = t).length = (T t).length := by
  rw [flattenTokenStock]
  calc
    ((List.flatten (Finset.univ.toList.map T)).filter fun x => x.vertex = t).length =
        ((Finset.univ.toList.map T).map (fun xs => (xs.filter fun x => x.vertex = t).length)).sum :=
      filter_flatten_length (Finset.univ.toList.map T) (fun x => x.vertex = t)
    _ = (Finset.univ.toList.map fun v => if v = t then (T v).length else 0).sum := by
          rw [List.map_map]
          apply congrArg List.sum
          exact List.map_congr_left fun v _ => filter_length_eq_of_all_at G (T v) v (hloc v) t
    _ = ∑ v ∈ Finset.univ, if v = t then (T v).length else 0 :=
          sum_map_univ_eq_finset_sum _
    _ = (T t).length := by simp

noncomputable def packingFromTokens (G : SimpleGraph V) (T : TokenStock G) :
    List (MinimalTargetSchedule G) := minimalScheduleList G (flattenTokenStock G T)

def scheduleResource (G : SimpleGraph V) (ws : List (MinimalTargetSchedule G)) : Config V :=
  sumStocks (ws.map MinimalTargetSchedule.initial)

def scheduleOutput (G : SimpleGraph V) (ws : List (MinimalTargetSchedule G)) : Config V :=
  targetCount G (ws.map fun w =>
    { target := w.target, initial := w.initial, finish := w.finish,
      trace := w.trace, delivered := w.delivered : TargetSchedule G })

/-- Integral packing of componentwise-minimal one-pebble demand witnesses fitting in `C`. -/
def HasMinimalDemandPacking (G : SimpleGraph V) (C requested : Config V) : Prop :=
  ∃ ws : List (MinimalTargetSchedule G),
    ConfigLe (scheduleResource G ws) C ∧ ConfigLe requested (scheduleOutput G ws)

private theorem packingFromTokens_output (G : SimpleGraph V) (T : TokenStock G)
    (hloc : ∀ v x, x ∈ T v → x.vertex = v) :
    scheduleOutput G (packingFromTokens G T) = tokenStockConfig G T := by
  funext t
  change targetCount G
      ((minimalScheduleList G (flattenTokenStock G T)).map (toSupplied G)) t =
    tokenStockConfig G T t
  rw [minimalScheduleList_output, flattenTokenStock_output G T hloc]
  rfl

/-- Necessity: any reached output vector yields a minimal-demand packing fitting inside `C`. -/
theorem multioutput_allocation_necessity (G : SimpleGraph V) (C requested : Config V)
    (hreach : ∃ D, Steps G C D ∧ ConfigLe requested D) :
    HasMinimalDemandPacking G C requested := by
  obtain ⟨D, hsteps, houtputs⟩ := hreach
  obtain ⟨Selected, hlength, hloc, _, hcost⟩ :=
    traceSelectsOutputTokens G C D requested hsteps houtputs
  refine ⟨packingFromTokens G Selected, ?_, ?_⟩
  · intro s
    have hlocal := minimalScheduleList_resource_le G (flattenTokenStock G Selected) s
    calc
      scheduleResource G (packingFromTokens G Selected) s ≤
          listTokenCost G (flattenTokenStock G Selected) s := by
            simpa [scheduleResource, packingFromTokens, minimalScheduleList] using hlocal
      _ = totalTokenCost G Selected s := flattenTokenStock_cost G Selected s
      _ ≤ C s := hcost s
  · have hout := packingFromTokens_output G Selected hloc
    intro v
    rw [hout]
    simpa [tokenStockConfig] using (hlength v).symm.le

/-- Sufficiency: any minimal-demand packing executes legally inside `C` while preserving reserve. -/
theorem allocation_sufficiency (G : SimpleGraph V) (C requested : Config V)
    (hpack : HasMinimalDemandPacking G C requested) :
    ∃ D, Steps G C D ∧ ConfigLe requested D := by
  obtain ⟨ws, hresources, houtputs⟩ := hpack
  let supplied : List (TargetSchedule G) := ws.map fun w =>
    { target := w.target, initial := w.initial, finish := w.finish,
      trace := w.trace, delivered := w.delivered }
  obtain ⟨E, he, hout⟩ := supplied_schedules_compose G supplied
  have hcover : ConfigLe (sumStocks (supplied.map TargetSchedule.initial)) C := by
    intro v
    have hmap : supplied.map TargetSchedule.initial = ws.map MinimalTargetSchedule.initial := by
      simp [supplied]
    rw [hmap]
    exact hresources v
  obtain ⟨D, hm, habove⟩ := steps_monotone G he hcover
  exact ⟨D, hm, configLe_trans houtputs (configLe_trans hout habove)⟩

/-- Exact multi-target reachability theorem: `C` reaches a configuration dominating `requested`
if and only if `requested` admits an integral packing of componentwise-minimal one-pebble demands
summing coordinatewise to at most `C`. -/
theorem multioutput_allocation_iff (G : SimpleGraph V) (C requested : Config V) :
    (∃ D, Steps G C D ∧ ConfigLe requested D) ↔
      HasMinimalDemandPacking G C requested :=
  ⟨multioutput_allocation_necessity G C requested, allocation_sufficiency G C requested⟩

/-- Token-level necessity spine behind the minimal-demand packing theorem. -/
theorem allocation_token_necessity (G : SimpleGraph V) (C requested : Config V)
    (hreach : ∃ D, Steps G C D ∧ ConfigLe requested D) :
    ∃ Selected : TokenStock G,
      (∀ v, (Selected v).length = requested v) ∧
      (∀ v x, x ∈ Selected v → x.vertex = v) ∧
      (∀ v x, x ∈ Selected v → CanReachK G x.cost v 1) ∧
      (∀ s, totalTokenCost G Selected s ≤ C s) := by
  obtain ⟨D, hsteps, houtputs⟩ := hreach
  exact traceSelectsOutputTokens G C D requested hsteps houtputs

/-- Zero demand is always satisfied by the empty packing. -/
theorem multioutput_zero_demand (G : SimpleGraph V) (C : Config V) :
    HasMinimalDemandPacking G C (fun _ => 0) :=
  ⟨[], fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

end PaperD2
