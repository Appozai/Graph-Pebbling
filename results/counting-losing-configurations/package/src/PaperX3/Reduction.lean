import PaperX3.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic

/-! Disjoint minimal-demand packing for edge-weighted pebbling and the
self-contained pigeonhole/prefix-sum modulo `q_i` proof of the uniform
simultaneous reduction cutoff `T_i = (Q - 1)(q_i - 1)`. -/

namespace PaperX3

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Sum of a list of configurations, computed pointwise. -/
def listConfigSum (L : List (Config V)) : Config V :=
  L.foldr configAdd 0

omit [Fintype V] [DecidableEq V] in
@[simp] theorem listConfigSum_nil : listConfigSum ([] : List (Config V)) = 0 := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem listConfigSum_cons (A : Config V) (L : List (Config V)) :
    listConfigSum (A :: L) = configAdd A (listConfigSum L) := rfl

omit [Fintype V] [DecidableEq V] in
theorem listConfigSum_append (L₁ L₂ : List (Config V)) :
    listConfigSum (L₁ ++ L₂) = configAdd (listConfigSum L₁) (listConfigSum L₂) := by
  induction L₁ with
  | nil => simp [zero_configAdd]
  | cons A rest ih => simp [ih, configAdd_assoc]

omit [Fintype V] [DecidableEq V] in
theorem listConfigSum_apply (L : List (Config V)) (v : V) :
    listConfigSum L v = (L.map fun C => C v).sum := by
  induction L with
  | nil => rfl
  | cons A rest ih => simp [configAdd, ih]

omit [Fintype V] [DecidableEq V] in
theorem listConfigSum_replicate (k : ℕ) (A : Config V) :
    listConfigSum (List.replicate k A) = fun v => k * A v := by
  funext v
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih, Nat.succ_mul]
    omega

/-- A source token residing at vertex `v`, decorated with an ancestral stock
that can deliver one pebble to `v`. -/
structure Token (W : WeightedGraph V) where
  loc : V
  src : Config V
  proof : CanReachK W src loc 1

/-- Total ancestral cost vector of a list of tokens. -/
def tokenListCost {W : WeightedGraph V} (ts : List (Token W)) : Config V :=
  listConfigSum (ts.map Token.src)

@[simp] theorem tokenListCost_nil {W : WeightedGraph V} :
    tokenListCost ([] : List (Token W)) = 0 := rfl

@[simp] theorem tokenListCost_cons {W : WeightedGraph V} (τ : Token W) (ts : List (Token W)) :
    tokenListCost (τ :: ts) = configAdd τ.src (tokenListCost ts) := rfl

theorem tokenListCost_append {W : WeightedGraph V} (ts₁ ts₂ : List (Token W)) :
    tokenListCost (ts₁ ++ ts₂) = configAdd (tokenListCost ts₁) (tokenListCost ts₂) := by
  simp [tokenListCost, listConfigSum_append]

/-- Executing a list of tokens that all reside at `u` delivers `ts.length`
pebbles to `u` from their combined ancestral stock. -/
theorem tokenList_delivers {W : WeightedGraph V} (u : V) :
    ∀ (ts : List (Token W)), (∀ τ ∈ ts, τ.loc = u) →
    CanReachK W (tokenListCost ts) u ts.length
  | [], _ => canReachK_zero W _ _
  | τ :: ts, hall => by
    have hτ : CanReachK W τ.src u 1 := by
      have hloc := hall τ (by simp)
      rw [← hloc]
      exact τ.proof
    have hrest : CanReachK W (tokenListCost ts) u ts.length :=
      tokenList_delivers u ts fun σ hσ => hall σ (by simp [hσ])
    have h := canReachK_add W hτ hrest
    simpa [Nat.add_comm] using h

/-- Merging a list of `W.a u v` tokens at `u` along edge `u -- v` produces a
single token at `v` whose ancestral stock is the exact sum. -/
def mergeTokens {W : WeightedGraph V} (u v : V) (hadj : W.G.Adj u v)
    (ts : List (Token W)) (hlen : ts.length = W.a u v)
    (hloc : ∀ τ ∈ ts, τ.loc = u) : Token W where
  loc := v
  src := tokenListCost ts
  proof := by
    have hdel : CanReachK W (tokenListCost ts) u (W.a u v) :=
      hlen ▸ tokenList_delivers u ts hloc
    obtain ⟨D, sD, hD⟩ := hdel
    have hs := PebblingStep.move u v D hadj hD
    refine ⟨stepUpdate (W.a u v) D u v, sD.trans (Steps.single hs), ?_⟩
    rw [stepUpdate_target _ _ (W.G.ne_of_adj hadj)]
    omega

/-- A token stock assigns a finite list of valid source tokens to each vertex. -/
structure TokenStock (W : WeightedGraph V) where
  bags : V → List (Token W)
  valid : ∀ v τ, τ ∈ bags v → τ.loc = v

/-- Projected configuration counting tokens at each vertex. -/
def TokenStock.proj {W : WeightedGraph V} (T : TokenStock W) : Config V :=
  fun v => (T.bags v).length

/-- Total ancestral cost vector across all vertices. -/
def TokenStock.cost {W : WeightedGraph V} (T : TokenStock W) : Config V :=
  fun s => ∑ v : V, tokenListCost (T.bags v) s

/-- Initial trivial token stock for configuration `C`. -/
def initTokenStock (W : WeightedGraph V) (C : Config V) : TokenStock W where
  bags v := List.replicate (C v) ⟨v, unitConfig v, canReachK_of_stock W _ _ (by simp)⟩
  valid v τ hτ := by
    rw [List.mem_replicate] at hτ
    exact hτ.2 ▸ rfl

theorem initTokenStock_proj (W : WeightedGraph V) (C : Config V) :
    (initTokenStock W C).proj = C := by
  funext v; simp [TokenStock.proj, initTokenStock]

theorem initTokenStock_cost (W : WeightedGraph V) (C : Config V) :
    (initTokenStock W C).cost = C := by
  funext s
  simp only [TokenStock.cost, initTokenStock, tokenListCost, List.map_replicate,
    listConfigSum_replicate]
  have hterm : ∀ v : V, C v * unitConfig v s = if v = s then C s else 0 := by
    intro v
    by_cases hvs : v = s
    · subst hvs; simp
    · simp [unitConfig_ne (Ne.symm hvs), hvs]
  simp [hterm]

/-- One legal move updates a token stock while preserving exact ancestral cost. -/
theorem pebblingStep_tokenStock {W : WeightedGraph V} (T : TokenStock W)
    {C' : Config V} (step : PebblingStep W T.proj C') :
    ∃ T' : TokenStock W, T'.proj = C' ∧ T'.cost = T.cost := by
  cases step with
  | move u v _ hadj stock =>
    have hneq : u ≠ v := W.G.ne_of_adj hadj
    let taken := (T.bags u).take (W.a u v)
    let rem := (T.bags u).drop (W.a u v)
    have hsplit : taken ++ rem = T.bags u := List.take_append_drop _ _
    have hlen : taken.length = W.a u v := List.length_take_of_le stock
    have hloc : ∀ τ ∈ taken, τ.loc = u := fun τ hτ =>
      T.valid u τ (hsplit ▸ List.mem_append_left rem hτ)
    let merged := mergeTokens u v hadj taken hlen hloc
    let newBags : V → List (Token W) := fun w =>
      if w = u then rem else if w = v then merged :: T.bags v else T.bags w
    refine ⟨⟨newBags, ?_⟩, ?_, ?_⟩
    · intro w τ hτ
      dsimp only [newBags] at hτ
      split_ifs at hτ with hwu hwv
      · subst hwu; exact T.valid w τ (hsplit ▸ List.mem_append_right taken hτ)
      · subst hwv
        rcases List.mem_cons.mp hτ with rfl | hmem
        · rfl
        · exact T.valid w τ hmem
      · exact T.valid w τ hτ
    · funext w
      dsimp only [TokenStock.proj, newBags]
      by_cases hwu : w = u
      · subst hwu
        simp only [if_true, stepUpdate_source, rem, List.length_drop, TokenStock.proj]
      · by_cases hwv : w = v
        · subst hwv
          simp only [if_neg hneq.symm, if_true, stepUpdate_target _ _ hneq, List.length_cons,
            TokenStock.proj]
        · simp only [if_neg hwu, if_neg hwv, stepUpdate_other _ _ hwu hwv, TokenStock.proj]
    · funext s
      dsimp only [TokenStock.cost, newBags]
      have hpart : ∀ f : V → ℕ, ∑ w : V, f w =
          f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
        intro f
        have hu : u ∈ Finset.univ := Finset.mem_univ u
        have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hneq.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ f hu, ← Finset.add_sum_erase _ f hv, Nat.add_assoc]
      rw [hpart, hpart]
      have hrest : ∑ w ∈ (Finset.univ.erase u).erase v,
            tokenListCost (if w = u then rem else if w = v then merged :: T.bags v else T.bags w) s =
          ∑ w ∈ (Finset.univ.erase u).erase v, tokenListCost (T.bags w) s := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hnv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hnu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        simp [hnu, hnv]
      rw [hrest]
      simp only [if_true, if_neg hneq.symm, tokenListCost_cons, configAdd_apply]
      have hcost_u : tokenListCost (T.bags u) s = tokenListCost taken s + tokenListCost rem s := by
        rw [← hsplit, tokenListCost_append, configAdd_apply]
      change tokenListCost rem s + (tokenListCost taken s + tokenListCost (T.bags v) s) + _ =
        tokenListCost (T.bags u) s + tokenListCost (T.bags v) s + _
      rw [hcost_u]
      omega

/-- Exact ancestral conservation along any finite legal move sequence. -/
theorem traceTokenAncestry {W : WeightedGraph V} {C D : Config V}
    (steps : Steps W C D) :
    ∃ T : TokenStock W, T.proj = D ∧ T.cost = C := by
  have aux : ∀ {A B : Config V}, Steps W A B →
      ∀ T : TokenStock W, T.proj = A →
      ∃ T' : TokenStock W, T'.proj = B ∧ T'.cost = T.cost := by
    intro A B hs
    induction hs with
    | refl => intro T hT; exact ⟨T, hT, rfl⟩
    | step h _ ih =>
      intro T hT
      subst hT
      obtain ⟨T₁, h1, hc1⟩ := pebblingStep_tokenStock T h
      obtain ⟨T₂, h2, hc2⟩ := ih T₁ h1
      exact ⟨T₂, h2, hc2.trans hc1⟩
  obtain ⟨T, hproj, hcost⟩ := aux steps (initTokenStock W C) (initTokenStock_proj W C)
  exact ⟨T, hproj, hcost.trans (initTokenStock_cost W C)⟩

/-- Componentwise-minimal one-pebble demand for target `t`. -/
def IsMinDemand (W : WeightedGraph V) (t : V) (w : Config V) : Prop :=
  CanReachK W w t 1 ∧ ∀ u : Config V, CanReachK W u t 1 → ConfigLe u w → ConfigLe w u

theorem exists_minDemand_below {W : WeightedGraph V} {t : V} {C : Config V}
    (h : CanReachK W C t 1) : ∃ w : Config V, IsMinDemand W t w ∧ ConfigLe w C := by
  have aux : ∀ m : ℕ, ∀ A : Config V, mass A = m → CanReachK W A t 1 →
      ∃ w : Config V, IsMinDemand W t w ∧ ConfigLe w A := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro A hm hA
      by_cases hmin : ∀ u : Config V, CanReachK W u t 1 → ConfigLe u A → ConfigLe A u
      · exact ⟨A, ⟨hA, hmin⟩, configLe_refl A⟩
      · push Not at hmin
        obtain ⟨u, hu, hle, hng⟩ := hmin
        have hlt : mass u < m := hm ▸ mass_lt_of_configLe_not_ge hle hng
        obtain ⟨w, hw, hwu⟩ := ih (mass u) hlt u rfl hu
        exact ⟨w, hw, configLe_trans hwu hle⟩
  exact aux (mass C) C rfl h

/-- Pure demand `q_v · e_v` is minimal for target `t`. -/
theorem pureConfig_isMinDemand (W : WeightedGraph V) (t v : V) :
    IsMinDemand W t (pureConfig v (purePrice W t v)) := by
  refine ⟨pureConfig_delivers_one W t v, ?_⟩
  intro u hu hle
  have hpot := canReachK_potential_le W t hu
  simp only [Nat.one_mul] at hpot
  have hsum : potential W t u = u v * potWeight W t v := by
    unfold potential
    rw [Finset.sum_eq_single v]
    · intro w _ hnv
      have h0 : u w = 0 := Nat.le_zero.mp (by simpa [pureConfig_ne _ hnv] using hle w)
      simp [h0]
    · simp
  rw [hsum, ← purePrice_mul_potWeight W t v] at hpot
  have huv : purePrice W t v ≤ u v := Nat.le_of_mul_le_mul_right hpot (potWeight_pos W t v)
  intro w
  by_cases hwv : w = v
  · subst hwv; simpa using huv
  · simp [pureConfig_ne _ hwv]

/-- Dichotomy for minimal one-pebble demands: either `w = q_v · e_v` for some `v`
(pure demand) or `w v < q_v` for every vertex `v` (mixed demand). -/
def IsMixedDemand (W : WeightedGraph V) (t : V) (w : Config V) : Prop :=
  IsMinDemand W t w ∧ ∀ v : V, w v < purePrice W t v

theorem minDemand_pure_or_mixed (W : WeightedGraph V) (t : V) {w : Config V}
    (hw : IsMinDemand W t w) :
    (∃ v : V, w = pureConfig v (purePrice W t v)) ∨ IsMixedDemand W t w := by
  by_cases hall : ∀ v : V, w v < purePrice W t v
  · exact Or.inr ⟨hw, hall⟩
  · push Not at hall
    obtain ⟨v, hv⟩ := hall
    have hle : ConfigLe (pureConfig v (purePrice W t v)) w := by
      intro x
      by_cases hxv : x = v
      · subst hxv; simpa using hv
      · simp [pureConfig_ne _ hxv]
    have hge : ConfigLe w (pureConfig v (purePrice W t v)) :=
      hw.2 _ (pureConfig_delivers_one W t v) hle
    exact Or.inl ⟨v, configLe_antisymm hge hle⟩

theorem mixedDemand_target_zero (W : WeightedGraph V) (t : V) {w : Config V}
    (hm : IsMixedDemand W t w) : w t = 0 := by
  have := hm.2 t
  rw [purePrice_self] at this
  omega

/-- Exact single-target multi-output minimal-demand packing equivalence. -/
theorem canReachK_iff_packing (W : WeightedGraph V) (t : V) (C : Config V) (k : ℕ) :
    CanReachK W C t k ↔
    ∃ ws : List (Config V),
      ws.length = k ∧
      (∀ w ∈ ws, IsMinDemand W t w) ∧
      ConfigLe (listConfigSum ws) C := by
  constructor
  · intro ⟨D, sD, hk⟩
    obtain ⟨T, hproj, hcost⟩ := traceTokenAncestry sD
    have hlen : k ≤ (T.bags t).length := hk.trans_eq (by rw [← hproj]; rfl)
    let picked := (T.bags t).take k
    have hpick_len : picked.length = k := List.length_take_of_le hlen
    have hpick_sub : ConfigLe (tokenListCost picked) C := by
      intro s
      have h1 : tokenListCost picked s ≤ tokenListCost (T.bags t) s := by
        have hsp : picked ++ (T.bags t).drop k = T.bags t := List.take_append_drop k (T.bags t)
        rw [← hsp, tokenListCost_append, configAdd_apply]
        exact Nat.le_add_right _ _
      have h2 : tokenListCost (T.bags t) s ≤ T.cost s :=
        Finset.single_le_sum (f := fun v => tokenListCost (T.bags v) s)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      rw [hcost] at h2
      exact Nat.le_trans h1 h2
    have hreplace : ∀ ts : List (Token W), (∀ τ ∈ ts, τ.loc = t) →
        ∃ ws : List (Config V),
          ws.length = ts.length ∧
          (∀ w ∈ ws, IsMinDemand W t w) ∧
          ConfigLe (listConfigSum ws) (tokenListCost ts) := by
      intro ts
      induction ts with
      | nil => intro _; exact ⟨[], rfl, fun _ h => by simp at h, configLe_refl 0⟩
      | cons τ rest ih =>
        intro hall
        have hτ : CanReachK W τ.src t 1 := by
          have := hall τ (by simp); rw [← this]; exact τ.proof
        obtain ⟨w, hw, hle_w⟩ := exists_minDemand_below hτ
        obtain ⟨ws, hws_len, hws_min, hws_le⟩ := ih (fun σ hσ => hall σ (by simp [hσ]))
        refine ⟨w :: ws, by simp [hws_len], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hw
          · exact hws_min x hx'
        · intro s
          simp only [listConfigSum_cons, tokenListCost_cons, configAdd_apply]
          exact Nat.add_le_add (hle_w s) (hws_le s)
    obtain ⟨ws, hws_len, hws_min, hws_le⟩ := hreplace picked fun τ hτ =>
      T.valid t τ (List.mem_of_mem_take hτ)
    exact ⟨ws, hws_len.trans hpick_len, hws_min, configLe_trans hws_le hpick_sub⟩
  · rintro ⟨ws, hlen, hmin, hle⟩
    have hsum_reach : ∀ ls : List (Config V), (∀ w ∈ ls, CanReachK W w t 1) →
        CanReachK W (listConfigSum ls) t ls.length := by
      intro ls
      induction ls with
      | nil => intro _; exact canReachK_zero W _ _
      | cons w rest ih =>
        intro hall
        have h := canReachK_add W (hall w (by simp)) (ih fun x hx => hall x (by simp [hx]))
        simpa [Nat.add_comm] using h
    have h := hsum_reach ws fun w hw => (hmin w hw).1
    rw [hlen] at h
    exact canReachK_monotone W h hle

/-- A packing of at least `k` minimal demands separated into pure counts and
mixed demands. -/
structure SplitPacking (W : WeightedGraph V) (t : V) where
  pureCount : V → ℕ
  mixed : List (Config V)
  mixed_valid : ∀ w ∈ mixed, IsMixedDemand W t w

/-- Total number of delivered pebbles in a split packing. -/
def SplitPacking.outputs {W : WeightedGraph V} {t : V} (P : SplitPacking W t) : ℕ :=
  (∑ v : V, P.pureCount v) + P.mixed.length

/-- Total stock consumed by a split packing. -/
noncomputable def SplitPacking.stock {W : WeightedGraph V} {t : V} (P : SplitPacking W t) : Config V :=
  fun v => P.pureCount v * purePrice W t v + listConfigSum P.mixed v

theorem splitPacking_delivers {W : WeightedGraph V} {t : V} (P : SplitPacking W t) :
    CanReachK W P.stock t P.outputs := by
  have hpure : ∀ s : Finset V,
      CanReachK W (fun v => if v ∈ s then P.pureCount v * purePrice W t v else 0) t
        (∑ v ∈ s, P.pureCount v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp; exact canReachK_zero W _ _
    | insert a s ha ih =>
      have hsplit : (fun v => if v ∈ insert a s then P.pureCount v * purePrice W t v else 0) =
          configAdd (pureConfig a (P.pureCount a * purePrice W t a))
            (fun v => if v ∈ s then P.pureCount v * purePrice W t v else 0) := by
        funext v
        by_cases hva : v = a
        · subst hva; simp [ha]
        · simp [hva, pureConfig_ne _ hva]
      rw [Finset.sum_insert ha, hsplit]
      exact canReachK_add W (pureConfig_delivers_k W t a (P.pureCount a)) ih
  have hpure_all : CanReachK W (fun v => P.pureCount v * purePrice W t v) t
      (∑ v : V, P.pureCount v) := by
    simpa using hpure Finset.univ
  have hmix : ∀ ls : List (Config V), (∀ w ∈ ls, IsMixedDemand W t w) →
      CanReachK W (listConfigSum ls) t ls.length := by
    intro ls
    induction ls with
    | nil => intro _; exact canReachK_zero W _ _
    | cons w rest ih =>
      intro hall
      have h := canReachK_add W (hall w (by simp)).1.1 (ih fun x hx => hall x (by simp [hx]))
      simpa [Nat.add_comm] using h
  exact canReachK_add W hpure_all (hmix P.mixed P.mixed_valid)

/-- Convert any list of minimal demands into a `SplitPacking` with exact same
outputs and stock. -/
theorem packing_to_split (W : WeightedGraph V) (t : V) :
    ∀ ws : List (Config V), (∀ w ∈ ws, IsMinDemand W t w) →
    ∃ P : SplitPacking W t, P.outputs = ws.length ∧ P.stock = listConfigSum ws
  | [], _ => ⟨⟨0, [], fun _ h => by simp at h⟩, by simp [SplitPacking.outputs],
      by funext v; simp [SplitPacking.stock]⟩
  | w :: rest, hall => by
    obtain ⟨P, hout, hstk⟩ := packing_to_split W t rest fun x hx => hall x (by simp [hx])
    rcases minDemand_pure_or_mixed W t (hall w (by simp)) with ⟨v, rfl⟩ | hmix
    · let pc : V → ℕ := fun x => if x = v then P.pureCount v + 1 else P.pureCount x
      refine ⟨⟨pc, P.mixed, P.mixed_valid⟩, ?_, ?_⟩
      · have hsum : ∑ x : V, pc x = (∑ x : V, P.pureCount x) + 1 := by
          have hv : v ∈ Finset.univ := Finset.mem_univ v
          rw [← Finset.add_sum_erase _ pc hv, ← Finset.add_sum_erase _ P.pureCount hv]
          have hrest : ∑ x ∈ Finset.univ.erase v, pc x =
              ∑ x ∈ Finset.univ.erase v, P.pureCount x :=
            Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
          rw [hrest]; simp only [pc, if_true]; omega
        simp only [SplitPacking.outputs, hsum, List.length_cons] at hout ⊢
        omega
      · funext x
        have hx := congrFun hstk x
        simp only [SplitPacking.stock, listConfigSum_cons, configAdd_apply] at hx ⊢
        by_cases hxv : x = v
        · subst hxv
          simp only [pc, if_true, pureConfig_self]
          rw [Nat.add_mul, Nat.one_mul]; omega
        · simp only [pc, if_neg hxv, pureConfig_ne _ hxv]
          omega
    · refine ⟨⟨P.pureCount, w :: P.mixed, ?_⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hmix
        · exact P.mixed_valid x hx'
      · simp only [SplitPacking.outputs, List.length_cons] at hout ⊢; omega
      · funext x
        have hx := congrFun hstk x
        simp only [SplitPacking.stock, listConfigSum_cons, configAdd_apply] at hx ⊢
        omega

/-- Pigeonhole block reduction: if a list of mixed demands has length at least
`Q = ∏_i q_i`, then some nonempty contiguous block has total stock divisible
by `q_i` in every coordinate `i`, and replacing it with pure demands preserves
total outputs and stock while strictly reducing the number of mixed demands. -/
theorem mixed_pigeonhole_reduce (W : WeightedGraph V) (t : V)
    (ms : List (Config V)) (hvalid : ∀ w ∈ ms, IsMixedDemand W t w)
    (hlen : priceProd W t ≤ ms.length) :
    ∃ (pureAdd : V → ℕ) (ms' : List (Config V)),
      (∀ w ∈ ms', IsMixedDemand W t w) ∧
      ms'.length < ms.length ∧
      ms.length ≤ (∑ v : V, pureAdd v) + ms'.length ∧
      ∀ v : V, pureAdd v * purePrice W t v + listConfigSum ms' v ≤ listConfigSum ms v := by
  let Q := priceProd W t
  let pref : Fin (Q + 1) → ∀ v : V, Fin (purePrice W t v) := fun idx v =>
    ⟨listConfigSum (ms.take idx.val) v % purePrice W t v,
      Nat.mod_lt _ (purePrice_pos W t v)⟩
  have hcard : Fintype.card (∀ v : V, Fin (purePrice W t v)) < Fintype.card (Fin (Q + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin]
    change priceProd W t < priceProd W t + 1
    omega
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  have ⟨j, l, hjl, hlQ, hmod⟩ : ∃ j l : ℕ, j < l ∧ l ≤ ms.length ∧
      ∀ v : V, listConfigSum (ms.take j) v % purePrice W t v =
        listConfigSum (ms.take l) v % purePrice W t v := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i₁.val, i₂.val, hlt, Nat.le_trans (Nat.le_of_lt_succ i₂.isLt) hlen,
        fun v => congrArg Fin.val (congrFun heq v)⟩
    · exact ⟨i₂.val, i₁.val, hgt, Nat.le_trans (Nat.le_of_lt_succ i₁.isLt) hlen,
        fun v => congrArg Fin.val (congrFun heq.symm v)⟩
  let left := ms.take j
  let block := (ms.drop j).take (l - j)
  let right := ms.drop l
  have hdecomp : left ++ block ++ right = ms := by
    have h1 : (ms.drop j).take (l - j) ++ (ms.drop j).drop (l - j) = ms.drop j :=
      List.take_append_drop _ _
    have h2 : (ms.drop j).drop (l - j) = ms.drop l := by
      rw [List.drop_drop, Nat.add_sub_cancel' (Nat.le_of_lt hjl)]
    rw [List.append_assoc, show block ++ right = ms.drop j by simpa [block, right, h2] using h1]
    exact List.take_append_drop j ms
  have htake_l : left ++ block = ms.take l := by
    have h1 := List.take_append_drop j (ms.take l)
    have h2 : (ms.take l).take j = ms.take j := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjl)]
    have h3 : (ms.take l).drop j = (ms.drop j).take (l - j) := by
      rw [List.drop_take]
    rw [h2, h3] at h1
    exact h1
  have hblock_len : block.length = l - j := by
    simp only [block, List.length_take, List.length_drop]
    omega
  have hblock_pos : 0 < block.length := by rw [hblock_len]; omega
  let A := listConfigSum block
  have hdvd : ∀ v : V, purePrice W t v ∣ A v := by
    intro v
    have hsum : listConfigSum (ms.take l) v = listConfigSum (ms.take j) v + A v := by
      rw [← htake_l, listConfigSum_append, configAdd_apply]
    have hm := hmod v
    rw [hsum] at hm
    refine Nat.dvd_of_mod_eq_zero ?_
    set q := purePrice W t v
    set x := listConfigSum (ms.take j) v
    set y := A v
    have hq : 0 < q := purePrice_pos W t v
    have h1 : (x + y) % q = (x % q + y % q) % q := Nat.add_mod x y q
    rw [h1] at hm
    have hx : x % q < q := Nat.mod_lt x hq
    have hy : y % q < q := Nat.mod_lt y hq
    by_cases hlt : x % q + y % q < q
    · rw [Nat.mod_eq_of_lt hlt] at hm; omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt),
          Nat.mod_eq_of_lt (by omega : x % q + y % q - q < q)] at hm
      omega
  let pureAdd : V → ℕ := fun v => A v / purePrice W t v
  have hpure_eq : ∀ v : V, pureAdd v * purePrice W t v = A v :=
    fun v => Nat.div_mul_cancel (hdvd v)
  have hblock_reach : CanReachK W A t block.length := by
    have hreach_list : ∀ ls : List (Config V), (∀ w ∈ ls, CanReachK W w t 1) →
        CanReachK W (listConfigSum ls) t ls.length := by
      intro ls
      induction ls with
      | nil => intro _; exact canReachK_zero W _ _
      | cons w rest ih =>
        intro hall
        have h := canReachK_add W (hall w (by simp)) (ih fun x hx => hall x (by simp [hx]))
        simpa [Nat.add_comm] using h
    refine hreach_list block fun w hw => ?_
    have hmem : w ∈ ms := hdecomp ▸ List.mem_append_left right (List.mem_append_right left hw)
    exact (hvalid w hmem).1.1
  have hpot_block : block.length * priceProd W t ≤ (∑ v : V, pureAdd v) * priceProd W t := by
    have h1 := canReachK_potential_le W t hblock_reach
    have h2 : potential W t A = (∑ v : V, pureAdd v) * priceProd W t := by
      unfold potential
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hpure_eq v, Nat.mul_assoc, purePrice_mul_potWeight]
    exact h2 ▸ h1
  have hgain : block.length ≤ ∑ v : V, pureAdd v :=
    Nat.le_of_mul_le_mul_right hpot_block (priceProd_pos W t)
  let ms' := left ++ right
  refine ⟨pureAdd, ms', ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hmem : w ∈ ms := by
      rw [← hdecomp]
      rcases List.mem_append.mp hw with hl | hr
      · exact List.mem_append_left right (List.mem_append_left block hl)
      · exact List.mem_append_right _ hr
    exact hvalid w hmem
  · have hlen_eq : ms.length = left.length + block.length + right.length := by
      rw [← hdecomp, List.length_append, List.length_append]
    simp only [ms', List.length_append]
    omega
  · have hlen_eq : ms.length = left.length + block.length + right.length := by
      rw [← hdecomp, List.length_append, List.length_append]
    simp only [ms', List.length_append]
    omega
  · intro v
    have hsum_eq : listConfigSum ms v =
        listConfigSum left v + A v + listConfigSum right v := by
      rw [← hdecomp, listConfigSum_append, listConfigSum_append]
      simp [A, configAdd]
    have hsum_ms' : listConfigSum ms' v = listConfigSum left v + listConfigSum right v := by
      simp [ms', listConfigSum_append, configAdd]
    rw [hpure_eq v, hsum_ms', hsum_eq]
    omega

/-- Every reachable output count `k` admits a `SplitPacking` with strictly
fewer than `Q = ∏_i q_i` mixed demands. -/
theorem exists_short_splitPacking (W : WeightedGraph V) (t : V) {C : Config V} {k : ℕ}
    (h : CanReachK W C t k) :
    ∃ P : SplitPacking W t,
      P.mixed.length < priceProd W t ∧
      k ≤ P.outputs ∧
      ConfigLe P.stock C := by
  have reduce : ∀ m : ℕ, ∀ P : SplitPacking W t, P.mixed.length = m →
      ∃ P' : SplitPacking W t,
        P'.mixed.length < priceProd W t ∧
        P.outputs ≤ P'.outputs ∧
        ConfigLe P'.stock P.stock := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro P hm
      by_cases hlt : P.mixed.length < priceProd W t
      · exact ⟨P, hlt, Nat.le_refl _, configLe_refl _⟩
      · push Not at hlt
        obtain ⟨pureAdd, ms', hvalid', hlen', hgain, hstk'⟩ :=
          mixed_pigeonhole_reduce W t P.mixed P.mixed_valid hlt
        let P₁ : SplitPacking W t := ⟨fun v => P.pureCount v + pureAdd v, ms', hvalid'⟩
        have hlt_m : P₁.mixed.length < m := hm ▸ hlen'
        obtain ⟨P', hlt', hout', hstk''⟩ := ih P₁.mixed.length hlt_m P₁ rfl
        have hout1 : P.outputs ≤ P₁.outputs := by
          simp only [SplitPacking.outputs, P₁, Finset.sum_add_distrib]
          omega
        have hstk1 : ConfigLe P₁.stock P.stock := by
          intro v
          simp only [SplitPacking.stock, P₁, Nat.add_mul]
          have := hstk' v
          omega
        exact ⟨P', hlt', Nat.le_trans hout1 hout', configLe_trans hstk'' hstk1⟩
  obtain ⟨ws, hlen, hmin, hle⟩ := (canReachK_iff_packing W t C k).mp h
  obtain ⟨P₀, hout₀, hstk₀⟩ := packing_to_split W t ws hmin
  obtain ⟨P', hlt', hout', hstk'⟩ := reduce P₀.mixed.length P₀ rfl
  exact ⟨P', hlt', by omega, configLe_trans hstk' (hstk₀.symm ▸ hle)⟩

/-- Uniform elementary simultaneous reduction cutoff `T_i = (Q - 1)(q_i - 1)`. -/
noncomputable def elemCutoff (W : WeightedGraph V) (t : V) (v : V) : ℕ :=
  (priceProd W t - 1) * (purePrice W t v - 1)

theorem elemCutoff_target (W : WeightedGraph V) (t : V) :
    elemCutoff W t t = 0 := by
  simp [elemCutoff, purePrice_self]

/-- **Valid simultaneous coordinate cutoffs:** `T t = 0` and for every stock `C`
and vertex `v`, `C v ≥ T v` implies `h(C + q_v e_v) = h(C) + 1`. -/
def ValidCutoffs (W : WeightedGraph V) (t : V) (T : V → ℕ) : Prop :=
  T t = 0 ∧ ∀ (C : Config V) (v : V), T v ≤ C v →
    harvest W t (configAdd C (pureConfig v (purePrice W t v))) = harvest W t C + 1

/-- Theorem 3: `T_i = (Q - 1)(q_i - 1)` is a valid simultaneous reduction
cutoff on every finite connected edge-weighted (or ordinary) pebbling graph. -/
theorem elemCutoff_valid (W : WeightedGraph V) (t : V) :
    ValidCutoffs W t (elemCutoff W t) := by
  refine ⟨elemCutoff_target W t, ?_⟩
  intro C v hCv
  apply Nat.le_antisymm _ (by simpa using harvest_add_pure_ge W t C v 1)
  let k := harvest W t (configAdd C (pureConfig v (purePrice W t v)))
  obtain ⟨P, hshort, hk_le, hstk⟩ :=
    exists_short_splitPacking W t (harvest_canReachK W t (configAdd C (pureConfig v (purePrice W t v))))
  have hmix_bound : ∀ ls : List (Config V), (∀ w ∈ ls, IsMixedDemand W t w) →
      listConfigSum ls v ≤ ls.length * (purePrice W t v - 1) := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons w rest ih =>
      intro hall
      have hw := (hall w (by simp)).2 v
      have hr := ih fun x hx => hall x (by simp [hx])
      simp only [listConfigSum_cons, configAdd_apply, List.length_cons, Nat.succ_mul]
      omega
  have hmix_le_T : listConfigSum P.mixed v ≤ elemCutoff W t v := by
    have h1 := hmix_bound P.mixed P.mixed_valid
    have h2 : P.mixed.length ≤ priceProd W t - 1 := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
  by_cases hp : P.pureCount v = 0
  · -- No pure `v`-demand: the entire packing already fits inside `C`, contradicting `h(C)+1 ≤ k`.
    have hfit : ConfigLe P.stock C := by
      intro w
      by_cases hwv : w = v
      · subst hwv
        simp only [SplitPacking.stock, hp, Nat.zero_mul, Nat.zero_add]
        exact Nat.le_trans hmix_le_T hCv
      · have := hstk w
        simp only [configAdd_apply, pureConfig_ne _ hwv, Nat.add_zero] at this
        exact this
    have hk_C : k ≤ harvest W t C := by
      rw [le_harvest_iff]
      exact canReachK_mono_k W (canReachK_monotone W (splitPacking_delivers P) hfit) hk_le
    have hlow := harvest_add_pure_ge W t C v 1
    simp only [Nat.one_mul] at hlow
    omega
  · -- Remove one pure `v`-demand; the rest fits inside `C`.
    let pc' : V → ℕ := fun w => if w = v then P.pureCount v - 1 else P.pureCount w
    let P' : SplitPacking W t := ⟨pc', P.mixed, P.mixed_valid⟩
    have hfit : ConfigLe P'.stock C := by
      intro w
      have hw := hstk w
      dsimp only [SplitPacking.stock, P', pc', configAdd_apply] at hw ⊢
      by_cases hwv : w = v
      · subst hwv
        simp only [ite_true, pureConfig_self] at hw ⊢
        have hpos : 1 ≤ P.pureCount w := Nat.pos_of_ne_zero hp
        have hsub : (P.pureCount w - 1) * purePrice W t w + purePrice W t w =
            P.pureCount w * purePrice W t w := by
          rw [show P.pureCount w * purePrice W t w =
              ((P.pureCount w - 1) + 1) * purePrice W t w by congr 1; omega,
              Nat.add_mul, Nat.one_mul]
        omega
      · simp only [ite_eq_right hwv, pureConfig_ne _ hwv, Nat.add_zero] at hw ⊢
        exact hw
    have hout' : P'.outputs + 1 = P.outputs := by
      have hsum : (∑ w : V, pc' w) + 1 = ∑ w : V, P.pureCount w := by
        have hv : v ∈ Finset.univ := Finset.mem_univ v
        rw [← Finset.add_sum_erase _ pc' hv, ← Finset.add_sum_erase _ P.pureCount hv]
        have hrest : ∑ w ∈ Finset.univ.erase v, pc' w =
            ∑ w ∈ Finset.univ.erase v, P.pureCount w :=
          Finset.sum_congr rfl fun w hw => by
            dsimp only [pc']; simp [(Finset.mem_erase.mp hw).1]
        rw [hrest]; simp only [pc', ite_true]
        have hpos : 1 ≤ P.pureCount v := Nat.pos_of_ne_zero hp
        omega
      change (∑ w : V, pc' w) + P.mixed.length + 1 = (∑ w : V, P.pureCount w) + P.mixed.length
      omega
    have hk_C : k - 1 ≤ harvest W t C := by
      rw [le_harvest_iff]
      exact canReachK_mono_k W (canReachK_monotone W (splitPacking_delivers P') hfit) (by omega)
    omega

/-- Iterated simultaneous translation from any valid cutoffs. -/
theorem validCutoffs_add_pure (W : WeightedGraph V) (t : V) {T : V → ℕ}
    (hT : ValidCutoffs W t T) (C : Config V) (v : V) (k : ℕ) (hCv : T v ≤ C v) :
    harvest W t (configAdd C (pureConfig v (k * purePrice W t v))) = harvest W t C + k := by
  induction k with
  | zero => simp [configAdd_zero]
  | succ k ih =>
    have heq : configAdd C (pureConfig v ((k + 1) * purePrice W t v)) =
        configAdd (configAdd C (pureConfig v (k * purePrice W t v)))
          (pureConfig v (purePrice W t v)) := by
      rw [configAdd_assoc, pureConfig_add]; congr 2; ring
    rw [heq, hT.2 _ v (by simp only [configAdd_apply]; omega), ih]
    omega

/-- Adding any linear combination of pure multiples on coordinates already above
`T` increases harvest by exactly the sum of multiplicities. -/
theorem validCutoffs_add_sum (W : WeightedGraph V) (t : V) {T : V → ℕ}
    (hT : ValidCutoffs W t T) (C : Config V) (k : V → ℕ)
    (hsup : ∀ v : V, 0 < k v → T v ≤ C v) :
    harvest W t (fun v => C v + k v * purePrice W t v) =
    harvest W t C + ∑ v : V, k v := by
  have aux : ∀ s : Finset V,
      harvest W t (fun v => C v + if v ∈ s then k v * purePrice W t v else 0) =
      harvest W t C + ∑ v ∈ s, k v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      by_cases hka : k a = 0
      · have heq : (fun v => C v + if v ∈ insert a s then k v * purePrice W t v else 0) =
            (fun v => C v + if v ∈ s then k v * purePrice W t v else 0) := by
          funext v
          by_cases hva : v = a
          · subst hva; simp [ha, hka]
          · simp [hva]
        rw [heq, Finset.sum_insert ha, hka, Nat.zero_add, ih]
      · have hpos : 0 < k a := Nat.pos_of_ne_zero hka
        have hsplit : (fun v => C v + if v ∈ insert a s then k v * purePrice W t v else 0) =
            configAdd (fun v => C v + if v ∈ s then k v * purePrice W t v else 0)
              (pureConfig a (k a * purePrice W t a)) := by
          funext v
          by_cases hva : v = a
          · subst hva; simp [ha]
          · simp [hva, pureConfig_ne _ hva]
        rw [hsplit, Finset.sum_insert ha]
        rw [validCutoffs_add_pure W t hT _ a (k a) (Nat.le_trans (hsup a hpos) (Nat.le_add_right _ _)), ih]
        omega
  simpa using aux Finset.univ

end PaperX3
