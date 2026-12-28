import SevenSwitch

/-! **Exact Prism Bi-Flow Theorem, Slack-Bonus Decomposition, and Higher-Abstraction Void Lifting.**

    Core results (ALL valid on every finite graph `G` with no connectivity or distance assumption):
    1. `biFlow_iff`: Exact equivalence between `Solves (Cart G K2Graph) (two A B) (r, 0)` and
       existence of horizontal integer flows `(m0, m1)` on `G` eliminating all crossing moves:
         - `4 * out(m0, v) + 2 * out(m1, v) ≤ 2*A(v) + B(v) + 2*in(m0, v) + in(m1, v)`  (`v ≠ r`)
         - `2 * out(m0, v) + 4 * out(m1, v) ≤ A(v) + 2*B(v) + in(m0, v) + 2*in(m1, v)`  (`v ≠ r`)
         - `2 ≤ 2*A(r) + B(r) + 2*in(m0, r) + in(m1, r)`
    2. `slack_bonus_wins`: Equivalent Slack-Bonus Decomposition: a flow `M = m0 + m1` of `A + B`
       with slack `σ(v) = A(v) + B(v) + in(M, v) - 2*out(M, v)` lifts iff `m0` is a legal flow
       of `A + σ` and `m1` is a legal flow of `B + σ` with `2 ≤ 2*A(r) + B(r) + in(M, r) + in(m0, r)`.
    3. `greedy_layer0_split` & `multi_void_D1_prop`: Greedy Layer-0 Lift with preferred-arc routing
       through arbitrary `D_1`-voids.
    4. `full_order_D1_A` & `no_heavy_neighbor_single_void_D1_A`: `p + n - 1` threshold when
       `∀ u ∼ r, 1 ≤ A u`, giving `∀ u ∼ y, A u + B u ≤ 2` for a unique void even at `δ = 0`.
    5. `one_void_D1_A_pure_sources_ge` & `one_void_D1_A_no_win_le_10`: For a unique void `y` with
       `∀ u ∼ r, 1 ≤ A u`, losing at mass `2p` forces BOTH `δ + 3 ≤ |P_A|` AND `δ + 3 ≤ |P_B|`
       (hence `e ≥ δ + 4`, `j ≥ δ + 3`, and every win in `B + ⌊A/2⌋` costs `≥ 11`). -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-! ## 1. Exact Prism Bi-Flow Theorem (All Finite Graphs) -/

/-- Sum of two horizontal arc multisets on `G`. -/
def addArcs (m0 m1 : Arcs V) : Arcs V := fun a b => m0 a b + m1 a b

theorem outOf_addArcs (m0 m1 : Arcs V) (v : V) :
    outOf G (addArcs m0 m1) v = outOf G m0 v + outOf G m1 v := by
  unfold outOf addArcs; exact total_add _ _ _

theorem into_addArcs (m0 m1 : Arcs V) (v : V) :
    into G (addArcs m0 m1) v = into G m0 v + into G m1 v := by
  unfold into addArcs; exact total_add _ _ _

theorem size_addArcs (m0 m1 : Arcs V) :
    size G (addArcs m0 m1) = size G m0 + size G m1 := by
  unfold size
  have h : outOf G (addArcs m0 m1) = fun v => outOf G m0 v + outOf G m1 v :=
    funext (outOf_addArcs m0 m1)
  rw [h]; exact total_add _ _ _

/-- A horizontal bi-flow `(m0, m1)` on `G` eliminating all crossing moves on `G □ K_2`. -/
structure BiFlow (G : Graph V) (r : V) (A B : Board V) (m0 m1 : Arcs V) : Prop where
  adj0 : ∀ a b, 0 < m0 a b → G.adj a b
  adj1 : ∀ a b, 0 < m1 a b → G.adj a b
  stop0 : ∀ b, m0 r b = 0
  stop1 : ∀ b, m1 r b = 0
  hit : 2 ≤ 2 * A r + B r + 2 * into G m0 r + into G m1 r
  bal0 : ∀ v, v ≠ r →
    4 * outOf G m0 v + 2 * outOf G m1 v ≤ 2 * A v + B v + 2 * into G m0 v + into G m1 v
  bal1 : ∀ v, v ≠ r →
    2 * outOf G m0 v + 4 * outOf G m1 v ≤ A v + 2 * B v + into G m0 v + 2 * into G m1 v

/-- Necessity: every winning prism play yields a `BiFlow` (crossing moves leave `(m0, m1)` unchanged!). -/
theorem biFlow_of_solves {A B : Board V}
    (h : Solves (Cart G K2Graph) (two A B) (r, 0)) :
    ∃ m0 m1, BiFlow G r A B m0 m1 := by
  have hgen : ∀ (X : Board (V × Fin 2)), Solves (Cart G K2Graph) X (r, 0) →
      ∃ m0 m1, BiFlow G r (fibre X 0) (fibre X 1) m0 m1 := by
    intro X hX
    have zero : ∀ Y : Board (V × Fin 2), 1 ≤ Y (r, 0) →
        ∃ m0 m1, BiFlow G r (fibre Y 0) (fibre Y 1) m0 m1 := by
      intro Y hYr
      refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ q => by omega, fun _ _ q => by omega,
        fun _ => rfl, fun _ => rfl, ?_, fun v _ => ?_, fun v _ => ?_⟩
      · have hAr : 1 ≤ fibre Y 0 r := hYr
        omega
      · have h0 : outOf G (fun _ _ => 0) v = 0 := total_zero_of_all_zero fun _ _ => rfl
        omega
      · have h0 : outOf G (fun _ _ => 0) v = 0 := total_zero_of_all_zero fun _ _ => rfl
        omega
    refine play (G := Cart G K2Graph) (r := (r, 0))
      (P := fun Y => ∃ m0 m1, BiFlow G r (fibre Y 0) (fibre Y 1) m0 m1) zero ?_ hX
    intro Y Z st _ ih
    by_cases hYr : 1 ≤ Y (r, 0)
    · exact zero Y hYr
    obtain ⟨⟨u, iu⟩, ⟨w, iw⟩, hadj, h2, hu, hw, hoth⟩ := st
    obtain ⟨m0, m1, bf⟩ := ih
    rcases hadj with ⟨huw, hi_ne⟩ | ⟨hi_eq, hg_adj⟩
    · -- Crossing step: `u = w` and `iu ≠ iw` -> `(m0, m1)` is UNCHANGED!
      dsimp only at huw hi_ne
      subst huw
      have hother_v : ∀ v, v ≠ u → fibre Z 0 v = fibre Y 0 v ∧ fibre Z 1 v = fibre Y 1 v := by
        intro v hvu
        refine ⟨hoth (v, 0) (fun q => hvu (congrArg Prod.fst q)) (fun q => hvu (congrArg Prod.fst q)),
                hoth (v, 1) (fun q => hvu (congrArg Prod.fst q)) (fun q => hvu (congrArg Prod.fst q))⟩
      by_cases hi0 : iu = 0
      · subst hi0
        have hiw1 : iw = 1 := by
          have : (0 : Fin 2) ≠ iw := hi_ne
          omega
        subst hiw1
        have hAu : fibre Z 0 u + 2 = fibre Y 0 u := by unfold fibre; omega
        have hBu : fibre Z 1 u = fibre Y 1 u + 1 := by unfold fibre; omega
        refine ⟨m0, m1, bf.adj0, bf.adj1, bf.stop0, bf.stop1, ?_, ?_, ?_⟩
        · have := bf.hit
          by_cases ru : r = u
          · subst ru; omega
          · have := hother_v r ru; omega
        · intro v vr
          have := bf.bal0 v vr
          by_cases vu : v = u
          · subst vu; omega
          · have := hother_v v vu; omega
        · intro v vr
          have := bf.bal1 v vr
          by_cases vu : v = u
          · subst vu; omega
          · have := hother_v v vu; omega
      · have hiu1 : iu = 1 := by omega
        subst hiu1
        have hiw0 : iw = 0 := by
          have : (1 : Fin 2) ≠ iw := hi_ne
          omega
        subst hiw0
        have hBu : fibre Z 1 u + 2 = fibre Y 1 u := by unfold fibre; omega
        have hAu : fibre Z 0 u = fibre Y 0 u + 1 := by unfold fibre; omega
        refine ⟨m0, m1, bf.adj0, bf.adj1, bf.stop0, bf.stop1, ?_, ?_, ?_⟩
        · have := bf.hit
          by_cases ru : r = u
          · subst ru; omega
          · have := hother_v r ru; omega
        · intro v vr
          have := bf.bal0 v vr
          by_cases vu : v = u
          · subst vu; omega
          · have := hother_v v vu; omega
        · intro v vr
          have := bf.bal1 v vr
          by_cases vu : v = u
          · subst vu; omega
          · have := hother_v v vu; omega
    · -- Horizontal step: `iu = iw` and `G.adj u w`!
      dsimp only at hi_eq hg_adj
      subst hi_eq
      have huw : u ≠ w := fun q => G.irrefl u (q ▸ hg_adj)
      by_cases hi0 : iu = 0
      · subst hi0
        have hur : u ≠ r := fun q => by subst u; omega
        have hAu : fibre Z 0 u + 2 = fibre Y 0 u := by unfold fibre; omega
        have hAw : fibre Z 0 w = fibre Y 0 w + 1 := by unfold fibre; omega
        have hAoth : ∀ v, v ≠ u → v ≠ w → fibre Z 0 v = fibre Y 0 v := fun v vu vw =>
          hoth (v, 0) (fun q => vu (congrArg Prod.fst q)) (fun q => vw (congrArg Prod.fst q))
        have hBeq : ∀ v, fibre Z 1 v = fibre Y 1 v := fun v =>
          hoth (v, 1) (fun q => by simp at q) (fun q => by simp at q)
        refine ⟨put m0 u w, m1, ?_, bf.adj1, ?_, bf.stop1, ?_, ?_, ?_⟩
        · intro a b hab
          unfold put at hab
          by_cases q : a = u ∧ b = w
          · rw [q.1, q.2]; exact hg_adj
          · rw [if_neg q] at hab; exact bf.adj0 a b (by omega)
        · intro b; have := bf.stop0 b; simp [put, this, hur.symm]
        · have := bf.hit; rw [into_put, ← hBeq r]
          by_cases rw_eq : r = w
          · subst w; rw [if_pos rfl]; omega
          · rw [if_neg rw_eq, ← hAoth r hur.symm rw_eq]; omega
        · intro v vr
          have := bf.bal0 v vr; rw [out_put, into_put, ← hBeq v]
          by_cases vu : v = u
          · subst v; rw [if_pos rfl, if_neg huw]; omega
          by_cases vw : v = w
          · subst v; rw [if_neg vu, if_pos rfl]; omega
          · rw [if_neg vu, if_neg vw, ← hAoth v vu vw]; omega
        · intro v vr
          have := bf.bal1 v vr; rw [out_put, into_put, ← hBeq v]
          by_cases vu : v = u
          · subst v; rw [if_pos rfl, if_neg huw]; omega
          by_cases vw : v = w
          · subst v; rw [if_neg vu, if_pos rfl]; omega
          · rw [if_neg vu, if_neg vw, ← hAoth v vu vw]; omega
      · have hiu1 : iu = 1 := by omega
        subst hiu1
        by_cases hur : u = r
        · subst u
          refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ q => by omega, fun _ _ q => by omega,
            fun _ => rfl, fun _ => rfl, ?_, fun v _ => ?_, fun v _ => ?_⟩
          · have : 2 ≤ fibre Y 1 r := h2
            omega
          · have h0 : outOf G (fun _ _ => 0) v = 0 := total_zero_of_all_zero fun _ _ => rfl
            omega
          · have h0 : outOf G (fun _ _ => 0) v = 0 := total_zero_of_all_zero fun _ _ => rfl
            omega
        have hBu : fibre Z 1 u + 2 = fibre Y 1 u := by unfold fibre; omega
        have hBw : fibre Z 1 w = fibre Y 1 w + 1 := by unfold fibre; omega
        have hBoth : ∀ v, v ≠ u → v ≠ w → fibre Z 1 v = fibre Y 1 v := fun v vu vw =>
          hoth (v, 1) (fun q => vu (congrArg Prod.fst q)) (fun q => vw (congrArg Prod.fst q))
        have hAeq : ∀ v, fibre Z 0 v = fibre Y 0 v := fun v =>
          hoth (v, 0) (fun q => by simp at q) (fun q => by simp at q)
        refine ⟨m0, put m1 u w, bf.adj0, ?_, bf.stop0, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          unfold put at hab
          by_cases q : a = u ∧ b = w
          · rw [q.1, q.2]; exact hg_adj
          · rw [if_neg q] at hab; exact bf.adj1 a b (by omega)
        · intro b; have := bf.stop1 b; simp [put, this, Ne.symm hur]
        · have := bf.hit; rw [into_put, ← hAeq r]
          by_cases rw_eq : r = w
          · subst rw_eq; rw [if_pos rfl]; omega
          · rw [if_neg rw_eq, ← hBoth r (Ne.symm hur) rw_eq]; omega
        · intro v vr
          have := bf.bal0 v vr; rw [out_put, into_put, ← hAeq v]
          by_cases vu : v = u
          · subst vu; rw [if_pos rfl, if_neg huw]; omega
          by_cases vw : v = w
          · subst vw; rw [if_neg vu, if_pos rfl]; omega
          · rw [if_neg vu, if_neg vw, ← hBoth v vu vw]; omega
        · intro v vr
          have := bf.bal1 v vr; rw [out_put, into_put, ← hAeq v]
          by_cases vu : v = u
          · subst vu; rw [if_pos rfl, if_neg huw]; omega
          by_cases vw : v = w
          · subst vw; rw [if_neg vu, if_pos rfl]; omega
          · rw [if_neg vu, if_neg vw, ← hBoth v vu vw]; omega
  obtain ⟨m0, m1, bf⟩ := hgen (two A B) h
  rw [two_zero, two_one] at bf
  exact ⟨m0, m1, bf⟩

/-- Exact cycle cancellation for `BiFlow`, including layer-alternating cycles! -/
theorem BiFlow.shrink {A B : Board V} {m0 m1 : Arcs V}
    (bf : BiFlow G r A B m0 m1) (bad : ¬ Sourced G (addArcs m0 m1)) :
    ∃ m0' m1', BiFlow G r A B m0' m1' ∧
      size G (addArcs m0' m1') < size G (addArcs m0 m1) := by
  classical
  have hex : ∃ c : Arcs V, (∀ a b, c a b ≤ addArcs m0 m1 a b) ∧ (∃ a b, 0 < c a b) ∧
      ∀ a b, 0 < c a b → 0 < into G c a := by
    apply Classical.byContradiction; intro no
    apply bad; intro c hle hsome
    apply Classical.byContradiction; intro none
    exact no ⟨c, hle, hsome, fun a b h => Nat.pos_of_ne_zero fun z => none ⟨a, b, h, z⟩⟩
  obtain ⟨c, hle, ⟨a0, b0, hpos⟩, hback⟩ := hex
  have pred : ∀ v, ∃ u, 0 < outOf G c v → 0 < c u v := by
    intro v
    by_cases h : 0 < outOf G c v
    · obtain ⟨b, hb⟩ := of_out h
      obtain ⟨u, hu⟩ := of_into (hback v b hb)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨v, fun q => absurd q h⟩
  let g : V → V := fun v => Classical.choose (pred v)
  have hg : ∀ v, 0 < outOf G c v → 0 < c (g v) v := fun v => Classical.choose_spec (pred v)
  let L := G.verts.filter (fun v => decide (0 < outOf G c v))
  have mem : ∀ v, v ∈ L ↔ 0 < outOf G c v := fun v => by simp [L, List.mem_filter, G.complete v]
  have start : a0 ∈ L := (mem _).mpr (Nat.lt_of_lt_of_le hpos (le_out c a0 b0))
  obtain ⟨D, hne, hclosed, honto, hsub⟩ := core g L.length L rfl (List.ne_nil_of_mem start)
    (fun v hv => (mem _).mpr (Nat.lt_of_lt_of_le (hg v ((mem v).mp hv)) (le_out c _ _)))
  have harc : ∀ v ∈ D, 0 < m0 (g v) v + m1 (g v) v := fun v hv =>
    Nat.lt_of_lt_of_le (hg v ((mem v).mp (hsub v hv))) (hle _ _)
  have hrD : r ∉ D := by
    intro h
    obtain ⟨b, hb⟩ := of_out ((mem r).mp (hsub r h))
    have h1 := hle r b; have h2 := bf.stop0 b; have h3 := bf.stop1 b
    unfold addArcs at h1; omega
  let col : V → Bool := fun v => decide (0 < m0 (g v) v)
  let n0 : Arcs V := fun a b => m0 a b - if b ∈ D ∧ a = g b ∧ col b = true then 1 else 0
  let n1 : Arcs V := fun a b => m1 a b - if b ∈ D ∧ a = g b ∧ col b = false then 1 else 0
  have hn0_le : ∀ a b, n0 a b ≤ m0 a b := fun _ _ => Nat.sub_le _ _
  have hn1_le : ∀ a b, n1 a b ≤ m1 a b := fun _ _ => Nat.sub_le _ _
  have hcol0 : ∀ v ∈ D, col v = true → 0 < m0 (g v) v := fun v _ h => by
    simp only [col, decide_eq_true_eq] at h; exact h
  have hcol1 : ∀ v ∈ D, col v = false → 0 < m1 (g v) v := fun v hv h => by
    have h0 : ¬ 0 < m0 (g v) v := by simp only [col, decide_eq_false_iff_not] at h; exact h
    have := harc v hv; omega
  have hin0 : ∀ v, into G m0 v = into G n0 v + if v ∈ D ∧ col v = true then 1 else 0 := by
    intro v
    by_cases h : v ∈ D ∧ col v = true
    · have e : m0 = put (take m0 (g v) v) (g v) v := (put_take (hcol0 v h.1 h.2)).symm
      have same : into G n0 v = into G (take m0 (g v) v) v := by
        unfold into; congr 1; funext u; simp [n0, take, h.1, h.2]
      have h1 := congrArg (fun q => into G q v) e
      simp only [into_put, if_true] at h1
      rw [if_pos h, same]; exact h1
    · rw [if_neg h]; unfold into; congr 1; funext u
      have hne' : ¬ (v ∈ D ∧ u = g v ∧ col v = true) := fun q => h ⟨q.1, q.2.2⟩
      simp [n0, hne']
  have hin1 : ∀ v, into G m1 v = into G n1 v + if v ∈ D ∧ col v = false then 1 else 0 := by
    intro v
    by_cases h : v ∈ D ∧ col v = false
    · have e : m1 = put (take m1 (g v) v) (g v) v := (put_take (hcol1 v h.1 h.2)).symm
      have same : into G n1 v = into G (take m1 (g v) v) v := by
        unfold into; congr 1; funext u; simp [n1, take, h.1, h.2]
      have h1 := congrArg (fun q => into G q v) e
      simp only [into_put, if_true] at h1
      rw [if_pos h, same]; exact h1
    · rw [if_neg h]; unfold into; congr 1; funext u
      have hne' : ¬ (v ∈ D ∧ u = g v ∧ col v = false) := fun q => h ⟨q.1, q.2.2⟩
      simp [n1, hne']
  have hout0_le : ∀ v, outOf G n0 v ≤ outOf G m0 v := fun v => total_le_total fun b _ => hn0_le v b
  have hout1_le : ∀ v, outOf G n1 v ≤ outOf G m1 v := fun v => total_le_total fun b _ => hn1_le v b
  have hout_drop : ∀ v ∈ D, outOf G n0 v < outOf G m0 v ∨ outOf G n1 v < outOf G m1 v := by
    intro v hv
    obtain ⟨u, hu, heq⟩ := honto v hv
    cases hc : col u with
    | true =>
      left
      refine total_lt (fun b _ => hn0_le v b) (G.complete u) ?_
      have hpos0 := hcol0 u hu hc
      rw [heq] at hpos0
      simp only [n0, hu, heq, hc, and_self, ite_true]; omega
    | false =>
      right
      refine total_lt (fun b _ => hn1_le v b) (G.complete u) ?_
      have hpos1 := hcol1 u hu hc
      rw [heq] at hpos1
      simp only [n1, hu, heq, hc, and_self, ite_true]; omega
  refine ⟨n0, n1, ⟨fun a b h => bf.adj0 a b (Nat.lt_of_lt_of_le h (hn0_le a b)),
    fun a b h => bf.adj1 a b (Nat.lt_of_lt_of_le h (hn1_le a b)),
    fun b => by have := bf.stop0 b; have := hn0_le r b; omega,
    fun b => by have := bf.stop1 b; have := hn1_le r b; omega, ?_, ?_, ?_⟩, ?_⟩
  · have h0 := hin0 r; have h1 := hin1 r
    rw [if_neg (fun q => hrD q.1)] at h0 h1
    have := bf.hit; omega
  · intro v vr
    have hb := bf.bal0 v vr; have h0 := hin0 v; have h1 := hin1 v
    have ho0 := hout0_le v; have ho1 := hout1_le v
    by_cases hv : v ∈ D
    · rcases hout_drop v hv with hd0 | hd1 <;> cases hc : col v <;>
        simp [hv, hc] at h0 h1 <;> omega
    · simp [hv] at h0 h1; omega
  · intro v vr
    have hb := bf.bal1 v vr; have h0 := hin0 v; have h1 := hin1 v
    have ho0 := hout0_le v; have ho1 := hout1_le v
    by_cases hv : v ∈ D
    · rcases hout_drop v hv with hd0 | hd1 <;> cases hc : col v <;>
        simp [hv, hc] at h0 h1 <;> omega
    · simp [hv] at h0 h1; omega
  · rw [size_addArcs, size_addArcs]
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil D hne
    have hs0 : size G n0 ≤ size G m0 := total_le_total fun x _ => hout0_le x
    have hs1 : size G n1 ≤ size G m1 := total_le_total fun x _ => hout1_le x
    rcases hout_drop v hv with hd0 | hd1
    · have hlt : size G n0 < size G m0 := total_lt (fun x _ => hout0_le x) (G.complete v) hd0
      omega
    · have hlt : size G n1 < size G m1 := total_lt (fun x _ => hout1_le x) (G.complete v) hd1
      omega

/-- Every `BiFlow` can be shrunk to a circulation-free (`Sourced`) `BiFlow`. -/
theorem sourced_biFlow {A B : Board V} {m0 m1 : Arcs V}
    (bf : BiFlow G r A B m0 m1) :
    ∃ m0' m1', BiFlow G r A B m0' m1' ∧ Sourced G (addArcs m0' m1') := by
  have all : ∀ (k : Nat) (m0 m1 : Arcs V), size G (addArcs m0 m1) = k →
      BiFlow G r A B m0 m1 →
      ∃ m0' m1', BiFlow G r A B m0' m1' ∧ Sourced G (addArcs m0' m1') := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m0 m1 e bf
      by_cases s : Sourced G (addArcs m0 m1)
      · exact ⟨m0, m1, bf, s⟩
      obtain ⟨m0', m1', bf', hlt⟩ := bf.shrink s
      exact ih _ (e ▸ hlt) m0' m1' rfl bf'
  exact all _ m0 m1 rfl bf

/-- Sufficiency: every `BiFlow` executes legally on `Cart G K2Graph` to solve `(r, 0)`! -/
theorem solves_of_biFlow {A B : Board V} {m0 m1 : Arcs V}
    (bf : BiFlow G r A B m0 m1) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  obtain ⟨m0, m1, bf, src⟩ := sourced_biFlow bf
  have exec : ∀ (k : Nat) (A B : Board V) (m0 m1 : Arcs V),
      size G (addArcs m0 m1) = k → BiFlow G r A B m0 m1 → Sourced G (addArcs m0 m1) →
      Solves (Cart G K2Graph) (two A B) (r, 0) := by
    intro k
    induction k with
    | zero =>
      intro A B m0 m1 e bf _
      have none : ∀ a, outOf G (addArcs m0 m1) a = 0 := fun a =>
        (total_eq_zero_iff.mp e) a (G.complete a)
      have hinr : into G (addArcs m0 m1) r = 0 := by
        apply Nat.eq_zero_of_not_pos; intro h
        obtain ⟨a, ha⟩ := of_into h
        have := none a; have := le_out (G := G) (addArcs m0 m1) a r; omega
      rw [into_addArcs] at hinr
      have := bf.hit
      by_cases ra : 1 ≤ A r
      · exact done0 ra
      · exact done1 (by omega)
    | succ k ih =>
      intro A B m0 m1 e bf src
      by_cases ra : 1 ≤ A r
      · exact done0 ra
      by_cases rb2 : 2 ≤ B r
      · exact done1 rb2
      have hsome : ∃ a b, 0 < addArcs m0 m1 a b := by
        apply Classical.byContradiction; intro no
        have hz : size G (addArcs m0 m1) = 0 :=
          total_zero_of_all_zero fun a _ =>
            total_zero_of_all_zero fun b _ =>
              Nat.eq_zero_of_not_pos fun hp => no ⟨a, b, hp⟩
        omega
      obtain ⟨v, w0, hvw0, hroot⟩ := src (addArcs m0 m1) (fun _ _ => Nat.le_refl _) hsome
      rw [into_addArcs] at hroot
      have hvr : v ≠ r := fun q => by
        subst q; have := bf.stop0 w0; have := bf.stop1 w0; unfold addArcs at hvw0; omega
      have hbal0 := bf.bal0 v hvr
      have hbal1 := bf.bal1 v hvr
      by_cases hm0 : 0 < m0 v w0
      · have adj : G.adj v w0 := bf.adj0 v w0 hm0
        have vw : v ≠ w0 := fun q => G.irrefl v (q ▸ adj)
        have hout0_pos : 1 ≤ outOf G m0 v := Nat.le_trans hm0 (le_out m0 v w0)
        let m0' := take m0 v w0
        have eq0 := put_take hm0
        have hle0 : ∀ a b, m0' a b ≤ m0 a b := fun _ _ => Nat.sub_le _ _
        have hout0 : ∀ x, outOf G m0 x = outOf G m0' x + if x = v then 1 else 0 := fun x => by
          have := out_put (G := G) m0' v w0 x; rwa [eq0] at this
        have hin0 : ∀ x, into G m0 x = into G m0' x + if x = w0 then 1 else 0 := fun x => by
          have := into_put (G := G) m0' v w0 x; rwa [eq0] at this
        have hsz : size G (addArcs m0' m1) = k := by
          have hs0 := size_put (G := G) m0' v w0; rw [eq0] at hs0
          rw [size_addArcs] at e ⊢; omega
        have src' : Sourced G (addArcs m0' m1) := fun m' hm =>
          src m' fun a b => Nat.le_trans (hm a b) (Nat.add_le_add_right (hle0 a b) _)
        have cont : ∀ A1 B1 : Board V,
            (∀ x, x ≠ v → x ≠ w0 → A1 x = A x ∧ B1 x = B x) →
            (A1 w0 = A w0 + 1 ∧ B1 w0 = B w0) →
            (4 * outOf G m0' v + 2 * outOf G m1 v ≤ 2 * A1 v + B1 v) →
            (2 * outOf G m0' v + 4 * outOf G m1 v ≤ A1 v + 2 * B1 v) →
            Solves (Cart G K2Graph) (two A1 B1) (r, 0) := by
          intro A1 B1 hrest hw_upd hv0 hv1
          refine ih A1 B1 m0' m1 hsz ⟨fun a b h => bf.adj0 a b (Nat.lt_of_lt_of_le h (hle0 a b)),
            bf.adj1, fun b => by have := bf.stop0 b; have := hle0 r b; omega, bf.stop1, ?_, ?_, ?_⟩ src'
          · have hhit := bf.hit; have hir := hin0 r
            by_cases rw0 : r = w0
            · subst rw0; rw [if_pos rfl] at hir; omega
            · rw [if_neg rw0] at hir; have := hrest r hvr.symm rw0; omega
          · intro x xr
            have hbx := bf.bal0 x xr; have hox := hout0 x; have hix := hin0 x
            by_cases xv : x = v
            · subst x; omega
            by_cases xw : x = w0
            · subst x; rw [if_neg vw.symm] at hox; rw [if_pos rfl] at hix; omega
            · rw [if_neg xv] at hox; rw [if_neg xw] at hix; have := hrest x xv xw; omega
          · intro x xr
            have hbx := bf.bal1 x xr; have hox := hout0 x; have hix := hin0 x
            by_cases xv : x = v
            · subst x; omega
            by_cases xw : x = w0
            · subst x; rw [if_neg vw.symm] at hox; rw [if_pos rfl] at hix; omega
            · rw [if_neg xv] at hox; rw [if_neg xw] at hix; have := hrest x xv xw; omega
        have hov := hout0 v; rw [if_pos rfl] at hov
        by_cases ha2 : 2 ≤ A v
        · refine hop0 adj ha2 (cont _ _ (fun x xv xw => ⟨by simp [hop, xv, xw], rfl⟩)
            ⟨by simp [hop, vw.symm], rfl⟩ (by simp [hop]; omega) (by simp [hop]; omega))
        by_cases ha1 : A v = 1
        · have hb2 : 2 ≤ B v := by omega
          refine lift1 hb2 (hop0 adj (by simp [addBoard, single]; omega)
            (cont _ _ (fun x xv xw => ⟨by simp [hop, addBoard, single, xv, xw], by simp [less, xv]⟩)
              ⟨by simp [hop, addBoard, single, vw.symm], by simp [less, vw.symm]⟩
              (by simp [hop, addBoard, single, less]; omega)
              (by simp [hop, addBoard, single, less]; omega)))
        · have ha0 : A v = 0 := by omega
          have hb4 : 4 ≤ B v := by omega
          refine lift1 (v := v) (by omega) (lift1 (v := v) (by simp [less]; omega)
            (hop0 adj (by simp [addBoard, single])
              (cont _ _ (fun x xv xw => ⟨by simp [hop, addBoard, single, xv, xw], by simp [less, xv]⟩)
                ⟨by simp [hop, addBoard, single, vw.symm], by simp [less, vw.symm]⟩
                (by simp [hop, addBoard, single, less]; omega)
                (by simp [hop, addBoard, single, less]; omega))))
      · have hm1 : 0 < m1 v w0 := by unfold addArcs at hvw0; omega
        have adj : G.adj v w0 := bf.adj1 v w0 hm1
        have vw : v ≠ w0 := fun q => G.irrefl v (q ▸ adj)
        have hout1_pos : 1 ≤ outOf G m1 v := Nat.le_trans hm1 (le_out m1 v w0)
        let m1' := take m1 v w0
        have eq1 := put_take hm1
        have hle1 : ∀ a b, m1' a b ≤ m1 a b := fun _ _ => Nat.sub_le _ _
        have hout1 : ∀ x, outOf G m1 x = outOf G m1' x + if x = v then 1 else 0 := fun x => by
          have := out_put (G := G) m1' v w0 x; rwa [eq1] at this
        have hin1 : ∀ x, into G m1 x = into G m1' x + if x = w0 then 1 else 0 := fun x => by
          have := into_put (G := G) m1' v w0 x; rwa [eq1] at this
        have hsz : size G (addArcs m0 m1') = k := by
          have hs1 := size_put (G := G) m1' v w0; rw [eq1] at hs1
          rw [size_addArcs] at e ⊢; omega
        have src' : Sourced G (addArcs m0 m1') := fun m' hm =>
          src m' fun a b => Nat.le_trans (hm a b) (Nat.add_le_add_left (hle1 a b) _)
        have cont : ∀ A1 B1 : Board V,
            (∀ x, x ≠ v → x ≠ w0 → A1 x = A x ∧ B1 x = B x) →
            (A1 w0 = A w0 ∧ B1 w0 = B w0 + 1) →
            (4 * outOf G m0 v + 2 * outOf G m1' v ≤ 2 * A1 v + B1 v) →
            (2 * outOf G m0 v + 4 * outOf G m1' v ≤ A1 v + 2 * B1 v) →
            Solves (Cart G K2Graph) (two A1 B1) (r, 0) := by
          intro A1 B1 hrest hw_upd hv0 hv1
          refine ih A1 B1 m0 m1' hsz ⟨bf.adj0,
            fun a b h => bf.adj1 a b (Nat.lt_of_lt_of_le h (hle1 a b)),
            bf.stop0, fun b => by have := bf.stop1 b; have := hle1 r b; omega, ?_, ?_, ?_⟩ src'
          · have hhit := bf.hit; have hir := hin1 r
            by_cases rw0 : r = w0
            · subst rw0; rw [if_pos rfl] at hir; omega
            · rw [if_neg rw0] at hir; have := hrest r hvr.symm rw0; omega
          · intro x xr
            have hbx := bf.bal0 x xr; have hox := hout1 x; have hix := hin1 x
            by_cases xv : x = v
            · subst x; omega
            by_cases xw : x = w0
            · subst x; rw [if_neg vw.symm] at hox; rw [if_pos rfl] at hix; omega
            · rw [if_neg xv] at hox; rw [if_neg xw] at hix; have := hrest x xv xw; omega
          · intro x xr
            have hbx := bf.bal1 x xr; have hox := hout1 x; have hix := hin1 x
            by_cases xv : x = v
            · subst x; omega
            by_cases xw : x = w0
            · subst x; rw [if_neg vw.symm] at hox; rw [if_pos rfl] at hix; omega
            · rw [if_neg xv] at hox; rw [if_neg xw] at hix; have := hrest x xv xw; omega
        have hov := hout1 v; rw [if_pos rfl] at hov
        by_cases hb2 : 2 ≤ B v
        · refine hop1 adj hb2 (cont _ _ (fun x xv xw => ⟨rfl, by simp [hop, xv, xw]⟩)
            ⟨rfl, by simp [hop, vw.symm]⟩ (by simp [hop]; omega) (by simp [hop]; omega))
        by_cases hb1 : B v = 1
        · have ha2 : 2 ≤ A v := by omega
          refine lift0 ha2 (hop1 adj (by simp [addBoard, single]; omega)
            (cont _ _ (fun x xv xw => ⟨by simp [less, xv], by simp [hop, addBoard, single, xv, xw]⟩)
              ⟨by simp [less, vw.symm], by simp [hop, addBoard, single, vw.symm]⟩
              (by simp [hop, addBoard, single, less]; omega)
              (by simp [hop, addBoard, single, less]; omega)))
        · have hb0 : B v = 0 := by omega
          have ha4 : 4 ≤ A v := by omega
          refine lift0 (v := v) (by omega) (lift0 (v := v) (by simp [less]; omega)
            (hop1 adj (by simp [addBoard, single])
              (cont _ _ (fun x xv xw => ⟨by simp [less, xv], by simp [hop, addBoard, single, xv, xw]⟩)
                ⟨by simp [less, vw.symm], by simp [hop, addBoard, single, vw.symm]⟩
                (by simp [hop, addBoard, single, less]; omega)
                (by simp [hop, addBoard, single, less]; omega))))
  exact exec _ A B m0 m1 rfl bf src

/-- **Exact Prism Bi-Flow Theorem (all finite graphs):**
    `(two A B)` solves `(r, 0)` on `G □ K_2` IF AND ONLY IF there exists a horizontal `BiFlow`
    `(m0, m1)` on `G`. -/
theorem biFlow_iff {A B : Board V} :
    Solves (Cart G K2Graph) (two A B) (r, 0) ↔ ∃ m0 m1, BiFlow G r A B m0 m1 :=
  ⟨biFlow_of_solves, fun ⟨_, _, bf⟩ => solves_of_biFlow bf⟩

/-! ## 2. Slack-Bonus Decomposition & Greedy Layer-0 Lift -/

/-- **Slack-Bonus Decomposition:**
    Any horizontal flow `M = addArcs m0 m1` of `A + B` with nonnegative slack
    `σ v = A v + B v + into G M v - 2 * outOf G M v` lifts to a prism solution whenever
    `m0` is a legal flow of `A + σ`, `m1` is a legal flow of `B + σ`, and
    `2 ≤ 2 * A r + B r + into G M r + into G m0 r`. -/
theorem slack_bonus_wins {A B : Board V} {m0 m1 : Arcs V}
    (adj0 : ∀ a b, 0 < m0 a b → G.adj a b)
    (adj1 : ∀ a b, 0 < m1 a b → G.adj a b)
    (stop0 : ∀ b, m0 r b = 0)
    (stop1 : ∀ b, m1 r b = 0)
    (hM : ∀ v, v ≠ r → 2 * outOf G (addArcs m0 m1) v ≤ A v + B v + into G (addArcs m0 m1) v)
    (h0 : ∀ v, v ≠ r → 2 * outOf G m0 v ≤
      A v + (A v + B v + into G (addArcs m0 m1) v - 2 * outOf G (addArcs m0 m1) v) + into G m0 v)
    (h1 : ∀ v, v ≠ r → 2 * outOf G m1 v ≤
      B v + (A v + B v + into G (addArcs m0 m1) v - 2 * outOf G (addArcs m0 m1) v) + into G m1 v)
    (hhit : 2 ≤ 2 * A r + B r + into G (addArcs m0 m1) r + into G m0 r) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  apply solves_of_biFlow (m0 := m0) (m1 := m1)
  refine ⟨adj0, adj1, stop0, stop1, ?_, ?_, ?_⟩
  · rw [into_addArcs] at hhit; omega
  · intro v vr
    have hm := hM v vr; have ha := h0 v vr
    rw [outOf_addArcs, into_addArcs] at hm ha; omega
  · intro v vr
    have hm := hM v vr; have hb := h1 v vr
    rw [outOf_addArcs, into_addArcs] at hm hb; omega

/-- Helper: splitting a nonnegative integer `q ≤ outOf G M v` across the outgoing arcs of `v`. -/
theorem split_outgoing_arcs (M : Arcs V) (v : V) (q : Nat) (hq : q ≤ outOf G M v) :
    ∃ f : V → Nat, (∀ w, f w ≤ M v w) ∧ total G.verts f = q := by
  have aux : ∀ (l : List V) (q : Nat), l.Nodup → q ≤ total l (fun w => M v w) →
      ∃ f : V → Nat, (∀ w, f w ≤ M v w) ∧ (∀ w, w ∉ l → f w = 0) ∧ total l f = q := by
    intro l
    induction l with
    | nil =>
      intro q _ hq
      simp [total_nil] at hq
      exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp [total_nil, hq]⟩
    | cons x xs ih =>
      intro q hnd hq
      have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      rw [total_cons] at hq
      let a := min q (M v x)
      obtain ⟨f', hf'le, hf'out, hf'tot⟩ := ih (q - a) hnd_xs (by omega)
      refine ⟨fun w => if w = x then a else f' w, ?_, ?_, ?_⟩
      · intro w; dsimp only; split
        · next q => subst q; dsimp only [a]; omega
        · exact hf'le w
      · intro w hw
        have hwx : w ≠ x := fun q => hw (q ▸ List.mem_cons_self)
        dsimp only; rw [if_neg hwx]; exact hf'out w fun h => hw (List.mem_cons_of_mem _ h)
      · rw [total_cons, if_pos rfl]
        have hcongr : total xs (fun w => if w = x then a else f' w) = total xs f' :=
          total_congr fun w hw => by
            have hwx : w ≠ x := fun q => hx_not (q ▸ hw)
            rw [if_neg hwx]
        rw [hcongr, hf'tot]; omega
  obtain ⟨f, hle, _, htot⟩ := aux G.verts q G.nodup hq
  exact ⟨f, hle, htot⟩

/-- Helper: splitting `q ≤ outOf G M v` while prioritizing a designated target `w0` so that
    `f w0 = min q (M v w0)`. -/
theorem split_outgoing_prefer (M : Arcs V) (v w0 : V) (q : Nat) (hq : q ≤ outOf G M v) :
    ∃ f : V → Nat, (∀ w, f w ≤ M v w) ∧ total G.verts f = q ∧ f w0 = min q (M v w0) := by
  let a := min q (M v w0)
  let M' : Arcs V := fun x y => if x = v ∧ y = w0 then 0 else M x y
  have houtM' : outOf G M' v + M v w0 = outOf G M v := by
    unfold outOf M'
    have hsplit : (fun w => M v w) = fun w => (if v = v ∧ w = w0 then 0 else M v w) +
        (if w = w0 then M v w0 else 0) := by
      funext w; by_cases h : w = w0 <;> simp [h]
    have htot := total_add G.verts (fun w => if v = v ∧ w = w0 then 0 else M v w)
      (fun w => if w = w0 then M v w0 else 0)
    rw [← hsplit, total_ite_eq G.nodup (G.complete w0)] at htot
    exact htot.symm
  obtain ⟨f', hf'le, hf'tot⟩ := split_outgoing_arcs (G := G) M' v (q - a) (by omega)
  have hf'w0 : f' w0 = 0 := by have := hf'le w0; simp [M'] at this; omega
  refine ⟨fun w => if w = w0 then a else f' w, ?_, ?_, by simp [a]⟩
  · intro w; dsimp only
    by_cases h : w = w0
    · subst h; simp only [if_true, a]; omega
    · rw [if_neg h]; have := hf'le w; simp [M', h] at this; exact this
  · have hsplit : (fun w => if w = w0 then a else f' w) =
        fun w => f' w + if w = w0 then a else 0 := by
      funext w; by_cases h : w = w0
      · subst h; simp [hf'w0]
      · simp [h]
    rw [hsplit, total_add, hf'tot, total_ite_eq G.nodup (G.complete w0)]; omega

/-- **Greedy Layer-0 Lift with Preferred Routing (`greedy_layer0_split`):**
    Given ANY circulation-free flow `M` of `A + B` on `G`, a sink-only void predicate `P`, and a
    preferred-target function `pref : V → V`, constructs `M = m0 + m1` such that:
    - Every `v ≠ r` with `¬ P v` satisfies BOTH `BiFlow` equations (`bal0` and `bal1`), emits
      `out(m0, v) = min(out(M, v), (A v + σ v + in(m0, v)) / 2)`, AND prioritizes `pref v`
      (`m0 v (pref v) = min (outOf G m0 v) (M v (pref v))`)!
    - Every `v` with `P v` sends all its arcs in Layer 0 if `2 * out(M, v) ≤ A v + σ v + in(m0, v)`,
      else sends all its arcs in Layer 1! -/
theorem greedy_layer0_split {A B : Board V} {M : Arcs V}
    (_stop : ∀ b, M r b = 0)
    (src : Sourced G M)
    (hM : ∀ v, v ≠ r → 2 * outOf G M v ≤ A v + B v + into G M v)
    (P : V → Prop) [DecidablePred P] (hPr : ¬ P r)
    (pref : V → V)
    (hslack : ∀ v, v ≠ r → ¬ P v → 0 < outOf G M v →
      2 * outOf G M v + 1 ≤ A v + B v + into G M v) :
    ∃ m0 m1 : Arcs V,
      (∀ a b, m0 a b + m1 a b = M a b) ∧
      (∀ v, v ≠ r → ¬ P v →
        outOf G m0 v = min (outOf G M v)
          ((A v + (A v + B v + into G M v - 2 * outOf G M v) + into G m0 v) / 2) ∧
        m0 v (pref v) = min (outOf G m0 v) (M v (pref v))) ∧
      (∀ v, v ≠ r → ¬ P v →
        4 * outOf G m0 v + 2 * outOf G m1 v ≤ 2 * A v + B v + 2 * into G m0 v + into G m1 v ∧
        2 * outOf G m0 v + 4 * outOf G m1 v ≤ A v + 2 * B v + into G m0 v + 2 * into G m1 v) ∧
      (∀ v w, P v → m0 v w = if 2 * outOf G M v ≤
          A v + (A v + B v + into G M v - 2 * outOf G M v) + into G m0 v
        then M v w else 0) := by
  classical
  have build_up : ∀ (k : Nat) (Done : V → Prop) [DecidablePred Done],
      total G.verts (fun v => if Done v then 1 else 0) = k →
      (∀ u v, 0 < M u v → Done v → Done u) →
      ∃ m0 : Arcs V,
        (∀ a b, m0 a b ≤ M a b) ∧
        (∀ v, ¬ Done v → ∀ b, m0 v b = 0) ∧
        (∀ v, Done v → v ≠ r → ¬ P v →
          outOf G m0 v = min (outOf G M v)
            ((A v + (A v + B v + into G M v - 2 * outOf G M v) + into G m0 v) / 2) ∧
          m0 v (pref v) = min (outOf G m0 v) (M v (pref v))) ∧
        (∀ v w, Done v → P v →
          m0 v w = if 2 * outOf G M v ≤
              A v + (A v + B v + into G M v - 2 * outOf G M v) + into G m0 v
            then M v w else 0) := by
    intro k
    induction k with
    | zero =>
      intro Done _ hcnt _
      have hnone : ∀ v, ¬ Done v := fun v hd => by
        have h0 := (total_eq_zero_iff.mp hcnt) v (G.complete v)
        rw [if_pos hd] at h0; omega
      exact ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, fun _ _ _ => rfl,
        fun v hd => (hnone v hd).elim, fun v _ hd => (hnone v hd).elim⟩
    | succ k ih =>
      intro Done _ hcnt hdown
      have hex_done : ∃ v, Done v := by
        apply Classical.byContradiction; intro no
        have hz : total G.verts (fun v => if Done v then 1 else 0) = 0 :=
          total_zero_of_all_zero fun v _ => by rw [if_neg fun h => no ⟨v, h⟩]
        omega
      have hex_sink : ∃ v, Done v ∧ ∀ w, 0 < M v w → ¬ Done w := by
        let reach_cnt (v : V) : Nat := total G.verts (fun w => if Done w ∧ PathTo M v w then 1 else 0)
        have aux_max : ∀ (n : Nat) (v : V), Done v → reach_cnt v = n →
            ∃ z, Done z ∧ ∀ w, 0 < M z w → ¬ Done w := by
          intro n
          induction n using Nat.strongRecOn with
          | ind n ih2 =>
            intro v hdv hrc
            by_cases hout : ∃ w, 0 < M v w ∧ Done w
            · obtain ⟨w, hvw, hdw⟩ := hout
              have hlt : reach_cnt w < reach_cnt v := by
                refine total_lt (fun z _ => ?_) (G.complete w) ?_
                · by_cases h : Done z ∧ PathTo M w z
                  · rw [if_pos h, if_pos ⟨h.1, .step hvw h.2⟩]; exact Nat.le_refl _
                  · rw [if_neg h]; omega
                · have hnot : ¬ (Done w ∧ PathTo M w w) := fun h => PathTo.irrefl src h.2
                  rw [if_neg hnot, if_pos ⟨hdw, .edge hvw⟩]; omega
              exact ih2 _ (hrc ▸ hlt) w hdw rfl
            · exact ⟨v, hdv, fun w hvw hdw => hout ⟨w, hvw, hdw⟩⟩
        obtain ⟨v0, hv0⟩ := hex_done
        exact aux_max _ v0 hv0 rfl
      obtain ⟨v0, hdv0, hsink0⟩ := hex_sink
      let Done' : V → Prop := fun x => Done x ∧ x ≠ v0
      have hcnt' : total G.verts (fun x => if Done' x then 1 else 0) = k := by
        have hsplit : (fun x => if Done x then 1 else 0) =
            fun x => (if Done' x then 1 else 0) + (if x = v0 then 1 else 0) := by
          funext x; by_cases hx : x = v0
          · subst hx; simp [Done', hdv0]
          · simp [Done', hx]
        have htot := total_add G.verts (fun x => if Done' x then 1 else 0) (fun x => if x = v0 then 1 else 0)
        rw [← hsplit, hcnt, total_ite_eq G.nodup (G.complete v0)] at htot; omega
      have hdown' : ∀ u v, 0 < M u v → Done' v → Done' u := by
        intro u v huv ⟨hdv, hvv0⟩
        refine ⟨hdown u v huv hdv, fun q => ?_⟩
        subst q; exact hsink0 v huv hdv
      obtain ⟨m0', hm0'le, hm0'zero, hm0'out, hm0'P⟩ := ih Done' hcnt' hdown'
      let target_q : Nat :=
        if v0 = r then 0
        else if P v0 then
          if 2 * outOf G M v0 ≤ A v0 + (A v0 + B v0 + into G M v0 - 2 * outOf G M v0) + into G m0' v0
          then outOf G M v0 else 0
        else min (outOf G M v0)
          ((A v0 + (A v0 + B v0 + into G M v0 - 2 * outOf G M v0) + into G m0' v0) / 2)
      have hq_le : target_q ≤ outOf G M v0 := by
        dsimp only [target_q]; split <;> (try split) <;> (try split) <;> omega
      have hex_f : ∃ f : V → Nat, (∀ w, f w ≤ M v0 w) ∧ total G.verts f = target_q ∧
          (v0 ≠ r → ¬ P v0 → f (pref v0) = min target_q (M v0 (pref v0))) ∧
          (P v0 → ∀ w, f w = if 2 * outOf G M v0 ≤
              A v0 + (A v0 + B v0 + into G M v0 - 2 * outOf G M v0) + into G m0' v0
            then M v0 w else 0) := by
        by_cases hv0r : v0 = r
        · refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_, fun h => (h hv0r).elim,
            fun hP => (hPr (hv0r ▸ hP)).elim⟩
          dsimp only [target_q]; rw [if_pos hv0r]; exact total_zero_of_all_zero fun _ _ => rfl
        by_cases hPv0 : P v0
        · by_cases hcond : 2 * outOf G M v0 ≤
              A v0 + (A v0 + B v0 + into G M v0 - 2 * outOf G M v0) + into G m0' v0
          · refine ⟨fun w => M v0 w, fun _ => Nat.le_refl _, ?_, fun _ h => (h hPv0).elim,
              fun _ w => by rw [if_pos hcond]⟩
            dsimp only [target_q]; rw [if_neg hv0r, if_pos hPv0, if_pos hcond]; rfl
          · refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_, fun _ h => (h hPv0).elim,
              fun _ w => by rw [if_neg hcond]⟩
            dsimp only [target_q]; rw [if_neg hv0r, if_pos hPv0, if_neg hcond]
            exact total_zero_of_all_zero fun _ _ => rfl
        · obtain ⟨f, hfle, hftot, hfpref⟩ :=
            split_outgoing_prefer (G := G) M v0 (pref v0) target_q hq_le
          exact ⟨f, hfle, hftot, fun _ _ => hfpref, fun h => (hPv0 h).elim⟩
      obtain ⟨f, hfle, hftot, hfpref, hfP⟩ := hex_f
      let m0 : Arcs V := fun a b => if a = v0 then f b else m0' a b
      have h_in_eq : ∀ x, Done x → into G m0 x = into G m0' x := by
        intro x hdx
        unfold into
        refine total_congr fun u _ => ?_
        by_cases huv0 : u = v0
        · subst u
          have hmv0x : M v0 x = 0 := Nat.eq_zero_of_not_pos fun hp => hsink0 x hp hdx
          have hfx : f x = 0 := by have := hfle x; omega
          have hm'x : m0' v0 x = 0 := hm0'zero v0 (fun h => h.2 rfl) x
          simp [m0, hfx, hm'x]
        · simp [m0, huv0]
      refine ⟨m0, ?_, ?_, ?_, ?_⟩
      · intro a b; dsimp only [m0]; split
        · next q => subst q; exact hfle b
        · exact hm0'le a b
      · intro v hnd b
        have hv0_ne : v ≠ v0 := fun q => hnd (q ▸ hdv0)
        simp only [m0, if_neg hv0_ne]
        exact hm0'zero v (fun h => hnd h.1) b
      · intro v hdv hvr hnPv
        rw [h_in_eq v hdv]
        by_cases vv0 : v = v0
        · subst v
          have hout_v : outOf G m0 v0 = target_q := by
            unfold outOf; simp only [m0, if_true]; exact hftot
          rw [hout_v]
          refine ⟨by dsimp only [target_q]; rw [if_neg hvr, if_neg hnPv],
                  by simp only [m0, if_true]; exact hfpref hvr hnPv⟩
        · have hout_v : outOf G m0 v = outOf G m0' v := by
            unfold outOf; refine total_congr fun w _ => by simp [m0, vv0]
          rw [hout_v]
          have hprev := hm0'out v ⟨hdv, vv0⟩ hvr hnPv
          exact ⟨hprev.1, by simp only [m0, if_neg vv0]; exact hprev.2⟩
      · intro v w hdv hPv
        rw [h_in_eq v hdv]
        by_cases vv0 : v = v0
        · subst v; simp only [m0, if_true]; exact hfP hPv w
        · simp only [m0, if_neg vv0]; exact hm0'P v w ⟨hdv, vv0⟩ hPv
  obtain ⟨m0, hm0_le, _, hm0_out, hm0_P⟩ := build_up G.order (fun _ => True)
    (by simp [total_const, Graph.order]) (fun _ _ _ _ => trivial)
  let m1 : Arcs V := fun a b => M a b - m0 a b
  have hsum : ∀ a b, m0 a b + m1 a b = M a b := fun a b => by
    have := hm0_le a b; dsimp only [m1]; omega
  have hout_sum : ∀ v, outOf G m0 v + outOf G m1 v = outOf G M v := fun v => by
    rw [← outOf_addArcs]; unfold outOf addArcs; exact total_congr fun w _ => hsum v w
  have hin_sum : ∀ v, into G m0 v + into G m1 v = into G M v := fun v => by
    rw [← into_addArcs]; unfold into addArcs; exact total_congr fun u _ => hsum u v
  refine ⟨m0, m1, hsum, fun v vr hnPv => hm0_out v trivial vr hnPv, ?_,
    fun v w hPv => hm0_P v w trivial hPv⟩
  intro v vr hnPv
  have hMv := hM v vr
  have hos := hout_sum v
  have his := hin_sum v
  by_cases hov0 : outOf G M v = 0
  · omega
  · have hsl := hslack v vr hnPv (Nat.pos_of_ne_zero hov0)
    have ho0 := (hm0_out v trivial vr hnPv).1
    constructor <;> omega

/-! ## 3. Sharpened `p + n - 1` Threshold and Single-Void `δ = 0` Neighbor Cap -/

/-- When `∀ u ∼ r, 1 ≤ A u`, `Near G r A B n x` is empty for all `n, x`! -/
theorem not_near_of_D1_A {A B : Board V} (hD1 : ∀ u, G.adj u r → 1 ≤ A u) :
    ∀ n x, ¬ Near G r A B n x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have h1 := hD1 x hx.1; have h2 := hx.2.1; omega
  | succ n ih =>
    intro x ⟨⟨u, _, hu⟩, _⟩
    exact ih u hu

/-- In any losing prism board of mass `≥ 2p`, `B r = 0` (all finite graphs). -/
theorem B_root_zero {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (big : 2 * p ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0)) :
    B r = 0 := by
  apply Nat.eq_zero_of_not_pos; intro hpos
  have hltA : mass G A < p := Nat.lt_of_not_ge fun h => by
    have hwin : Solves G (addBoard A (halfFloor B)) r :=
      solves_mono G (fun v => by simp [addBoard]) (up A h)
    exact bad (cross_after (.refl B) hwin)
  have hBr_less : mass G (less B r 1) + 1 = mass G B := mass_less hpos
  have hwinB' : Solves G (less B r 1) r := up _ (by omega)
  have hdel2 : Delivers G B r 2 := by
    have heq : addBoard (less B r 1) (single r 1) = B := by
      funext v; unfold addBoard less single; split
      · next q => subst q; omega
      · rfl
    rw [← heq]
    exact plus (a := 1) (b := 1) hwinB' ⟨single r 1, .refl _, by simp [single]⟩
  exact bad (by
    obtain ⟨E, hr, hE⟩ := PrismObstruction.cross (G := G) (C := two A B) (r := r)
      (by rwa [two_one])
    exact ⟨E, hr, hE⟩)

/-- **Sharpened Full-Fibre Theorem (`p + n - 1` threshold):**
    If `B r = 0`, every nonroot site is occupied in at least one layer, AND every neighbor of `r`
    has `1 ≤ A u`, then `p + n - 1` pebbles already suffice to solve `(r, 0)`! -/
theorem full_order_D1_A {p : Nat} {A B : Board V} (up : HasRootedUpper G r 1 p)
    (br : B r = 0)
    (over : ∀ v, v ≠ r → 1 ≤ A v + B v)
    (hD1 : ∀ u, G.adj u r → 1 ≤ A u)
    (big : p + G.order ≤ mass G A + mass G B + 1) :
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  apply Classical.byContradiction; intro bad
  have ra : A r = 0 := Classical.byContradiction fun h => bad (done0 (by omega))
  have hms := mass_shade (G := G) (B := B) ra
  have hv0 : mass G (voids r A B) = 0 := total_zero_of_all_zero fun v _ => by
    unfold voids Void
    by_cases vr : v = r
    · simp [vr]
    · have := over v vr; simp [vr]; omega
  have hwin : Solves G (shade r A B) r := up _ (by omega)
  have cr : shade r A B r = 0 := by simp [shade]
  have cv : ∀ v u, v ≠ r → G.adj v u → shade r A B v + 1 = A v + B v := fun v _ vr _ => by
    have := over v vr; simp only [shade, if_neg vr]; omega
  exact bad (full_core ra br cr (fun v u vr a => by have := cv v u vr a; omega)
    (fun v u vr a => by have := cv v u vr a; omega)
    (Or.inl fun n x hx => (not_near_of_D1_A hD1 n x hx).elim) hwin)

/-- **Single-Void Neighbor Cap Even at `δ = 0`:**
    On ANY finite graph, if `|A| + |B| ≥ 2p`, `y` is the unique void, and `∀ u ∼ r, 1 ≤ A u`,
    then NO neighbor `u ∼ y` can hold `3` or more total pebbles (`A u + B u ≤ 2`), even at `p = n`! -/
theorem no_heavy_neighbor_single_void_D1_A {p : Nat} {A B : Board V}
    (up : HasRootedUpper G r 1 p) (big : 2 * p ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hD1 : ∀ u, G.adj u r → 1 ≤ A u)
    {y : V} (huniq : ∀ v, Void r A B v → v = y) {u : V} (hadj : G.adj u y) :
    A u + B u ≤ 2 := by
  apply Nat.le_of_not_gt; intro h3
  obtain ⟨⟨v0, hv0⟩, _⟩ := hub_price up big bad
  have hy : Void r A B y := huniq v0 hv0 ▸ hv0
  have br := B_root_zero up big bad
  have ra : A r = 0 := Classical.byContradiction fun h => bad (done0 (by omega))
  have hord := order_le up
  have huy : u ≠ y := fun h => G.irrefl u (h ▸ hadj)
  have hur : u ≠ r := fun h => by subst h; omega
  have hocc : ∀ v, v ≠ r → v ≠ y → 1 ≤ A v + B v := fun v vr vy => by
    by_cases h0 : A v = 0 ∧ B v = 0
    · exact absurd (huniq v ⟨vr, h0⟩) vy
    · omega
  by_cases ha2 : 2 ≤ A u
  · by_cases hadjr : G.adj u r
    · exact bad (hop0 hadjr ha2 (done0 (by simp [hop, hur.symm])))
    apply bad
    refine hop0 hadj ha2 (full_order_D1_A up br (fun v vr => ?_) (fun w hw => ?_) ?_)
    · by_cases vu : v = u
      · subst vu; simp [hop]; omega
      by_cases vy : v = y
      · subst vy; simp [hop, huy.symm]; omega
      · simp [hop, vu, vy]; exact hocc v vr vy
    · have hwu : w ≠ u := fun q => hadjr (q ▸ hw)
      have h1 := hD1 w hw
      by_cases wy : w = y
      · subst w; simp [hop, huy.symm]
      · simp [hop, hwu, wy]; omega
    · have hst := step_mass G (hop_step hadj ha2); omega
  · have hb2 : 2 ≤ B u := by omega
    apply bad
    refine hop1 hadj hb2 (full_order_D1_A up (by simp [hop, hur.symm, hy.1.symm, br]) ?_ hD1 ?_)
    · intro v vr
      by_cases vu : v = u
      · subst vu; simp [hop]; omega
      by_cases vy : v = y
      · subst vy; simp [hop, huy.symm]; omega
      · simp [hop, vu, vy]; exact hocc v vr vy
    · have hst := step_mass G (hop_step hadj hb2); omega

/-! ## 4. Pure-A / Pure-B Source-Dropping Theorem (`|Void| = 1, ∀ u ∼ r, 1 ≤ A u`) -/

/-- Layer-0 mirror of `run_one_void_pureB_upstream`: drains all arcs of `upFlow m y` purely in
    Layer 0 (`hop0`), delegating to `run_switchable_void_one` if any ancestor becomes switchable! -/
theorem run_one_void_pureA_upstream (y : V) (yr : y ≠ r) :
    ∀ (k : Nat) (A B : Board V) (m : Arcs V), size G m = k →
    (∀ a b, 0 < m a b → G.adj a b) →
    (∀ b, m r b = 0) →
    Sourced G m →
    B y = 0 →
    (∀ v, PathTo m v y → A v = 0 → B v ≤ 2) →
    (∀ u, u ≠ r → u ≠ y → 0 < into G m u →
      1 ≤ A u + B u ∧ 2 * outOf G m u + 1 ≤ A u + B u + into G m u) →
    (∀ v, 0 < outOf G m v →
      if v = y then 2 * outOf G m y ≤ A y + B y + into G m y
      else (B v = 0 → outOf G m v ≤ A v / 2 ∨ 2 * outOf G m v + 1 ≤ A v + into G m v) ∧
           (1 ≤ B v → 2 * outOf G m v + 1 ≤ A v + B v + into G m v)) →
    (∃ u0, 0 < m u0 r ∧ u0 ≠ y ∧ 1 ≤ A u0) →
    Solves (Cart G K2Graph) (two A B) (r, 0) := by
  intro k
  induction k with
  | zero =>
    intro A B m e _ _ _ _ _ _ _ ⟨u0, hu0r, _, _⟩
    have none : ∀ a, outOf G m a = 0 := fun a => (total_eq_zero_iff.mp e) a (G.complete a)
    have := none u0; have := le_out (G := G) m u0 r; omega
  | succ k ih =>
    intro A B m e edge stop src hBy0 hpureB occ cap ⟨u0, hu0r, hu0y, hAu0⟩
    by_cases ra : 1 ≤ A r
    · exact done0 ra
    by_cases hiny0 : into G m y = 0
    · refine run_even_void_one (fun _ => False) (fun h => h) (k + 1) A B m e edge stop src
        (fun _ _ _ h => h.elim) (fun _ h => h.elim) ?_ ⟨u0, hu0r, fun h => h, hAu0⟩
      intro v hv
      rw [if_neg (fun h => h)]
      refine ⟨fun ⟨_, _, h⟩ => h.elim, ?_⟩
      by_cases vy : v = y
      · subst v; left; have := cap y hv; rw [if_pos rfl] at this; omega
      · have hcv := cap v hv; rw [if_neg vy] at hcv
        by_cases hbv : 1 ≤ B v
        · right; exact hcv.2 hbv
        · rcases hcv.1 (by omega) with h1 | h1
          · left; omega
          · right; omega
    by_cases hu0_src : into G m u0 = 0
    · have adj : G.adj u0 r := edge u0 r hu0r
      have u0r : u0 ≠ r := fun q => G.irrefl u0 (q ▸ adj)
      have ou0 : 0 < outOf G m u0 := Nat.lt_of_lt_of_le hu0r (le_out m u0 r)
      have hcu0 := cap u0 ou0; rw [if_neg hu0y] at hcu0
      have hpairs : 1 ≤ A u0 / 2 + B u0 / 2 := by
        by_cases hb : 1 ≤ B u0
        · have := hcu0.2 hb; omega
        · rcases hcu0.1 (by omega) with h1 | h1 <;> omega
      by_cases ha2 : 2 ≤ A u0
      · exact hop0 adj ha2 (done0 (by simp [hop, u0r.symm]))
      · have hb2 : 2 ≤ B u0 := by omega
        exact lift1 hb2 (hop0 adj (by simp [addBoard, single]; omega)
          (done0 (by simp [hop, addBoard, single, u0r.symm])))
    obtain ⟨u_in, hu_in⟩ := of_into (Nat.pos_of_ne_zero hiny0)
    have hpos_up : 0 < upFlow m y u_in y := by
      classical dsimp only [upFlow]; rw [if_pos (Or.inl rfl)]; exact hu_in
    obtain ⟨v, w, hvw_up, hroot_up⟩ := src (upFlow m y) (upFlow_le m y) ⟨u_in, y, hpos_up⟩
    have hroot : into G m v = 0 := upFlow_source_is_source hvw_up hroot_up
    have hvw : 0 < m v w := Nat.lt_of_lt_of_le hvw_up (upFlow_le m y v w)
    have hcond : w = y ∨ PathTo m w y := by
      classical by_cases h : w = y ∨ PathTo m w y
      · exact h
      · simp [upFlow, h] at hvw_up
    have hpvy : PathTo m v y := by
      rcases hcond with rfl | q
      · exact .edge hvw
      · exact .step hvw q
    have hvy : v ≠ y := fun q => PathTo.irrefl src (q ▸ hpvy)
    have hvu0 : v ≠ u0 := fun q => hu0_src (q ▸ hroot)
    have ov_pos : 0 < outOf G m v := Nat.lt_of_lt_of_le hvw (le_out m v w)
    have hcv := cap v ov_pos; rw [if_neg hvy] at hcv
    by_cases hbv : 1 ≤ B v
    · have hbalv : 2 * outOf G m v + 1 ≤ A v + B v := by have := hcv.2 hbv; omega
      have hav : 1 ≤ A v := by
        apply Nat.pos_of_ne_zero; intro h0
        have := hpureB v hpvy h0; omega
      refine run_switchable_void_one y yr (k + 1) A B m e edge stop src occ ?_
        ⟨u0, hu0r, hu0y, hAu0⟩ (Or.inr ⟨v, hpvy, Or.inl ⟨hav, hbv, by omega⟩⟩)
      intro z hz
      by_cases zy : z = y
      · subst z; rw [if_pos rfl]; have := cap y hz; rw [if_pos rfl] at this; exact this
      · rw [if_neg zy]; have hcz := cap z hz; rw [if_neg zy] at hcz
        by_cases hbz : 1 ≤ B z
        · exact Or.inr (hcz.2 hbz)
        · rcases hcz.1 (by omega) with h1 | h1
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
    have hbv0 : B v = 0 := by omega
    have hav2 : 2 ≤ A v := by rcases hcv.1 hbv0 with h1 | h1 <;> omega
    have adj : G.adj v w := edge v w hvw
    have vw : v ≠ w := fun q => G.irrefl v (q ▸ adj)
    have eq1 := put_take hvw
    let m' := take m v w
    have le : ∀ a b, m' a b ≤ m a b := fun _ _ => Nat.sub_le _ _
    have hout : ∀ z, outOf G m z = outOf G m' z + if z = v then 1 else 0 := fun z => by
      have := out_put (G := G) m' v w z; rwa [eq1] at this
    have hin : ∀ z, into G m z = into G m' z + if z = w then 1 else 0 := fun z => by
      have := into_put (G := G) m' v w z; rwa [eq1] at this
    have hsz : size G m' = k := by
      have := size_put (G := G) m' v w; rw [eq1, e] at this; omega
    have hu0r' : 0 < m' u0 r := by
      simp only [m', take]; rw [if_neg (fun h => hvu0 h.1.symm)]; exact hu0r
    have hAu0' : 1 ≤ hop A v w u0 := by
      by_cases u0w : u0 = w
      · subst u0w; simp [hop, vw.symm]
      · simp [hop, hvu0.symm, u0w]; omega
    refine hop0 adj hav2 (ih (hop A v w) B m' hsz
      (fun a b h => edge a b (Nat.lt_of_lt_of_le h (le a b)))
      (fun b => by have := stop b; have := le r b; omega)
      (fun m'' hm => src m'' (fun a b => Nat.le_trans (hm a b) (le a b)))
      hBy0 ?_ ?_ ?_ ⟨u0, hu0r', hu0y, hAu0'⟩)
    · intro z hpzy' hA'0
      have hpzy : PathTo m z y := hpzy'.mono le
      by_cases zv : z = v
      · subst z; omega
      by_cases zw : z = w
      · subst z; simp [hop, vw.symm] at hA'0
      · simp [hop, zv, zw] at hA'0; exact hpureB z hpzy hA'0
    · intro u ur uy hinu'
      have hiu := hin u; have hou := hout u
      have hinu : 0 < into G m u := by omega
      have hocc_u := occ u ur uy hinu
      by_cases uv : u = v
      · subst u; omega
      have ou_eq : outOf G m u = outOf G m' u := by rw [hou, if_neg uv]; omega
      by_cases uw : u = w
      · subst u; rw [if_pos rfl] at hiu; simp [hop, vw.symm]; omega
      · rw [if_neg uw] at hiu; simp [hop, uv, uw]; omega
    · intro z hz
      have hoz := hout z; have hiz := hin z
      by_cases zv : z = v
      · subst z; rw [if_neg hvy]
        refine ⟨fun _ => Or.inl ?_, fun h => by omega⟩
        simp only [hop, if_true]; rw [if_pos rfl] at hoz
        rcases hcv.1 hbv0 with h1 | h1 <;> omega
      have oz_eq : outOf G m z = outOf G m' z := by rw [hoz, if_neg zv]; omega
      have hcz := cap z (by omega)
      by_cases zy : z = y
      · subst z; rw [if_pos rfl] at hcz ⊢
        by_cases yw : y = w
        · subst w; rw [if_pos rfl] at hiz; simp [hop, vw.symm]; omega
        · rw [if_neg yw] at hiz; simp [hop, hvy.symm, yw]; omega
      · rw [if_neg zy] at hcz ⊢
        by_cases zw : z = w
        · subst w; rw [if_pos rfl] at hiz
          refine ⟨fun hbz0 => ?_, fun hbz1 => ?_⟩
          · rcases hcz.1 hbz0 with h1 | h1
            · left; simp [hop, vw.symm]; omega
            · right; simp [hop, vw.symm]; omega
          · have := hcz.2 hbz1; simp [hop, vw.symm]; omega
        · rw [if_neg zw] at hiz; simp only [hop, if_neg zv, if_neg zw]
          refine ⟨fun hbz0 => ?_, fun hbz1 => ?_⟩
          · rcases hcz.1 hbz0 with h1 | h1
            · left; omega
            · right; omega
          · have := hcz.2 hbz1; omega

/-- Number of pure-A source sites (`v ≠ r, B v = 0, 3 ≤ A v`). -/
def pureASources (G : Graph V) (r : V) (A B : Board V) : Nat :=
  total G.verts (fun v => if v ≠ r ∧ B v = 0 ∧ 3 ≤ A v then 1 else 0)

/-- Number of pure-B source sites (`v ≠ r, A v = 0, 3 ≤ B v`). -/
def pureBSources (G : Graph V) (r : V) (A B : Board V) : Nat :=
  total G.verts (fun v => if v ≠ r ∧ A v = 0 ∧ 3 ≤ B v then 1 else 0)

/-- **Universal Pure-A / Pure-B Source-Dropping Theorem (all finite graphs):**
    If `|A| + |B| ≥ 2p`, `y` is the unique doubly empty site, `∀ u ∼ r, 1 ≤ A u`, and
    `(two A B)` LOSES at `(r, 0)`, then BOTH:
    - `p - G.order + 3 ≤ pureASources G r A B`
    - `p - G.order + 3 ≤ pureBSources G r A B`! -/
theorem one_void_D1_A_pure_sources_ge {p : Nat} {A B : Board V}
    (up : HasRootedUpper G r 1 p) (big : 2 * p ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hD1 : ∀ u, G.adj u r → 1 ≤ A u)
    {y : V} (huniq : ∀ v, Void r A B v → v = y) :
    p + 3 ≤ G.order + pureASources G r A B ∧
    p + 3 ≤ G.order + pureBSources G r A B := by
  obtain ⟨⟨v0, hv0⟩, _⟩ := hub_price up big bad
  have hy : Void r A B y := huniq v0 hv0 ▸ hv0
  have ra : A r = 0 := Classical.byContradiction fun h => bad (done0 (by omega))
  have br : B r = 0 := B_root_zero up big bad
  have hms := mass_shade (G := G) (B := B) ra
  have hvoid_one : mass G (voids r A B) = 1 := by
    unfold mass voids
    have heq : (fun v => if Void r A B v then 1 else 0) = (fun v => if v = y then 1 else 0) := by
      funext v
      by_cases hvy : v = y
      · subst hvy; simp [hy]
      · have hnv : ¬ Void r A B v := fun h => hvy (huniq v h)
        simp [hvy, hnv]
    rw [heq, total_ite_eq G.nodup (G.complete y)]
  have hocc : ∀ u, u ≠ r → u ≠ y → 1 ≤ A u + B u := fun u ur uy => by
    by_cases h0 : A u = 0 ∧ B u = 0
    · exact absurd (huniq u ⟨ur, h0⟩) uy
    · omega
  have hsh : ∀ u, u ≠ r → u ≠ y → shade r A B u + 1 = A u + B u := fun u ur uy => by
    have := hocc u ur uy; simp only [shade, if_neg ur]; omega
  constructor
  · apply Nat.le_of_not_gt; intro hlt
    let dropA : Board V := fun v => if v ≠ r ∧ B v = 0 ∧ 3 ≤ A v then 1 else 0
    let Cstar : Board V := fun v => shade r A B v - dropA v
    have hle_sh : leBoard Cstar (shade r A B) := fun v => Nat.sub_le _ _
    have hdrop_le : leBoard dropA (shade r A B) := fun v => by
      dsimp only [dropA, shade]
      by_cases h : v ≠ r ∧ B v = 0 ∧ 3 ≤ A v
      · rw [if_pos h, if_neg h.1]; omega
      · rw [if_neg h]; omega
    have hsum_C : addBoard Cstar dropA = shade r A B := by
      funext v; have := hdrop_le v; simp only [addBoard, Cstar]; omega
    have hmass_C : mass G Cstar + pureASources G r A B = mass G (shade r A B) := by
      have := mass_add G Cstar dropA; rw [hsum_C] at this; exact this.symm
    have hwin : Solves G Cstar r := up Cstar (by omega)
    obtain ⟨m, f, src⟩ := sourced_flow hwin
    have hcr : Cstar r = 0 := by have := hle_sh r; simp [shade] at this; omega
    have hinr : 0 < into G m r := by have := f.hit; omega
    obtain ⟨u0, hu0r⟩ := of_into hinr
    have hAu0 : 1 ≤ A u0 := hD1 u0 (f.adj u0 r hu0r)
    have hu0y : u0 ≠ y := fun q => by subst q; have := hy.2.1; omega
    apply bad
    refine run_one_void_pureB_upstream y hy.1 _ A B m rfl f.adj f.stop src hy.2.1 ?_
      (fun u ur uy _ => ⟨hocc u ur uy, by have := f.bal u ur; have := hle_sh u; have := hsh u ur uy; omega⟩)
      ?_ ⟨u0, hu0r, hu0y, hAu0⟩
    · intro v hpvy hBv0
      apply Nat.le_of_not_gt; intro h3
      have hvr : v ≠ r := fun q => by
        subst q; obtain ⟨b, hb⟩ := of_out (hpvy.out_pos (G := G)); have := f.stop b; omega
      have hstrict : Cstar v < shade r A B v := by
        have h3' : 3 ≤ A v := by omega
        have h1 : dropA v = 1 := by simp [dropA, hvr, hBv0, h3']
        have h2 : 1 ≤ shade r A B v := by simp [shade, hvr]; omega
        dsimp only [Cstar]; omega
      exact no_switchable_ancestor_one_D1_A bad hD1 hy huniq hle_sh f src hpvy (Or.inr (Or.inl hstrict))
    · intro v hv
      obtain ⟨b, hb⟩ := of_out hv
      have vr : v ≠ r := fun q => by subst q; have := f.stop b; omega
      have hbv := f.bal v vr; have hlev := hle_sh v
      by_cases vy : v = y
      · subst v; rw [if_pos rfl]
        have : shade r A B y = 0 := by simp [shade, hy.1, hy.2.1, hy.2.2]
        omega
      · rw [if_neg vy]; have := hsh v vr vy
        exact ⟨fun _ => Or.inr (by omega), fun _ => by omega⟩
  · apply Nat.le_of_not_gt; intro hlt
    let dropB : Board V := fun v => if v ≠ r ∧ A v = 0 ∧ 3 ≤ B v then 1 else 0
    let Cstar : Board V := fun v => shade r A B v - dropB v
    have hle_sh : leBoard Cstar (shade r A B) := fun v => Nat.sub_le _ _
    have hdrop_le : leBoard dropB (shade r A B) := fun v => by
      dsimp only [dropB, shade]
      by_cases h : v ≠ r ∧ A v = 0 ∧ 3 ≤ B v
      · rw [if_pos h, if_neg h.1]; omega
      · rw [if_neg h]; omega
    have hsum_C : addBoard Cstar dropB = shade r A B := by
      funext v; have := hdrop_le v; simp only [addBoard, Cstar]; omega
    have hmass_C : mass G Cstar + pureBSources G r A B = mass G (shade r A B) := by
      have := mass_add G Cstar dropB; rw [hsum_C] at this; exact this.symm
    have hwin : Solves G Cstar r := up Cstar (by omega)
    obtain ⟨m, f, src⟩ := sourced_flow hwin
    have hcr : Cstar r = 0 := by have := hle_sh r; simp [shade] at this; omega
    have hinr : 0 < into G m r := by have := f.hit; omega
    obtain ⟨u0, hu0r⟩ := of_into hinr
    have hAu0 : 1 ≤ A u0 := hD1 u0 (f.adj u0 r hu0r)
    have hu0y : u0 ≠ y := fun q => by subst q; have := hy.2.1; omega
    apply bad
    refine run_one_void_pureA_upstream y hy.1 _ A B m rfl f.adj f.stop src hy.2.2 ?_
      (fun u ur uy _ => ⟨hocc u ur uy, by have := f.bal u ur; have := hle_sh u; have := hsh u ur uy; omega⟩)
      ?_ ⟨u0, hu0r, hu0y, hAu0⟩
    · intro v hpvy hAv0
      apply Nat.le_of_not_gt; intro h3
      have hvr : v ≠ r := fun q => by
        subst q; obtain ⟨b, hb⟩ := of_out (hpvy.out_pos (G := G)); have := f.stop b; omega
      have hstrict : Cstar v < shade r A B v := by
        have h3' : 3 ≤ B v := by omega
        have h1 : dropB v = 1 := by simp [dropB, hvr, hAv0, h3']
        have h2 : 1 ≤ shade r A B v := by simp [shade, hvr]; omega
        dsimp only [Cstar]; omega
      exact no_switchable_ancestor_one_D1_A bad hD1 hy huniq hle_sh f src hpvy (Or.inr (Or.inl hstrict))
    · intro v hv
      obtain ⟨b, hb⟩ := of_out hv
      have vr : v ≠ r := fun q => by subst q; have := f.stop b; omega
      have hbv := f.bal v vr; have hlev := hle_sh v
      by_cases vy : v = y
      · subst v; rw [if_pos rfl]
        have : shade r A B y = 0 := by simp [shade, hy.1, hy.2.1, hy.2.2]
        omega
      · rw [if_neg vy]; have := hsh v vr vy
        exact ⟨fun _ => Or.inr (by omega), fun _ => by omega⟩

/-- **Corollary (`one_void_D1_A_no_win_le_10`):**
    Under the hypotheses of `one_void_D1_A_pure_sources_ge`, EVERY winning sub-board `W` inside
    `B + ⌊A/2⌋` MUST cost at least `11` (`11 ≤ mass G W`)! -/
theorem one_void_D1_A_no_win_le_10 {p : Nat} {A B W : Board V}
    (up : HasRootedUpper G r 1 p) (big : 2 * p ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hD1 : ∀ u, G.adj u r → 1 ≤ A u)
    {y : V} (huniq : ∀ v, Void r A B v → v = y)
    (leW : leBoard W (addBoard B (halfFloor A))) (hWwin : Solves G W r) :
    11 ≤ mass G W := by
  obtain ⟨⟨v0, hv0⟩, _⟩ := hub_price up big bad
  have hy : Void r A B y := huniq v0 hv0 ▸ hv0
  have hord := order_le up
  have hgap := gap_pos up bad big
  have hbr := B_root_zero up big bad
  obtain ⟨hPA, _⟩ := one_void_D1_A_pure_sources_ge up big bad hD1 huniq
  have hj : pureASources G r A B ≤ pairSum G A := by
    unfold pureASources pairSum
    apply total_le_total; intro v _
    split <;> omega
  have hev : pureASources G r A B + 2 ≤ evenCount G B := by
    have hle : total G.verts (fun v =>
        (if v ≠ r ∧ B v = 0 ∧ 3 ≤ A v then 1 else 0) +
        (if v = r then 1 else 0) + (if v = y then 1 else 0)) ≤ evenCount G B := by
      unfold evenCount
      apply total_le_total; intro v _
      by_cases vr : v = r
      · subst vr; simp [hbr, hy.1.symm]
      by_cases vy : v = y
      · subst vy; simp [hy.1, hy.2.1, hy.2.2]
      · simp only [vr, vy, ite_false, Nat.add_zero]
        by_cases h : v ≠ r ∧ B v = 0 ∧ 3 ≤ A v
        · rw [if_pos h, if_pos (by omega)]; exact Nat.le_refl _
        · rw [if_neg h]; omega
    rw [total_add, total_add, total_ite_eq G.nodup (G.complete r),
        total_ite_eq G.nodup (G.complete y)] at hle
    exact hle
  have heo := evenCount_add_oddCount G B
  have hpb := pairs_bound up bad hgap leW hWwin
  omega

/-! ## 5. Multi-Void `D_1`-Propagation Theorem (Arbitrary `|Void|`, All Finite Graphs!) -/

/-- **Multi-Void `D_1`-Propagation Theorem (all finite graphs):**
    Suppose every void of `(A, B)` is adjacent to `r` (`V₀ ⊆ D_1`), and `|P_B| ≤ δ + |V₀| + 1`.
    Let `C* = shade - 1_{P_B}` (mass `≥ p`). Then `C*` wins in `G` via an acyclic flow `M` with
    NO void sending arcs anywhere except `r`, and if `(two A B)` LOSES at `(r, 0)`:
    1. Every arc `w → r` of `M` MUST come from a void `w ∈ V₀` (`Void r A B w`),
    2. Every such void `w` is tight (`into G M w = 2 * outOf G M w`), AND
    3. If `outOf G M w = 1` (so `into G M w = 2`), NO TWO distinct predecessors `u₁ ≠ u₂` of `w`
       in `M` can BOTH satisfy `1 ≤ A uᵢ ∨ (A uᵢ = 0 ∧ 3 ≤ B uᵢ)`! -/
theorem multi_void_D1_prop {p : Nat} {A B : Board V}
    (up : HasRootedUpper G r 1 p) (big : 2 * p ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r, 0))
    (hV_D1 : ∀ v, Void r A B v → G.adj v r)
    (hPB_le : G.order + pureBSources G r A B ≤ p + mass G (voids r A B) + 1) :
    ∃ M : Arcs V, Flow G r (fun v => shade r A B v -
        if v ≠ r ∧ A v = 0 ∧ 3 ≤ B v then 1 else 0) M ∧ Sourced G M ∧
      (∀ y z, Void r A B y → 0 < M y z → z = r) ∧
      (∀ w, 0 < M w r →
        Void r A B w ∧ into G M w = 2 * outOf G M w ∧
        (outOf G M w = 1 → ∀ u₁ u₂, u₁ ≠ u₂ → 0 < M u₁ w → 0 < M u₂ w →
          ¬ ((1 ≤ A u₁ ∨ (A u₁ = 0 ∧ 3 ≤ B u₁)) ∧ (1 ≤ A u₂ ∨ (A u₂ = 0 ∧ 3 ≤ B u₂))))) := by
  classical
  have ra : A r = 0 := Classical.byContradiction fun h => bad (done0 (by omega))
  have br : B r = 0 := B_root_zero up big bad
  have hms := mass_shade (G := G) (B := B) ra
  let dropB : Board V := fun v => if v ≠ r ∧ A v = 0 ∧ 3 ≤ B v then 1 else 0
  let Cstar : Board V := fun v => shade r A B v - dropB v
  have hdrop_le : leBoard dropB (shade r A B) := fun v => by
    dsimp only [dropB, shade]
    by_cases h : v ≠ r ∧ A v = 0 ∧ 3 ≤ B v
    · rw [if_pos h, if_neg h.1]; omega
    · rw [if_neg h]; omega
  have hsum_C : addBoard Cstar dropB = shade r A B := by
    funext v; have := hdrop_le v; simp only [addBoard, Cstar]; omega
  have hmass_C : mass G Cstar + pureBSources G r A B = mass G (shade r A B) := by
    have := mass_add G Cstar dropB; rw [hsum_C] at this; exact this.symm
  have hwin : Solves G Cstar r := up Cstar (by omega)
  obtain ⟨M0, f0, src0⟩ := sourced_flow hwin
  have hex_clean : ∃ M : Arcs V, Flow G r Cstar M ∧ Sourced G M ∧
      ∀ y z, Void r A B y → 0 < M y z → z = r := by
    by_cases hhas : ∃ y, Void r A B y ∧ 0 < outOf G M0 y
    · let anc (x : V) : Nat := total G.verts (fun z => if PathTo M0 z x then 1 else 0)
      have hex_min : ∀ (n : Nat) (y : V), anc y = n → Void r A B y → 0 < outOf G M0 y →
          ∃ y0, Void r A B y0 ∧ 0 < outOf G M0 y0 ∧ ∀ z, PathTo M0 z y0 → ¬ Void r A B z := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro y hanc hy hoy
          by_cases hup : ∃ z, PathTo M0 z y ∧ Void r A B z
          · obtain ⟨z, hpzy, hz⟩ := hup
            have hlt : anc z < anc y := by
              refine total_lt (fun q _ => ?_) (G.complete z) ?_
              · by_cases h : PathTo M0 q z
                · rw [if_pos h, if_pos (h.trans hpzy)]; exact Nat.le_refl _
                · rw [if_neg h]; omega
              · rw [if_neg (fun h => PathTo.irrefl src0 h), if_pos hpzy]; omega
            exact ih _ (hanc ▸ hlt) z rfl hz (hpzy.out_pos (G := G))
          · exact ⟨y, hy, hoy, fun z hp hz => hup ⟨z, hp, hz⟩⟩
      obtain ⟨y1, hy1, hoy1⟩ := hhas
      obtain ⟨y0, hy0, hoy0, hno_upV⟩ := hex_min _ y1 rfl hy1 hoy1
      let M : Arcs V := put (upFlow M0 y0) y0 r
      have hM_out : ∀ x, outOf G M x = outOf G (upFlow M0 y0) x + if x = y0 then 1 else 0 :=
        out_put (upFlow M0 y0) y0 r
      have hM_in : ∀ x, into G M x = into G (upFlow M0 y0) x + if x = r then 1 else 0 :=
        into_put (upFlow M0 y0) y0 r
      have hup_out_le : ∀ x, outOf G (upFlow M0 y0) x ≤ outOf G M0 x := fun x =>
        total_le_total fun b _ => upFlow_le M0 y0 x b
      have hup_out_y0 : outOf G (upFlow M0 y0) y0 = 0 :=
        total_zero_of_all_zero fun b _ => by
          dsimp only [upFlow]
          by_cases h : b = y0 ∨ PathTo M0 b y0
          · rw [if_pos h]
            apply Nat.eq_zero_of_not_pos; intro hp
            rcases h with rfl | q
            · exact PathTo.irrefl src0 (.edge hp)
            · exact PathTo.irrefl src0 (.step hp q)
          · rw [if_neg h]
      have hup_in_y0 : into G (upFlow M0 y0) y0 = into G M0 y0 := by
        unfold into; refine total_congr fun u _ => by dsimp only [upFlow]; rw [if_pos (Or.inl rfl)]
      have hup_in_up : ∀ x, PathTo M0 x y0 → into G (upFlow M0 y0) x = into G M0 x := by
        intro x hpx
        unfold into; refine total_congr fun u _ => by dsimp only [upFlow]; rw [if_pos (Or.inr hpx)]
      have hM_flow : Flow G r Cstar M := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a b hab
          unfold M put at hab
          by_cases q : a = y0 ∧ b = r
          · rw [q.1, q.2]; exact hV_D1 y0 hy0
          · rw [if_neg q] at hab
            exact f0.adj a b (Nat.lt_of_lt_of_le (by omega) (upFlow_le M0 y0 a b))
        · intro b
          have h1 := f0.stop b; have h2 := upFlow_le M0 y0 r b
          dsimp only [M, put]; rw [if_neg fun q => hy0.1 q.1.symm]; omega
        · rw [hM_in r, if_pos rfl]; omega
        · intro v vr
          rw [hM_out v, hM_in v, if_neg vr]
          by_cases vy0 : v = y0
          · subst v; rw [if_pos rfl, hup_out_y0, hup_in_y0]
            have := f0.bal y0 hy0.1; omega
          · rw [if_neg vy0]
            by_cases hov0 : outOf G (upFlow M0 y0) v = 0
            · omega
            · obtain ⟨b, hb⟩ := of_out (Nat.pos_of_ne_zero hov0)
              have hcond : b = y0 ∨ PathTo M0 b y0 := by
                by_cases h : b = y0 ∨ PathTo M0 b y0
                · exact h
                · simp [upFlow, h] at hb
              have hmb : 0 < M0 v b := Nat.lt_of_lt_of_le hb (upFlow_le M0 y0 v b)
              have hpv : PathTo M0 v y0 := by
                rcases hcond with rfl | q
                · exact .edge hmb
                · exact .step hmb q
              rw [hup_in_up v hpv]
              have := f0.bal v vr; have := hup_out_le v; omega
      have hM_src : Sourced G M := by
        intro m' hm' ⟨a, b, hab⟩
        let m'' : Arcs V := fun x z => if x = y0 ∧ z = r then 0 else m' x z
        have hm''_le : ∀ x z, m'' x z ≤ M0 x z := fun x z => by
          dsimp only [m'']; split
          · omega
          · next h =>
            have := hm' x z; dsimp only [M, put] at this; rw [if_neg h] at this
            exact Nat.le_trans (by omega) (upFlow_le M0 y0 x z)
        by_cases hsome : ∃ x z, 0 < m'' x z
        · obtain ⟨x, z, hxz, hroot⟩ := src0 m'' hm''_le hsome
          have hne : ¬ (x = y0 ∧ z = r) := fun q => by simp [m'', q] at hxz
          have hpos' : 0 < m' x z := by simp [m'', hne] at hxz; exact hxz
          have hxr : x ≠ r := fun q => by
            subst x; have := f0.stop z; have := hm''_le r z; omega
          refine ⟨x, z, hpos', ?_⟩
          have heq_in : into G m' x = into G m'' x := by
            unfold into; refine total_congr fun u _ => by simp [m'', hxr]
          rw [heq_in]; exact hroot
        · have ha_y0 : a = y0 ∧ b = r := by
            by_cases q : a = y0 ∧ b = r
            · exact q
            · exact (hsome ⟨a, b, by simp [m'', q]; exact hab⟩).elim
          refine ⟨y0, r, ha_y0.1 ▸ ha_y0.2 ▸ hab, ?_⟩
          unfold into; refine total_zero_of_all_zero fun u _ => ?_
          apply Nat.eq_zero_of_not_pos; intro hp
          have hne : ¬ (u = y0 ∧ y0 = r) := fun q => hy0.1 q.2
          exact hsome ⟨u, y0, by simp [m'', hne]; exact hp⟩
      refine ⟨M, hM_flow, hM_src, fun y z hy hpos => ?_⟩
      unfold M put at hpos
      by_cases q : y = y0 ∧ z = r
      · exact q.2
      · rw [if_neg q] at hpos
        have hcond : z = y0 ∨ PathTo M0 z y0 := by
          by_cases h : z = y0 ∨ PathTo M0 z y0
          · exact h
          · simp [upFlow, h] at hpos
        have hmz : 0 < M0 y z := Nat.lt_of_lt_of_le (by omega) (upFlow_le M0 y0 y z)
        have hpy : PathTo M0 y y0 := by
          rcases hcond with rfl | p
          · exact .edge hmz
          · exact .step hmz p
        exact (hno_upV y hpy hy).elim
    · exact ⟨M0, f0, src0, fun y z hy hpos =>
        (hhas ⟨y, hy, Nat.lt_of_lt_of_le hpos (le_out M0 y z)⟩).elim⟩
  obtain ⟨M, fM, srcM, hVonly⟩ := hex_clean
  have hM_AB : ∀ v, v ≠ r → 2 * outOf G M v ≤ A v + B v + into G M v := fun v vr => by
    have h1 := fM.bal v vr; have h2 : Cstar v ≤ A v + B v := by
      dsimp only [Cstar, shade]; rw [if_neg vr]; omega
    omega
  have hsh_nonV : ∀ v, v ≠ r → ¬ Void r A B v → shade r A B v + 1 = A v + B v := fun v vr hnV => by
    have hocc : 1 ≤ A v + B v := by
      unfold Void at hnV; by_cases h0 : A v = 0 ∧ B v = 0
      · exact absurd ⟨vr, h0⟩ hnV
      · omega
    simp only [shade, if_neg vr]; omega
  have trim_to_w : ∀ (w : V), 0 < M w r →
      ∃ N : Arcs V, Flow G r Cstar N ∧ Sourced G N ∧
        (∀ a b, N a b ≤ M a b) ∧
        (∀ y, Void r A B y → y ≠ w → outOf G N y = 0) ∧
        (outOf G N w = 1 ∧ N w r = 1) ∧
        into G N w = into G M w ∧
        (∀ u, N u w = M u w) := by
    intro w hwr
    have hwr_ne : w ≠ r := fun q => by subst w; have := fM.stop r; omega
    let N : Arcs V := put (upFlow M w) w r
    have hN_le : ∀ a b, N a b ≤ M a b := fun a b => by
      dsimp only [N, put, upFlow]
      by_cases q : a = w ∧ b = r
      · rw [if_pos q]
        have hnot : ¬ (r = w ∨ PathTo M r w) := by
          rintro (h | p)
          · exact hwr_ne h.symm
          · obtain ⟨z, hz⟩ := of_out (p.out_pos (G := G)); have := fM.stop z; omega
        rw [q.1, q.2, if_neg hnot]; omega
      · rw [if_neg q]; split <;> omega
    have hup_out_w : outOf G (upFlow M w) w = 0 :=
      total_zero_of_all_zero fun b _ => by
        dsimp only [upFlow]
        by_cases h : b = w ∨ PathTo M b w
        · rw [if_pos h]
          apply Nat.eq_zero_of_not_pos; intro hp
          rcases h with rfl | q
          · exact PathTo.irrefl srcM (.edge hp)
          · exact PathTo.irrefl srcM (.step hp q)
        · rw [if_neg h]
    have hN_out : ∀ x, outOf G N x = outOf G (upFlow M w) x + if x = w then 1 else 0 :=
      out_put (upFlow M w) w r
    have hN_in : ∀ x, into G N x = into G (upFlow M w) x + if x = r then 1 else 0 :=
      into_put (upFlow M w) w r
    have hup_in_w : into G (upFlow M w) w = into G M w := by
      unfold into; refine total_congr fun u _ => by dsimp only [upFlow]; rw [if_pos (Or.inl rfl)]
    have hup_in_up : ∀ x, PathTo M x w → into G (upFlow M w) x = into G M x := fun x hpx => by
      unfold into; refine total_congr fun u _ => by dsimp only [upFlow]; rw [if_pos (Or.inr hpx)]
    have hN_flow : Flow G r Cstar N := by
      refine ⟨fun a b h => fM.adj a b (Nat.lt_of_lt_of_le h (hN_le a b)),
        fun b => by have := fM.stop b; have := hN_le r b; omega,
        by rw [hN_in r, if_pos rfl]; omega, fun v vr => ?_⟩
      rw [hN_out v, hN_in v, if_neg vr]
      by_cases vw : v = w
      · subst v; rw [if_pos rfl, hup_out_w, hup_in_w]
        have := fM.bal w hwr_ne; have := le_out (G := G) M w r; omega
      · rw [if_neg vw]
        by_cases hov0 : outOf G (upFlow M w) v = 0
        · omega
        · obtain ⟨b, hb⟩ := of_out (Nat.pos_of_ne_zero hov0)
          have hcond : b = w ∨ PathTo M b w := by
            by_cases h : b = w ∨ PathTo M b w
            · exact h
            · simp [upFlow, h] at hb
          have hmb : 0 < M v b := Nat.lt_of_lt_of_le hb (upFlow_le M w v b)
          have hpv : PathTo M v w := by
            rcases hcond with rfl | q
            · exact .edge hmb
            · exact .step hmb q
          rw [hup_in_up v hpv]
          have := fM.bal v vr
          have hle_o : outOf G (upFlow M w) v ≤ outOf G M v :=
            total_le_total fun z _ => upFlow_le M w v z
          omega
    refine ⟨N, hN_flow, fun m' hm => srcM m' (fun a b => Nat.le_trans (hm a b) (hN_le a b)),
      hN_le, ?_, ?_, by rw [hN_in w, if_neg hwr_ne, hup_in_w]; omega, ?_⟩
    · intro y hy yw
      rw [hN_out y, if_neg yw]
      apply total_zero_of_all_zero; intro b _
      dsimp only [upFlow]
      by_cases h : b = w ∨ PathTo M b w
      · rw [if_pos h]
        apply Nat.eq_zero_of_not_pos; intro hp
        have hbr := hVonly y b hy hp
        subst hbr
        rcases h with h1 | p
        · exact hwr_ne h1.symm
        · obtain ⟨z, hz⟩ := of_out (p.out_pos (G := G)); have := fM.stop z; omega
      · rw [if_neg h]
    · refine ⟨by rw [hN_out w, if_pos rfl, hup_out_w], ?_⟩
      dsimp only [N, put, upFlow]
      have hnot : ¬ (r = w ∨ PathTo M r w) := by
        rintro (h | p)
        · exact hwr_ne h.symm
        · obtain ⟨z, hz⟩ := of_out (p.out_pos (G := G)); have := fM.stop z; omega
      rw [if_neg hnot, if_pos ⟨rfl, rfl⟩]
    · intro u
      dsimp only [N, put, upFlow]
      rw [if_pos (Or.inl rfl), if_neg fun q => hwr_ne q.2]; omega
  refine ⟨M, fM, srcM, hVonly, fun w hwr => ?_⟩
  have hwr_ne : w ≠ r := fun q => by subst w; have := fM.stop r; omega
  obtain ⟨N, fN, srcN, hN_le, hN_noV, ⟨hN_outw, hN_wr⟩, hN_inw, hN_uw⟩ := trim_to_w w hwr
  have hN_AB : ∀ v, v ≠ r → 2 * outOf G N v ≤ A v + B v + into G N v := fun v vr => by
    have h1 := fN.bal v vr; have h2 : Cstar v ≤ A v + B v := by
      dsimp only [Cstar, shade]; rw [if_neg vr]; omega
    omega
  -- Helper: if `N` has `¬ P` everywhere (i.e. `w` itself has slack `2 * out N w + 1 ≤ A w + B w + in N w`)
  -- and we have a `pref` putting `1 ≤ m0 w r`, then `bad` is contradicted!
  have win_from_slack_w : (2 * outOf G N w + 1 ≤ A w + B w + into G N w) →
      (∃ pref : V → V, ∀ m0 m1 : Arcs V,
        (∀ a b, m0 a b + m1 a b = N a b) →
        (∀ v, v ≠ r →
          outOf G m0 v = min (outOf G N v)
            ((A v + (A v + B v + into G N v - 2 * outOf G N v) + into G m0 v) / 2) ∧
          m0 v (pref v) = min (outOf G m0 v) (N v (pref v))) →
        1 ≤ m0 w r) → False := by
    intro hsl_w ⟨pref, hpref⟩
    have hslackN : ∀ v, v ≠ r → ¬ False → 0 < outOf G N v →
        2 * outOf G N v + 1 ≤ A v + B v + into G N v := by
      intro v vr _ hov
      by_cases vw : v = w
      · subst v; exact hsl_w
      have hnV : ¬ Void r A B v := fun hV => by have := hN_noV v hV vw; omega
      have h1 := fN.bal v vr; have h2 := hsh_nonV v vr hnV
      have h3 : Cstar v ≤ shade r A B v := Nat.sub_le _ _
      omega
    obtain ⟨m0, m1, hsum, hm0_out, hm0_bal, _⟩ :=
      greedy_layer0_split (A := A) (B := B) fN.stop srcN hN_AB
        (fun _ => False) (fun h => h) pref hslackN
    have hm0_wr : 1 ≤ m0 w r := hpref m0 m1 hsum fun v vr => hm0_out v vr (fun h => h)
    have hin0_r : 1 ≤ into G m0 r := Nat.le_trans hm0_wr (le_into m0 w r)
    apply bad
    refine solves_of_biFlow (m0 := m0) (m1 := m1) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b h; exact fN.adj a b (by have := hsum a b; omega)
    · intro a b h; exact fN.adj a b (by have := hsum a b; omega)
    · intro b; have := fN.stop b; have := hsum r b; omega
    · intro b; have := fN.stop b; have := hsum r b; omega
    · omega
    · intro v vr; exact (hm0_bal v vr (fun h => h)).1
    · intro v vr; exact (hm0_bal v vr (fun h => h)).2
  -- First prove `Void r A B w`!
  have hVw : Void r A B w := by
    apply Classical.byContradiction; intro hnwV
    have hshw := hsh_nonV w hwr_ne hnwV
    have hbalw := fN.bal w hwr_ne
    have hle_cw : Cstar w ≤ shade r A B w := Nat.sub_le _ _
    have hsl_w : 2 * outOf G N w + 1 ≤ A w + B w + into G N w := by omega
    -- or note `upFlow M w` equals `N` on all ancestors of `w`, so `chain_pref w r` ALREADY works on `N`!
    -- Actually `outOf G N v` might be `< outOf G M v`, which only INCREASES `σ`!
    -- Even cleaner: inline the 15-line `chain_pref_N` for `N` directly (reusing `hN_noV`)!
    have hchain_N : ∀ (u0 tgt0 : V), ¬ Void r A B u0 → 0 < N u0 tgt0 →
        ∃ pref : V → V, ∀ m0 m1 : Arcs V,
          (∀ a b, m0 a b + m1 a b = N a b) →
          (∀ v, v ≠ r →
            outOf G m0 v = min (outOf G N v)
              ((A v + (A v + B v + into G N v - 2 * outOf G N v) + into G m0 v) / 2) ∧
            m0 v (pref v) = min (outOf G m0 v) (N v (pref v))) →
          1 ≤ m0 u0 tgt0 := by
      let ancN (x : V) : Nat := total G.verts (fun z => if PathTo N z x then 1 else 0)
      have auxN : ∀ (n : Nat) (u0 tgt0 : V), ancN u0 = n → ¬ Void r A B u0 → 0 < N u0 tgt0 →
          ∃ pref : V → V, ∀ m0 m1 : Arcs V,
            (∀ a b, m0 a b + m1 a b = N a b) →
            (∀ v, (v = u0 ∨ PathTo N v u0) → v ≠ r →
              outOf G m0 v = min (outOf G N v)
                ((A v + (A v + B v + into G N v - 2 * outOf G N v) + into G m0 v) / 2) ∧
              m0 v (pref v) = min (outOf G m0 v) (N v (pref v))) →
            1 ≤ m0 u0 tgt0 := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro u0 tgt0 hanc hnuV0 hu0tgt
          have hu0r : u0 ≠ r := fun q => by subst q; have := fN.stop tgt0; omega
          have hou0 : 0 < outOf G N u0 := Nat.lt_of_lt_of_le hu0tgt (le_out N u0 tgt0)
          have hsh0 := hsh_nonV u0 hu0r hnuV0
          have hbal0 := fN.bal u0 hu0r
          by_cases hgood : 1 ≤ A u0 ∨ dropB u0 = 1
          · refine ⟨fun _ => tgt0, fun m0 m1 _ hm0 => ?_⟩
            have ⟨h1, h2⟩ := hm0 u0 (Or.inl rfl) hu0r
            dsimp only at h2
            have hle_c : Cstar u0 ≤ shade r A B u0 := Nat.sub_le _ _
            have hdl := hdrop_le u0
            dsimp only [Cstar] at hbal0
            rcases hgood with hA | hD <;> omega
          · have hAu0 : A u0 = 0 := by omega
            have hBu0 : B u0 ≤ 2 := by
              apply Nat.le_of_not_gt; intro h3
              have h3' : 3 ≤ B u0 := by omega
              have : dropB u0 = 1 := by simp [dropB, hu0r, hAu0, h3']
              omega
            have hCu0 : Cstar u0 ≤ 1 := by dsimp only [Cstar, shade]; rw [if_neg hu0r]; omega
            have hinu0 : 0 < into G N u0 := by omega
            obtain ⟨u1, hu10⟩ := of_into hinu0
            have hnuV1 : ¬ Void r A B u1 := fun hV =>
              hu0r (hVonly u1 u0 hV (Nat.lt_of_lt_of_le hu10 (hN_le u1 u0)))
            have hlt : ancN u1 < ancN u0 := by
              refine total_lt (fun z _ => ?_) (G.complete u1) ?_
              · by_cases h : PathTo N z u1
                · rw [if_pos h, if_pos (h.trans (.edge hu10))]; exact Nat.le_refl _
                · rw [if_neg h]; omega
              · rw [if_neg (fun h => PathTo.irrefl srcN h), if_pos (.edge hu10)]; omega
            obtain ⟨pref1, hpref1⟩ := ih _ (hanc ▸ hlt) u1 u0 rfl hnuV1 hu10
            refine ⟨fun v => if v = u0 then tgt0 else pref1 v, fun m0 m1 hsum hm0 => ?_⟩
            have h1_m0 : 1 ≤ m0 u1 u0 := by
              refine hpref1 m0 m1 hsum fun v hv hvr => ?_
              have hvu0 : v ≠ u0 := fun q => by
                subst q; rcases hv with rfl | p
                · exact PathTo.irrefl srcN (.edge hu10)
                · exact PathTo.irrefl srcN (p.trans (.edge hu10))
              have hv_anc : v = u0 ∨ PathTo N v u0 := Or.inr (by
                rcases hv with rfl | p
                · exact .edge hu10
                · exact p.trans (.edge hu10))
              simpa only [if_neg hvu0] using hm0 v hv_anc hvr
            have hin0_u0 : 1 ≤ into G m0 u0 := Nat.le_trans h1_m0 (le_into m0 u1 u0)
            have ⟨h1, h2⟩ := hm0 u0 (Or.inl rfl) hu0r
            simp only [if_true] at h2
            have hle_c : Cstar u0 ≤ shade r A B u0 := Nat.sub_le _ _
            omega
      intro u0 tgt0 h1 h2
      obtain ⟨pref, hpref⟩ := auxN _ u0 tgt0 rfl h1 h2
      exact ⟨pref, fun m0 m1 hsum hm0 => hpref m0 m1 hsum fun v _ vr => hm0 v vr⟩
    obtain ⟨pref, hpref⟩ := hchain_N w r hnwV (by omega)
    exact win_from_slack_w hsl_w ⟨pref, hpref⟩
  -- Now `Void r A B w`! Next prove `into G M w = 2 * outOf G M w`!
  have htight_w : into G M w = 2 * outOf G M w := by
    have hbal_w := fM.bal w hwr_ne
    have hCw : Cstar w = 0 := by
      dsimp only [Cstar, shade]; rw [if_neg hwr_ne, hVw.2.1, hVw.2.2]; omega
    have hge : 2 * outOf G M w ≤ into G M w := by omega
    apply Nat.le_antisymm _ hge
    apply Nat.le_of_not_gt; intro hgt
    -- `into G N w = into G M w ≥ 2 * outOf G M w + 1 ≥ 3 = 2 * outOf G N w + 1`, so `w` HAS SLACK in `N`!
    have hou_M : 1 ≤ outOf G M w := Nat.le_trans hwr (le_out M w r)
    have hsl_w : 2 * outOf G N w + 1 ≤ A w + B w + into G N w := by omega
    have hin_w_pos : 0 < into G N w := by omega
    obtain ⟨u_in, hu_in⟩ := of_into hin_w_pos
    have hnuV_in : ¬ Void r A B u_in := fun hV =>
      hwr_ne (hVonly u_in w hV (Nat.lt_of_lt_of_le hu_in (hN_le u_in w)))
    -- Route a Layer-0 chain from a source to `u_in → w`, and set `pref w = r`!
    let ancN (x : V) : Nat := total G.verts (fun z => if PathTo N z x then 1 else 0)
    have auxN : ∀ (n : Nat) (u0 tgt0 : V), ancN u0 = n → ¬ Void r A B u0 → 0 < N u0 tgt0 →
        ∃ pref : V → V, ∀ m0 m1 : Arcs V,
          (∀ a b, m0 a b + m1 a b = N a b) →
          (∀ v, (v = u0 ∨ PathTo N v u0) → v ≠ r →
            outOf G m0 v = min (outOf G N v)
              ((A v + (A v + B v + into G N v - 2 * outOf G N v) + into G m0 v) / 2) ∧
            m0 v (pref v) = min (outOf G m0 v) (N v (pref v))) →
          1 ≤ m0 u0 tgt0 := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro u0 tgt0 hanc hnuV0 hu0tgt
        have hu0r : u0 ≠ r := fun q => by subst q; have := fN.stop tgt0; omega
        have hou0 : 0 < outOf G N u0 := Nat.lt_of_lt_of_le hu0tgt (le_out N u0 tgt0)
        have hsh0 := hsh_nonV u0 hu0r hnuV0
        have hbal0 := fN.bal u0 hu0r
        by_cases hgood : 1 ≤ A u0 ∨ dropB u0 = 1
        · refine ⟨fun _ => tgt0, fun m0 m1 _ hm0 => ?_⟩
          have ⟨h1, h2⟩ := hm0 u0 (Or.inl rfl) hu0r
          dsimp only at h2
          have hle_c : Cstar u0 ≤ shade r A B u0 := Nat.sub_le _ _
          have hdl := hdrop_le u0
          dsimp only [Cstar] at hbal0
          rcases hgood with hA | hD <;> omega
        · have hAu0 : A u0 = 0 := by omega
          have hBu0 : B u0 ≤ 2 := by
            apply Nat.le_of_not_gt; intro h3
            have h3' : 3 ≤ B u0 := by omega
            have : dropB u0 = 1 := by simp [dropB, hu0r, hAu0, h3']
            omega
          have hCu0 : Cstar u0 ≤ 1 := by dsimp only [Cstar, shade]; rw [if_neg hu0r]; omega
          have hinu0 : 0 < into G N u0 := by omega
          obtain ⟨u1, hu10⟩ := of_into hinu0
          have hnuV1 : ¬ Void r A B u1 := fun hV =>
            hu0r (hVonly u1 u0 hV (Nat.lt_of_lt_of_le hu10 (hN_le u1 u0)))
          have hlt : ancN u1 < ancN u0 := by
            refine total_lt (fun z _ => ?_) (G.complete u1) ?_
            · by_cases h : PathTo N z u1
              · rw [if_pos h, if_pos (h.trans (.edge hu10))]; exact Nat.le_refl _
              · rw [if_neg h]; omega
            · rw [if_neg (fun h => PathTo.irrefl srcN h), if_pos (.edge hu10)]; omega
          obtain ⟨pref1, hpref1⟩ := ih _ (hanc ▸ hlt) u1 u0 rfl hnuV1 hu10
          refine ⟨fun v => if v = u0 then tgt0 else pref1 v, fun m0 m1 hsum hm0 => ?_⟩
          have h1_m0 : 1 ≤ m0 u1 u0 := by
            refine hpref1 m0 m1 hsum fun v hv hvr => ?_
            have hvu0 : v ≠ u0 := fun q => by
              subst q; rcases hv with rfl | p
              · exact PathTo.irrefl srcN (.edge hu10)
              · exact PathTo.irrefl srcN (p.trans (.edge hu10))
            have hv_anc : v = u0 ∨ PathTo N v u0 := Or.inr (by
              rcases hv with rfl | p
              · exact .edge hu10
              · exact p.trans (.edge hu10))
            simpa only [if_neg hvu0] using hm0 v hv_anc hvr
          have hin0_u0 : 1 ≤ into G m0 u0 := Nat.le_trans h1_m0 (le_into m0 u1 u0)
          have ⟨h1, h2⟩ := hm0 u0 (Or.inl rfl) hu0r
          simp only [if_true] at h2
          have hle_c : Cstar u0 ≤ shade r A B u0 := Nat.sub_le _ _
          omega
    obtain ⟨pref1, hpref1⟩ := auxN _ u_in w rfl hnuV_in hu_in
    refine win_from_slack_w hsl_w ⟨fun v => if v = w then r else pref1 v, fun m0 m1 hsum hm0 => ?_⟩
    have h1_in : 1 ≤ m0 u_in w := by
      refine hpref1 m0 m1 hsum fun v hv hvr => ?_
      have hvw : v ≠ w := fun q => by
        subst q; rcases hv with rfl | p
        · exact PathTo.irrefl srcN (.edge hu_in)
        · exact PathTo.irrefl srcN (p.trans (.edge hu_in))
      simpa only [if_neg hvw] using hm0 v hvr
    have hin0_w : 1 ≤ into G m0 w := Nat.le_trans h1_in (le_into m0 u_in w)
    have ⟨h1, h2⟩ := hm0 w hwr_ne
    simp only [if_true] at h2
    omega
  -- Finally, prove part 3: when `outOf G M w = 1`, no two distinct good predecessors `u₁ ≠ u₂` feed `w`!
  refine ⟨hVw, htight_w, fun hout1 u1 u2 hne hu1w hu2w ⟨hg1, hg2⟩ => ?_⟩
  have hu1_N : 0 < N u1 w := by rw [hN_uw]; exact hu1w
  have hu2_N : 0 < N u2 w := by rw [hN_uw]; exact hu2w
  have hu1r : u1 ≠ r := fun q => by subst q; have := fN.stop w; omega
  have hu2r : u2 ≠ r := fun q => by subst q; have := fN.stop w; omega
  have hnu1V : ¬ Void r A B u1 := fun hV => hwr_ne (hVonly u1 w hV hu1w)
  have hnu2V : ¬ Void r A B u2 := fun hV => hwr_ne (hVonly u2 w hV hu2w)
  have hu1w_ne : u1 ≠ w := fun q => hnu1V (q ▸ hVw)
  have hu2w_ne : u2 ≠ w := fun q => hnu2V (q ▸ hVw)
  -- Apply `greedy_layer0_split` to `N` with `P v := v = w` and `pref _ := w`!
  have hslackN : ∀ v, v ≠ r → ¬ (v = w) → 0 < outOf G N v →
      2 * outOf G N v + 1 ≤ A v + B v + into G N v := by
    intro v vr hvw hov
    have hnV : ¬ Void r A B v := fun hV => by have := hN_noV v hV hvw; omega
    have h1 := fN.bal v vr; have h2 := hsh_nonV v vr hnV
    have h3 : Cstar v ≤ shade r A B v := Nat.sub_le _ _
    omega
  obtain ⟨m0, m1, hsum, hm0_out, hm0_bal, hm0_P⟩ :=
    greedy_layer0_split (A := A) (B := B) fN.stop srcN hN_AB
      (fun v => v = w) hwr_ne.symm (fun _ => w) hslackN
  -- Both `u1` and `u2` send `≥ 1` Layer-0 arc directly to `w`!
  have hm0_u1 : 1 ≤ m0 u1 w := by
    have ⟨h1, h2⟩ := hm0_out u1 hu1r hu1w_ne
    have hou1 : 0 < outOf G N u1 := Nat.lt_of_lt_of_le hu1_N (le_out N u1 w)
    have hsh1 := hsh_nonV u1 hu1r hnu1V
    have hbal1 := fN.bal u1 hu1r
    have hle_c : Cstar u1 ≤ shade r A B u1 := Nat.sub_le _ _
    have hdl := hdrop_le u1
    dsimp only [Cstar] at hbal1
    rcases hg1 with hA | ⟨hA0, hB3⟩
    · omega
    · have hd1 : dropB u1 = 1 := by simp [dropB, hu1r, hA0, hB3]
      omega
  have hm0_u2 : 1 ≤ m0 u2 w := by
    have ⟨h1, h2⟩ := hm0_out u2 hu2r hu2w_ne
    have hou2 : 0 < outOf G N u2 := Nat.lt_of_lt_of_le hu2_N (le_out N u2 w)
    have hsh2 := hsh_nonV u2 hu2r hnu2V
    have hbal2 := fN.bal u2 hu2r
    have hle_c : Cstar u2 ≤ shade r A B u2 := Nat.sub_le _ _
    have hdl := hdrop_le u2
    dsimp only [Cstar] at hbal2
    rcases hg2 with hA | ⟨hA0, hB3⟩
    · omega
    · have hd2 : dropB u2 = 1 := by simp [dropB, hu2r, hA0, hB3]
      omega
  -- Since `u1 ≠ u2`, `into G m0 w ≥ m0 u1 w + m0 u2 w ≥ 2`!
  have hin0_w : 2 ≤ into G m0 w := by
    unfold into
    have hle : total G.verts (fun z => (if z = u1 then 1 else 0) + (if z = u2 then 1 else 0)) ≤
        total G.verts (fun z => m0 z w) := by
      apply total_le_total; intro z _
      by_cases h1 : z = u1
      · subst h1; simp [hne]; omega
      by_cases h2 : z = u2
      · subst h2; simp [h1]; omega
      · simp [h1, h2]
    rw [total_add, total_ite_eq G.nodup (G.complete u1),
        total_ite_eq G.nodup (G.complete u2)] at hle
    exact hle
  -- At `w`: `in(N, w) = 2`, `out(N, w) = 1`, `in(m0, w) ≥ 2` => `m0 w r = N w r = 1`, `m1 w · = 0`!
  have hcond_w : 2 * outOf G N w ≤
      A w + (A w + B w + into G N w - 2 * outOf G N w) + into G m0 w := by omega
  have hm0_w : ∀ z, m0 w z = N w z := fun z => by
    have := hm0_P w z rfl; rwa [if_pos hcond_w] at this
  have hm0_wr : 1 ≤ m0 w r := by rw [hm0_w r]; omega
  have hin0_r : 1 ≤ into G m0 r := Nat.le_trans hm0_wr (le_into m0 w r)
  have hout0_w : outOf G m0 w = 1 := by
    have : outOf G m0 w = outOf G N w := by unfold outOf; exact total_congr fun z _ => hm0_w z
    omega
  have hout1_w : outOf G m1 w = 0 := by
    apply total_zero_of_all_zero; intro z _
    have := hsum w z; have := hm0_w z; omega
  have hin_sum_w : into G m0 w + into G m1 w = into G N w := by
    rw [← into_addArcs]; unfold into addArcs; exact total_congr fun z _ => hsum z w
  apply bad
  refine solves_of_biFlow (m0 := m0) (m1 := m1) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; exact fN.adj a b (by have := hsum a b; omega)
  · intro a b h; exact fN.adj a b (by have := hsum a b; omega)
  · intro b; have := fN.stop b; have := hsum r b; omega
  · intro b; have := fN.stop b; have := hsum r b; omega
  · omega
  · intro v vr
    by_cases vw : v = w
    · subst v; omega
    · exact (hm0_bal v vr vw).1
  · intro v vr
    by_cases vw : v = w
    · subst v; omega
    · exact (hm0_bal v vr vw).2

end Seven
