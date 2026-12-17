import PebblingCore
import DemandArithmetic

/-!
# Paper C Complete Lean 4.34.1 Formalization (`PaperC_Tk.lean`)

Formalizes the complete proof of the diameter-four `t`-pebbling increment counterexample
family `T_k`, preserving and building
directly on `DemandArithmetic.lean` (`Inventory.arm`, `Inventory.sumOverArms`,
`Inventory.mass`, `Inventory.conflict`) and `GraphPebbling.Core`.

## Main Theorems Exported
1. `TkGraph_order`: `|V(T_k)| = 4k + 2` (at `k = 400`, `1,602` vertices).
2. `TkGraph_connected` and `TkGraph_diam_four`: `T_k` is connected of exact diameter `4` for all `k ≥ 2`.
3. `TkGraph_pi_upper`: `π(T_k) ≤ 5k + 151` for all targets and all `k ≥ 2`.
4. `TkGraph_pit_lower`: `π_{⌊3k/5⌋ + 1}(T_k) ≥ 15k + 1` (rooted at `a`, hence globally) for all `k ≥ 2`,
   for completely unrestricted legal play (allowing cycles, reverse moves, clique moves, and moves out of `a` and `z`).
5. `Tk_k400_theorem`: exact `k = 400, t = 241` violation (`|V| = 1602, diam = 4, π ≤ 2151, π_241 ≥ 6001 > 2151 + 16*240`).
6. `Tk_k400_consecutive_increment_ge_17`: `∃ j, 1 ≤ j ∧ j ≤ 240 ∧ π_{j+1}(T_400) ≥ π_j(T_400) + 17`.
7. `Tk_unbounded_additive_violation`: along `k = 5m`, additive excess over `π(T_k) + 2^diam (t - 1)` is `≥ 2m - 150`, unbounded.
8. `refutes_HHH_Conj_3_7` and `refutes_HHH_Conj_3_6`: explicit refutations of Herscovici–Hester–Hurlbert Conjectures 3.7 and 3.6.
9. `subadditive_partition_upper_bound`: `π_k(G, r) ≤ k * π(G, r)` and `π_k(G) ≤ k * π(G)`.
-/

namespace GraphPebbling.PaperC

open GraphPebbling.Core

/-! ## 1. Construction of `T_k` (k ≥ 2) -/

inductive TkVert (k : Nat) where
  | a : TkVert k
  | z : TkVert k
  | g : Fin k → TkVert k
  | u : Fin k → TkVert k
  | w : Fin k → TkVert k
  | x : Fin k → TkVert k
deriving DecidableEq

def allTkVerts (k : Nat) : List (TkVert k) :=
  [.a, .z] ++
  (List.finRange k).map TkVert.g ++
  (List.finRange k).map TkVert.u ++
  (List.finRange k).map TkVert.w ++
  (List.finRange k).map TkVert.x

private theorem nodup_map_inj_c {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
    exact hnd.1 (hf b a hba ▸ hb)

theorem allTkVerts_nodup (k : Nat) : (allTkVerts k).Nodup := by
  unfold allTkVerts
  have h1 : ([TkVert.a, TkVert.z] : List (TkVert k)).Nodup := by simp
  have hg : ((List.finRange k).map TkVert.g).Nodup :=
    nodup_map_inj_c (fun _ _ h => by cases h; rfl) (List.nodup_finRange k)
  have hu : ((List.finRange k).map TkVert.u).Nodup :=
    nodup_map_inj_c (fun _ _ h => by cases h; rfl) (List.nodup_finRange k)
  have hw : ((List.finRange k).map TkVert.w).Nodup :=
    nodup_map_inj_c (fun _ _ h => by cases h; rfl) (List.nodup_finRange k)
  have hx : ((List.finRange k).map TkVert.x).Nodup :=
    nodup_map_inj_c (fun _ _ h => by cases h; rfl) (List.nodup_finRange k)
  have hd : ∀ (l₁ l₂ : List (TkVert k)), l₁.Nodup → l₂.Nodup →
      (∀ p ∈ l₁, ∀ q ∈ l₂, p ≠ q) → (l₁ ++ l₂).Nodup := fun l₁ l₂ h₁ h₂ hdisj =>
    List.nodup_append.mpr ⟨h₁, h₂, hdisj⟩
  refine hd _ _ (hd _ _ (hd _ _ (hd _ _ h1 hg ?_) hu ?_) hw ?_) hx ?_
  · intro p hp q hq heq; subst heq
    rcases List.mem_map.mp hq with ⟨_, _, h⟩
    simp [List.mem_cons] at hp; rcases hp with h' | h' <;> rw [h'] at h <;> cases h
  · intro p hp q hq heq; subst heq
    rcases List.mem_map.mp hq with ⟨_, _, h⟩
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · simp [List.mem_cons] at hp; rcases hp with h' | h' <;> rw [h'] at h <;> cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
  · intro p hp q hq heq; subst heq
    rcases List.mem_map.mp hq with ⟨_, _, h⟩
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · simp [List.mem_cons] at hp; rcases hp with h' | h' <;> rw [h'] at h <;> cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
  · intro p hp q hq heq; subst heq
    rcases List.mem_map.mp hq with ⟨_, _, h⟩
    simp only [List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · simp [List.mem_cons] at hp; rcases hp with h' | h' <;> rw [h'] at h <;> cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h
    · rcases List.mem_map.mp hp with ⟨_, _, h'⟩; rw [← h'] at h; cases h

theorem allTkVerts_complete (k : Nat) (v : TkVert k) : v ∈ allTkVerts k := by
  unfold allTkVerts
  cases v with
  | a => simp
  | z => simp
  | g i => simp [List.mem_finRange]
  | u i => simp [List.mem_finRange]
  | w i => simp [List.mem_finRange]
  | x i => simp [List.mem_finRange]

theorem allTkVerts_length (k : Nat) : (allTkVerts k).length = 4 * k + 2 := by
  unfold allTkVerts
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_cons, List.length_nil]
  omega

/-- Exact edge relation of `T_k`:
    paths `a - g_i - u_i - w_i - x_i`, edges `w_i - z`, clique on `g`, clique on `u`. -/
def tkAdj {k : Nat} : TkVert k → TkVert k → Prop
  | .a, .g _ => True
  | .g _, .a => True
  | .g i, .g j => i ≠ j
  | .g i, .u j => i = j
  | .u i, .g j => i = j
  | .u i, .u j => i ≠ j
  | .u i, .w j => i = j
  | .w i, .u j => i = j
  | .w i, .x j => i = j
  | .x i, .w j => i = j
  | .w _, .z => True
  | .z, .w _ => True
  | _, _ => False

def TkGraph (k : Nat) : Graph (TkVert k) where
  verts := allTkVerts k
  nodup := allTkVerts_nodup k
  complete := allTkVerts_complete k
  adj := tkAdj
  irrefl := by
    intro v; cases v <;> simp [tkAdj]
  symm := by
    intro u v h
    cases u <;> cases v <;> simp [tkAdj] at h ⊢
    all_goals first | exact h.symm | exact fun heq => h heq.symm

theorem TkGraph_order (k : Nat) : (TkGraph k).order = 4 * k + 2 :=
  allTkVerts_length k

/-! ## 2. Connectedness and Exact Diameter 4 -/

def tkLevel {k : Nat} : TkVert k → Nat
  | .a => 0
  | .g _ => 1
  | .u _ => 2
  | .w _ => 3
  | .x _ => 4
  | .z => 4

theorem tkAdj_level_step {k : Nat} {p q : TkVert k} (h : (TkGraph k).adj p q) :
    tkLevel p ≤ tkLevel q + 1 ∧ tkLevel q ≤ tkLevel p + 1 := by
  cases p <;> cases q <;> simp [TkGraph, tkAdj, tkLevel] at h ⊢

theorem tkWalk_level_diff {k : Nat} {p q : TkVert k} {d : Nat}
    (hw : WalkLen (TkGraph k) p q d) :
    tkLevel p ≤ tkLevel q + d ∧ tkLevel q ≤ tkLevel p + d := by
  induction hw with
  | refl _ => omega
  | step hadj _ ih =>
    have hs := tkAdj_level_step hadj
    omega

theorem TkGraph_walk_le_four {k : Nat} (hk : 2 ≤ k) (p q : TkVert k) :
    ∃ d, d ≤ 4 ∧ WalkLen (TkGraph k) p q d := by
  let i0 : Fin k := ⟨0, by omega⟩
  -- Helper for same/distinct arms
  have h1 : ∀ {r s : TkVert k}, (TkGraph k).adj r s → WalkLen (TkGraph k) r s 1 :=
    fun h => .step h (.refl _)
  have h2 : ∀ {r s t : TkVert k}, (TkGraph k).adj r s → (TkGraph k).adj s t → WalkLen (TkGraph k) r t 2 :=
    fun h1 h2 => .step h1 (.step h2 (.refl _))
  have h3 : ∀ {r s t y : TkVert k}, (TkGraph k).adj r s → (TkGraph k).adj s t → (TkGraph k).adj t y →
      WalkLen (TkGraph k) r y 3 :=
    fun h1 h2 h3 => .step h1 (.step h2 (.step h3 (.refl _)))
  have h4 : ∀ {r s t y v : TkVert k}, (TkGraph k).adj r s → (TkGraph k).adj s t →
      (TkGraph k).adj t y → (TkGraph k).adj y v → WalkLen (TkGraph k) r v 4 :=
    fun h1 h2 h3 h4 => .step h1 (.step h2 (.step h3 (.step h4 (.refl _))))
  cases p with
  | a =>
    cases q with
    | a => exact ⟨0, by omega, .refl _⟩
    | g j => exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
    | u j => exact ⟨2, by omega, h2 (s := .g j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | w j => exact ⟨3, by omega, h3 (s := .g j) (t := .u j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | x j => exact ⟨4, by omega, h4 (s := .g j) (t := .u j) (y := .w j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | z => exact ⟨4, by omega, h4 (s := .g i0) (t := .u i0) (y := .w i0) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
  | z =>
    cases q with
    | z => exact ⟨0, by omega, .refl _⟩
    | w j => exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
    | x j => exact ⟨2, by omega, h2 (s := .w j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | u j => exact ⟨2, by omega, h2 (s := .w j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | g j => exact ⟨3, by omega, h3 (s := .w j) (t := .u j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | a => exact ⟨4, by omega, h4 (s := .w i0) (t := .u i0) (y := .g i0) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
  | g i =>
    cases q with
    | a => exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
    | z => exact ⟨3, by omega, h3 (s := .u i) (t := .w i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | g j =>
      by_cases hij : i = j
      · subst hij; exact ⟨0, by omega, .refl _⟩
      · exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj, hij])⟩
    | u j =>
      by_cases hij : i = j
      · subst hij; exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
      · exact ⟨2, by omega, h2 (s := .g j) (by simp [TkGraph, tkAdj, hij]) (by simp [TkGraph, tkAdj])⟩
    | w j =>
      by_cases hij : i = j
      · subst hij; exact ⟨2, by omega, h2 (s := .u i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
      · exact ⟨3, by omega, h3 (s := .g j) (t := .u j) (by simp [TkGraph, tkAdj, hij]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | x j =>
      by_cases hij : i = j
      · subst hij; exact ⟨3, by omega, h3 (s := .u i) (t := .w i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
      · exact ⟨4, by omega, h4 (s := .g j) (t := .u j) (y := .w j) (by simp [TkGraph, tkAdj, hij]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
  | u i =>
    cases q with
    | a => exact ⟨2, by omega, h2 (s := .g i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | z => exact ⟨2, by omega, h2 (s := .w i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | g j =>
      by_cases hij : i = j
      · subst hij; exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
      · exact ⟨2, by omega, h2 (s := .u j) (by simp [TkGraph, tkAdj, hij]) (by simp [TkGraph, tkAdj])⟩
    | u j =>
      by_cases hij : i = j
      · subst hij; exact ⟨0, by omega, .refl _⟩
      · exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj, hij])⟩
    | w j =>
      by_cases hij : i = j
      · subst hij; exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
      · exact ⟨2, by omega, h2 (s := .u j) (by simp [TkGraph, tkAdj, hij]) (by simp [TkGraph, tkAdj])⟩
    | x j =>
      by_cases hij : i = j
      · subst hij; exact ⟨2, by omega, h2 (s := .w i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
      · exact ⟨3, by omega, h3 (s := .u j) (t := .w j) (by simp [TkGraph, tkAdj, hij]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
  | w i =>
    cases q with
    | a => exact ⟨3, by omega, h3 (s := .u i) (t := .g i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | z => exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
    | g j =>
      by_cases hij : i = j
      · subst hij; exact ⟨2, by omega, h2 (s := .u i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
      · exact ⟨3, by omega, h3 (s := .u i) (t := .u j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj, hij]) (by simp [TkGraph, tkAdj])⟩
    | u j =>
      by_cases hij : i = j
      · subst hij; exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
      · exact ⟨2, by omega, h2 (s := .u i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj, hij])⟩
    | w j =>
      by_cases hij : i = j
      · subst hij; exact ⟨0, by omega, .refl _⟩
      · exact ⟨2, by omega, h2 (s := .z) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | x j =>
      by_cases hij : i = j
      · subst hij; exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
      · exact ⟨3, by omega, h3 (s := .z) (t := .w j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
  | x i =>
    cases q with
    | a => exact ⟨4, by omega, h4 (s := .w i) (t := .u i) (y := .g i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | z => exact ⟨2, by omega, h2 (s := .w i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | g j =>
      by_cases hij : i = j
      · subst hij; exact ⟨3, by omega, h3 (s := .w i) (t := .u i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
      · exact ⟨4, by omega, h4 (s := .w i) (t := .u i) (y := .u j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj, hij]) (by simp [TkGraph, tkAdj])⟩
    | u j =>
      by_cases hij : i = j
      · subst hij; exact ⟨2, by omega, h2 (s := .w i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
      · exact ⟨3, by omega, h3 (s := .w i) (t := .u i) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj, hij])⟩
    | w j =>
      by_cases hij : i = j
      · subst hij; exact ⟨1, by omega, h1 (by simp [TkGraph, tkAdj])⟩
      · exact ⟨3, by omega, h3 (s := .w i) (t := .z) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩
    | x j =>
      by_cases hij : i = j
      · subst hij; exact ⟨0, by omega, .refl _⟩
      · exact ⟨4, by omega, h4 (s := .w i) (t := .z) (y := .w j) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj]) (by simp [TkGraph, tkAdj])⟩

theorem TkGraph_connected {k : Nat} (hk : 2 ≤ k) : Connected (TkGraph k) := by
  intro p q
  rcases TkGraph_walk_le_four hk p q with ⟨d, _, hw⟩
  exact ⟨d, hw⟩

theorem TkGraph_diam_four {k : Nat} (hk : 2 ≤ k) : HasDiam (TkGraph k) 4 := by
  refine ⟨TkGraph_walk_le_four hk, ?_⟩
  let i0 : Fin k := ⟨0, by omega⟩
  refine ⟨.a, .x i0, ?_, ?_⟩
  · exact .step (v := .g i0) (by simp [TkGraph, tkAdj])
      (.step (v := .u i0) (by simp [TkGraph, tkAdj])
        (.step (v := .w i0) (by simp [TkGraph, tkAdj])
          (.step (v := .x i0) (by simp [TkGraph, tkAdj]) (.refl _))))
  · intro d' hw
    have hdiff := tkWalk_level_diff hw
    simp [tkLevel] at hdiff
    omega

/-! ## 3. One-Pebble Upper Bound `π(T_k) ≤ 5k + 151` -/

/-- General clique sweep lemma: given a `Nodup` list `ls` of vertices all adjacent to `v₀`
    (with `v₀ ∉ ls`), we can sweep every pair from `ls` onto `v₀`, reaching `E` with
    `E v₀ ≥ C v₀ + total ls (fun v => C v / 2)`. -/
private theorem sweep_star_to_hub {V : Type} [DecidableEq V] (G : Graph V)
    (v₀ : V) (ls : List V) (hnd : ls.Nodup) (hv₀ : v₀ ∉ ls)
    (hadj : ∀ v ∈ ls, G.adj v v₀) (C : Board V) :
    ∃ E : Board V, Reach G C E ∧ C v₀ + total ls (fun v => C v / 2) ≤ E v₀ := by
  induction ls generalizing C with
  | nil => exact ⟨C, .refl C, by simp⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have hu_adj : G.adj u v₀ := hadj u (List.Mem.head rest)
    have huv : u ≠ v₀ := fun h => G.irrefl u (h ▸ hu_adj)
    -- Push `C u / 2` pebbles from `u` to `v₀`!
    let k := C u / 2
    let rem : Board V := fun w => if w = u then C u - 2 * k else C w
    have hC_eq : C = addBoard (single u (2 * k)) rem := by
      funext w; unfold addBoard single rem
      by_cases hwu : w = u
      · subst hwu; simp only [↓reduceIte, k]; omega
      · simp [hwu]
    have hpush : Reach G (single u (2 * k)) (single v₀ k) := reach_edge_push G hu_adj k
    let C₁ := addBoard (single v₀ k) rem
    have hr1 : Reach G C C₁ := by rw [hC_eq]; exact reach_add_right G rem hpush
    have hC₁_v0 : C₁ v₀ = C v₀ + k := by
      unfold C₁ addBoard single rem; simp [Ne.symm huv]; omega
    have hC₁_rest : ∀ w ∈ rest, C₁ w = C w := by
      intro w hw
      have hwu : w ≠ u := fun h => hnd.1 (h ▸ hw)
      have hwv : w ≠ v₀ := fun h => hv₀ (h ▸ List.Mem.tail u hw)
      unfold C₁ addBoard single rem; simp [hwu, hwv]
    rcases ih hnd.2 (fun h => hv₀ (List.Mem.tail u h))
      (fun w hw => hadj w (List.Mem.tail u hw)) C₁ with ⟨E, hr2, hEv0⟩
    refine ⟨E, reach_trans hr1 hr2, ?_⟩
    have hcongr : total rest (fun v => C₁ v / 2) = total rest (fun v => C v / 2) :=
      total_congr (fun w hw => by rw [hC₁_rest w hw])
    rw [hC₁_v0, hcongr] at hEv0
    simp only [total_cons]
    dsimp only [k] at hEv0
    omega

/-- Arm sweep `x_i → w_i → z` over any `Nodup` list `ls : List (Fin k)` of arms. -/
private theorem sweep_arms_to_z {k : Nat} (ls : List (Fin k)) (hnd : ls.Nodup) (C : Board (TkVert k)) :
    ∃ E : Board (TkVert k), Reach (TkGraph k) C E ∧
      total ls (fun i => (C (.x i) + 2 * C (.w i)) / 4) ≤ E .z := by
  induction ls generalizing C with
  | nil => exact ⟨C, .refl C, by simp⟩
  | cons i rest ih =>
    rw [List.nodup_cons] at hnd
    -- Step 1: push `C (.x i) / 2` pebbles from `x i` to `w i`
    let kx := C (.x i) / 2
    let rem1 : Board (TkVert k) := fun v => if v = .x i then C (.x i) - 2 * kx else C v
    have hC_eq1 : C = addBoard (single (.x i) (2 * kx)) rem1 := by
      funext v; unfold addBoard single rem1
      by_cases hv : v = .x i
      · subst hv; simp only [↓reduceIte, kx]; omega
      · simp [hv]
    let C₁ := addBoard (single (.w i) kx) rem1
    have hr1 : Reach (TkGraph k) C C₁ := by
      rw [hC_eq1]
      exact reach_add_right (TkGraph k) rem1 (reach_edge_push (TkGraph k) (by simp [TkGraph, tkAdj]) kx)
    -- Step 2: push `C₁ (.w i) / 2` pebbles from `w i` to `z`
    let kw := C₁ (.w i) / 2
    let rem2 : Board (TkVert k) := fun v => if v = .w i then C₁ (.w i) - 2 * kw else C₁ v
    have hC_eq2 : C₁ = addBoard (single (.w i) (2 * kw)) rem2 := by
      funext v; unfold addBoard single rem2
      by_cases hv : v = .w i
      · subst hv; simp only [↓reduceIte, kw]; omega
      · simp [hv]
    let C₂ := addBoard (single .z kw) rem2
    have hr2 : Reach (TkGraph k) C₁ C₂ := by
      rw [hC_eq2]
      exact reach_add_right (TkGraph k) rem2 (reach_edge_push (TkGraph k) (by simp [TkGraph, tkAdj]) kw)
    have hkw_eq : kw = (C (.x i) + 2 * C (.w i)) / 4 := by
      have hC1w : C₁ (.w i) = kx + C (.w i) := by
        unfold C₁ addBoard single rem1; simp
      dsimp only [kw, kx] at hC1w ⊢
      rw [hC1w]; omega
    -- On `C₂`, `z` gained `kw`, and all other arms `j ∈ rest` are completely untouched!
    -- Even better: apply IH to `C₂ - single .z kw`? No, apply IH directly to `C₂` keeping `single .z kw` fixed!
    let base : Board (TkVert k) := rem2
    have hC₂_eq : C₂ = addBoard (single .z kw) base := rfl
    have hbase_rest : ∀ j ∈ rest, base (.x j) = C (.x j) ∧ base (.w j) = C (.w j) := by
      intro j hj
      have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
      constructor
      · unfold base rem2 C₁ addBoard single rem1; simp [hji]
      · unfold base rem2 C₁ addBoard single rem1; simp [hji]
    rcases ih hnd.2 base with ⟨E', hr3, hE'z⟩
    have hr_all : Reach (TkGraph k) C (addBoard (single .z kw) E') :=
      reach_trans (reach_trans hr1 hr2) (reach_add_left (TkGraph k) (single .z kw) hr3)
    refine ⟨addBoard (single .z kw) E', hr_all, ?_⟩
    have hcongr : total rest (fun j => (base (.x j) + 2 * base (.w j)) / 4) =
        total rest (fun j => (C (.x j) + 2 * C (.w j)) / 4) :=
      total_congr (fun j hj => by rw [(hbase_rest j hj).1, (hbase_rest j hj).2])
    rw [hcongr] at hE'z
    unfold addBoard single
    simp only [↓reduceIte, total_cons]
    omega

/-- **Theorem (One-pebble upper bound):** For every `k ≥ 2`, `π(T_k) ≤ 5k + 151` (all targets). -/
theorem TkGraph_pi_upper {k : Nat} (hk : 2 ≤ k) :
    HasUpperPrice (TkGraph k) (5 * k + 151) := by
  intro t C hmass
  apply Classical.byContradiction
  intro hfail
  -- No reachable board `E` can place `16` pebbles at ANY vertex `v`!
  have hno16 : ∀ v : TkVert k, ∀ E : Board (TkVert k), Reach (TkGraph k) C E → E v ≤ 15 := by
    intro v E hr
    by_cases hle : E v ≤ 15
    · exact hle
    · rcases TkGraph_walk_le_four hk v t with ⟨d, hd4, hw⟩
      have hpow : 1 * 2 ^ d ≤ E v := by
        have h1 : 2 ^ d ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hd4
        omega
      rcases delivers_of_walkLen (TkGraph k) hw hpow with ⟨E', hr', hE't⟩
      exact absurd ⟨E', reach_trans hr hr', hE't⟩ hfail
  have ha : C .a ≤ 15 := hno16 .a C (.refl C)
  have hz : C .z ≤ 15 := hno16 .z C (.refl C)
  -- Define total stocks on `x, w, u, g`
  let X := total (List.finRange k) (fun i => C (.x i))
  let W := total (List.finRange k) (fun i => C (.w i))
  let U := total (List.finRange k) (fun i => C (.u i))
  let G := total (List.finRange k) (fun i => C (.g i))
  -- 1. `X + 2*W ≤ 3*k + 60` via `sweep_arms_to_z`
  have hxw : X + 2 * W ≤ 3 * k + 60 := by
    rcases sweep_arms_to_z (List.finRange k) (List.nodup_finRange k) C with ⟨Ez, hrz, hEz⟩
    have hEz15 : Ez .z ≤ 15 := hno16 .z Ez hrz
    have hsum15 : total (List.finRange k) (fun i => (C (.x i) + 2 * C (.w i)) / 4) ≤ 15 :=
      Nat.le_trans hEz hEz15
    have h4 : ∀ ls : List (Fin k),
        total ls (fun i => C (.x i)) + 2 * total ls (fun i => C (.w i)) ≤
        3 * ls.length + 4 * total ls (fun i => (C (.x i) + 2 * C (.w i)) / 4) := by
      intro ls; induction ls with
      | nil => simp
      | cons i rest ih =>
        simp only [total_cons, List.length_cons]
        omega
    have h4k := h4 (List.finRange k)
    rw [List.length_finRange] at h4k
    dsimp only [X, W]; omega
  -- 2. `U ≤ k + 30` via clique sweep onto `u_0`
  have hu : U ≤ k + 30 := by
    let i0 : Fin k := ⟨0, by omega⟩
    let others := ((List.finRange k).filter (fun i => decide (i ≠ i0))).map TkVert.u
    have hfilt_nd : ((List.finRange k).filter (fun i => decide (i ≠ i0))).Nodup := by
      have haux : ∀ (l : List (Fin k)) (p : Fin k → Bool), l.Nodup → (l.filter p).Nodup := by
        intro l p hl; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hl; rw [List.filter_cons]
          cases p a
          · exact ih hl.2
          · simp only [↓reduceIte, List.nodup_cons]
            exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩
      exact haux _ _ (List.nodup_finRange k)
    have hnd_oth : others.Nodup :=
      nodup_map_inj_c (fun _ _ h => by cases h; rfl) hfilt_nd
    have hnot_in : TkVert.u i0 ∉ others := by
      intro hm; rcases List.mem_map.mp hm with ⟨j, hj, hjeq⟩
      cases hjeq
      have := of_decide_eq_true (List.mem_filter.mp hj).2
      exact this rfl
    have hadj_oth : ∀ v ∈ others, (TkGraph k).adj v (.u i0) := by
      intro v hv; rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
      have hne := of_decide_eq_true (List.mem_filter.mp hj).2
      simp [TkGraph, tkAdj, hne]
    rcases sweep_star_to_hub (TkGraph k) (.u i0) others hnd_oth hnot_in hadj_oth C with ⟨Eu, hru, hEu⟩
    have hEu15 : Eu (.u i0) ≤ 15 := hno16 (.u i0) Eu hru
    have htot_map : ∀ (l : List (Fin k)),
        total (l.map TkVert.u) (fun v => C v / 2) = total l (fun i => C (.u i) / 2) := by
      intro l; induction l with
      | nil => rfl
      | cons a rest ih => simp [total_cons, ih]
    have hsplit : total (List.finRange k) (fun i => C (.u i) / 2) =
        C (.u i0) / 2 + total ((List.finRange k).filter (fun i => decide (i ≠ i0))) (fun i => C (.u i) / 2) := by
      have hs := total_filter_split (List.finRange k) (fun i => decide (i = i0)) (fun i => C (.u i) / 2)
      have h1 : total ((List.finRange k).filter (fun i => decide (i = i0))) (fun i => C (.u i) / 2) =
          C (.u i0) / 2 := by
        have haux : ∀ l : List (Fin k), l.Nodup → i0 ∈ l →
            total (l.filter (fun i => decide (i = i0))) (fun i => C (.u i) / 2) = C (.u i0) / 2 := by
          intro l hnd hin; induction l with
          | nil => cases hin
          | cons a rest ih =>
            rw [List.nodup_cons] at hnd; rw [List.filter_cons]
            rcases List.mem_cons.mp hin with rfl | hin'
            · simp only [decide_true, ↓reduceIte, total_cons]
              have hnil : rest.filter (fun i => decide (i = i0)) = [] :=
                List.filter_eq_nil_iff.mpr (fun x hx hd => hnd.1 (of_decide_eq_true hd ▸ hx))
              rw [hnil]; simp
            · have hne : a ≠ i0 := fun h => hnd.1 (h ▸ hin')
              simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
              exact ih hnd.2 hin'
        exact haux (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i0)
      have h2 : (List.finRange k).filter (fun i => !decide (i = i0)) =
          (List.finRange k).filter (fun i => decide (i ≠ i0)) := by
        congr 1; funext i; by_cases h : i = i0 <;> simp [h]
      rw [h1, h2] at hs; exact hs
    have hhalf_le : total (List.finRange k) (fun i => C (.u i) / 2) ≤ 15 := by
      dsimp only [others] at hEu; rw [htot_map] at hEu
      rw [hsplit]; omega
    have h2 : ∀ ls : List (Fin k),
        total ls (fun i => C (.u i)) ≤ ls.length + 2 * total ls (fun i => C (.u i) / 2) := by
      intro ls; induction ls with
      | nil => simp
      | cons a rest ih => simp only [total_cons, List.length_cons]; omega
    have h2k := h2 (List.finRange k); rw [List.length_finRange] at h2k
    dsimp only [U]; omega
  -- 3. `G ≤ k + 30` via clique sweep onto `g_0`
  have hg : G ≤ k + 30 := by
    let i0 : Fin k := ⟨0, by omega⟩
    let others := ((List.finRange k).filter (fun i => decide (i ≠ i0))).map TkVert.g
    have hfilt_nd : ((List.finRange k).filter (fun i => decide (i ≠ i0))).Nodup := by
      have haux : ∀ (l : List (Fin k)) (p : Fin k → Bool), l.Nodup → (l.filter p).Nodup := by
        intro l p hl; induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hl; rw [List.filter_cons]
          cases p a
          · exact ih hl.2
          · simp only [↓reduceIte, List.nodup_cons]
            exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩
      exact haux _ _ (List.nodup_finRange k)
    have hnd_oth : others.Nodup :=
      nodup_map_inj_c (fun _ _ h => by cases h; rfl) hfilt_nd
    have hnot_in : TkVert.g i0 ∉ others := by
      intro hm; rcases List.mem_map.mp hm with ⟨j, hj, hjeq⟩
      cases hjeq
      exact of_decide_eq_true (List.mem_filter.mp hj).2 rfl
    have hadj_oth : ∀ v ∈ others, (TkGraph k).adj v (.g i0) := by
      intro v hv; rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
      have hne := of_decide_eq_true (List.mem_filter.mp hj).2
      simp [TkGraph, tkAdj, hne]
    rcases sweep_star_to_hub (TkGraph k) (.g i0) others hnd_oth hnot_in hadj_oth C with ⟨Eg, hrg, hEg⟩
    have hEg15 : Eg (.g i0) ≤ 15 := hno16 (.g i0) Eg hrg
    have htot_map : ∀ (l : List (Fin k)),
        total (l.map TkVert.g) (fun v => C v / 2) = total l (fun i => C (.g i) / 2) := by
      intro l; induction l with
      | nil => rfl
      | cons a rest ih => simp [total_cons, ih]
    have hsplit : total (List.finRange k) (fun i => C (.g i) / 2) =
        C (.g i0) / 2 + total ((List.finRange k).filter (fun i => decide (i ≠ i0))) (fun i => C (.g i) / 2) := by
      have hs := total_filter_split (List.finRange k) (fun i => decide (i = i0)) (fun i => C (.g i) / 2)
      have h1 : total ((List.finRange k).filter (fun i => decide (i = i0))) (fun i => C (.g i) / 2) =
          C (.g i0) / 2 := by
        have haux : ∀ l : List (Fin k), l.Nodup → i0 ∈ l →
            total (l.filter (fun i => decide (i = i0))) (fun i => C (.g i) / 2) = C (.g i0) / 2 := by
          intro l hnd hin; induction l with
          | nil => cases hin
          | cons a rest ih =>
            rw [List.nodup_cons] at hnd; rw [List.filter_cons]
            rcases List.mem_cons.mp hin with rfl | hin'
            · simp only [decide_true, ↓reduceIte, total_cons]
              have hnil : rest.filter (fun i => decide (i = i0)) = [] :=
                List.filter_eq_nil_iff.mpr (fun x hx hd => hnd.1 (of_decide_eq_true hd ▸ hx))
              rw [hnil]; simp
            · have hne : a ≠ i0 := fun h => hnd.1 (h ▸ hin')
              simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
              exact ih hnd.2 hin'
        exact haux (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i0)
      have h2 : (List.finRange k).filter (fun i => !decide (i = i0)) =
          (List.finRange k).filter (fun i => decide (i ≠ i0)) := by
        congr 1; funext i; by_cases h : i = i0 <;> simp [h]
      rw [h1, h2] at hs; exact hs
    have hhalf_le : total (List.finRange k) (fun i => C (.g i) / 2) ≤ 15 := by
      dsimp only [others] at hEg; rw [htot_map] at hEg
      rw [hsplit]; omega
    have h2 : ∀ ls : List (Fin k),
        total ls (fun i => C (.g i)) ≤ ls.length + 2 * total ls (fun i => C (.g i) / 2) := by
      intro ls; induction ls with
      | nil => simp
      | cons a rest ih => simp only [total_cons, List.length_cons]; omega
    have h2k := h2 (List.finRange k); rw [List.length_finRange] at h2k
    dsimp only [G]; omega
  -- 4. Combine via `Inventory.mass` (`DemandArithmetic.lean`)!
  have hmass_decomp : mass (TkGraph k) C = X + W + U + G + C .a + C .z := by
    unfold mass TkGraph allTkVerts
    have hmap : ∀ (f : Fin k → TkVert k),
        total ((List.finRange k).map f) C = total (List.finRange k) (fun i => C (f i)) := by
      intro f; have haux : ∀ l : List (Fin k), total (l.map f) C = total l (fun i => C (f i)) := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih => simp [total_cons, ih]
      exact haux (List.finRange k)
    simp only [total_append, total_cons, total_nil, hmap]
    dsimp only [X, W, U, G]; omega
  have hle150 := Inventory.mass k X W U G (C .a) (C .z) hxw hu hg ha hz
  omega

/-! ## 4. Many-Pebble Obstruction `π_{⌊3k/5⌋ + 1}(T_k) ≥ 15k + 1` -/

/-- The initial losing board placing `15` pebbles on every `x_i` (`1 ≤ i ≤ k`), total mass `15k`. -/
def tkInitBoard (k : Nat) : Board (TkVert k)
  | .x _ => 15
  | _ => 0

theorem tkInitBoard_mass (k : Nat) : mass (TkGraph k) (tkInitBoard k) = 15 * k := by
  unfold mass TkGraph allTkVerts
  have hmap : ∀ (f : Fin k → TkVert k),
      total ((List.finRange k).map f) (tkInitBoard k) = total (List.finRange k) (fun i => tkInitBoard k (f i)) := by
    intro f; have haux : ∀ l : List (Fin k), total (l.map f) (tkInitBoard k) = total l (fun i => tkInitBoard k (f i)) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp [total_cons, ih]
    exact haux (List.finRange k)
  simp only [total_append, total_cons, total_nil, hmap, tkInitBoard, total_const, List.length_finRange]
  omega

/-- Helper: incrementing a function at one index `i0 : Fin k` increases `total (finRange k)` by 1. -/
private theorem total_inc_at {k : Nat} (f : Fin k → Nat) (i0 : Fin k) :
    total (List.finRange k) (fun i => if i = i0 then f i + 1 else f i) =
    total (List.finRange k) f + 1 := by
  have h : (fun i => if i = i0 then f i + 1 else f i) =
      (fun i => f i + if i = i0 then 1 else 0) := by
    funext i; split <;> omega
  rw [h, total_add, total_ite_eq (List.nodup_finRange k) (List.mem_finRange i0) 1]

/-- Exact move-count invariant maintained across ANY unrestricted finite legal play from `tkInitBoard k`. -/
theorem tkInitBoard_play_invariant {k : Nat} {B : Board (TkVert k)}
    (hr : Reach (TkGraph k) (tkInitBoard k) B) :
    ∃ (d c p q s r : Fin k → Nat) (A_a E_a M_g : Nat),
      (∀ i : Fin k,
        B (.x i) + 2 * B (.w i) + 4 * B (.u i) + 8 * B (.g i) +
          16 * d i + 4 * s i + 8 * p i ≤
        15 + 2 * r i + 4 * q i + 8 * c i) ∧
      B .a + 2 * E_a = A_a ∧
      B .z + 2 * total (List.finRange k) r = total (List.finRange k) s ∧
      total (List.finRange k) p = total (List.finRange k) q ∧
      total (List.finRange k) d = A_a + M_g ∧
      total (List.finRange k) c = E_a + M_g := by
  induction hr with
  | refl =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0,
      ?_, rfl, ?_, rfl, ?_, ?_⟩
    · intro i; simp [tkInitBoard]
    · simp [tkInitBoard, total_zero_of_all_zero]
    · simp [total_zero_of_all_zero]
    · simp [total_zero_of_all_zero]
  | @tail B B' _ hstep ih =>
    rcases ih with ⟨d, c, p, q, s, r, A_a, E_a, M_g, harm, hA, hZ, hU, hD, hC⟩
    rcases hstep with ⟨src, dst, hadj, hge, hsrc, hdst, hoth⟩
    -- Helper: on any vertex `v ≠ src` and `v ≠ dst`, `B' v = B v`
    -- Case split on the 12 edge types of `tkAdj`!
    cases src with
    | a =>
      cases dst with
      | g j =>
        -- Move `a → g j`: `E_a += 1`, `c j += 1`, `B' a + 2 = B a`, `B' (g j) = B (g j) + 1`
        let c' : Fin k → Nat := fun i => if i = j then c i + 1 else c i
        refine ⟨d, c', p, q, s, r, A_a, E_a + 1, M_g, ?_, ?_, ?_, hU, hD, ?_⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by simp) (by simp)
          have hui : B' (.u i) = B (.u i) := hoth (.u i) (by simp) (by simp)
          by_cases hij : i = j
          · subst hij; simp only [c', ↓reduceIte]; rw [hxi, hwi, hui, hdst]; omega
          · have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by simp) (by intro h; cases h; exact hij rfl)
            simp only [c', hij, ↓reduceIte]; rw [hxi, hwi, hui, hgi]; exact hi
        · omega
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
        · rw [total_inc_at c j, hC]; omega
      | a | z | u _ | w _ | x _ => simp [TkGraph, tkAdj] at hadj
    | z =>
      cases dst with
      | w j =>
        -- Move `z → w j`: `r j += 1`, `B' z + 2 = B z`, `B' (w j) = B (w j) + 1`
        let r' : Fin k → Nat := fun i => if i = j then r i + 1 else r i
        refine ⟨d, c, p, q, s, r', A_a, E_a, M_g, ?_, ?_, ?_, hU, hD, hC⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hui : B' (.u i) = B (.u i) := hoth (.u i) (by simp) (by simp)
          have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by simp) (by simp)
          by_cases hij : i = j
          · subst hij; simp only [r', ↓reduceIte]; rw [hxi, hui, hgi, hdst]; omega
          · have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by simp) (by intro h; cases h; exact hij rfl)
            simp only [r', hij, ↓reduceIte]; rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · rw [total_inc_at r j]; omega
      | a | z | g _ | u _ | x _ => simp [TkGraph, tkAdj] at hadj
    | g i0 =>
      cases dst with
      | a =>
        -- Move `g i0 → a`: `d i0 += 1`, `A_a += 1`
        let d' : Fin k → Nat := fun i => if i = i0 then d i + 1 else d i
        refine ⟨d', c, p, q, s, r, A_a + 1, E_a, M_g, ?_, ?_, ?_, hU, ?_, hC⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by simp) (by simp)
          have hui : B' (.u i) = B (.u i) := hoth (.u i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; simp only [d', ↓reduceIte]; rw [hxi, hwi, hui]; omega
          · have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by intro h; cases h; exact hii rfl) (by simp)
            simp only [d', hii, ↓reduceIte]; rw [hxi, hwi, hui, hgi]; exact hi
        · omega
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
        · rw [total_inc_at d i0, hD]; omega
      | g j0 =>
        -- Move `g i0 → g j0` (`i0 ≠ j0`): `d i0 += 1`, `c j0 += 1`, `M_g += 1`
        have hne : i0 ≠ j0 := by simpa [TkGraph, tkAdj] using hadj
        let d' : Fin k → Nat := fun i => if i = i0 then d i + 1 else d i
        let c' : Fin k → Nat := fun i => if i = j0 then c i + 1 else c i
        refine ⟨d', c', p, q, s, r, A_a, E_a, M_g + 1, ?_, ?_, ?_, hU, ?_, ?_⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by simp) (by simp)
          have hui : B' (.u i) = B (.u i) := hoth (.u i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; simp only [d', c', ↓reduceIte, hne]; rw [hxi, hwi, hui]; omega
          · by_cases hij : i = j0
            · subst hij; simp only [d', c', ↓reduceIte, hii]; rw [hxi, hwi, hui, hdst]; omega
            · have hgi : B' (.g i) = B (.g i) :=
                hoth (.g i) (by intro h; cases h; exact hii rfl) (by intro h; cases h; exact hij rfl)
              simp only [d', c', hii, hij, ↓reduceIte]; rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
        · rw [total_inc_at d i0, hD]; omega
        · rw [total_inc_at c j0, hC]; omega
      | u j0 =>
        -- Internal move `g i0 → u i0` (`i0 = j0`): no move counts change!
        have heq : i0 = j0 := by simpa [TkGraph, tkAdj] using hadj
        subst heq
        refine ⟨d, c, p, q, s, r, A_a, E_a, M_g, ?_, ?_, ?_, hU, hD, hC⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; rw [hxi, hwi, hdst]; omega
          · have hui : B' (.u i) = B (.u i) := hoth (.u i) (by simp) (by intro h; cases h; exact hii rfl)
            have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by intro h; cases h; exact hii rfl) (by simp)
            rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
      | z | w _ | x _ => simp [TkGraph, tkAdj] at hadj
    | u i0 =>
      cases dst with
      | g j0 =>
        -- Internal move `u i0 → g i0`
        have heq : i0 = j0 := by simpa [TkGraph, tkAdj] using hadj
        subst heq
        refine ⟨d, c, p, q, s, r, A_a, E_a, M_g, ?_, ?_, ?_, hU, hD, hC⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; rw [hxi, hwi, hdst]; omega
          · have hui : B' (.u i) = B (.u i) := hoth (.u i) (by intro h; cases h; exact hii rfl) (by simp)
            have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by simp) (by intro h; cases h; exact hii rfl)
            rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
      | u j0 =>
        -- Move `u i0 → u j0` (`i0 ≠ j0`): `p i0 += 1`, `q j0 += 1`
        have hne : i0 ≠ j0 := by simpa [TkGraph, tkAdj] using hadj
        let p' : Fin k → Nat := fun i => if i = i0 then p i + 1 else p i
        let q' : Fin k → Nat := fun i => if i = j0 then q i + 1 else q i
        refine ⟨d, c, p', q', s, r, A_a, E_a, M_g, ?_, ?_, ?_, ?_, hD, hC⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by simp) (by simp)
          have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; simp only [p', q', ↓reduceIte, hne]; rw [hxi, hwi, hgi]; omega
          · by_cases hij : i = j0
            · subst hij; simp only [p', q', ↓reduceIte, hii]; rw [hxi, hwi, hgi, hdst]; omega
            · have hui : B' (.u i) = B (.u i) :=
                hoth (.u i) (by intro h; cases h; exact hii rfl) (by intro h; cases h; exact hij rfl)
              simp only [p', q', hii, hij, ↓reduceIte]; rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
        · rw [total_inc_at p i0, total_inc_at q j0, hU]
      | w j0 =>
        -- Internal move `u i0 → w i0`
        have heq : i0 = j0 := by simpa [TkGraph, tkAdj] using hadj
        subst heq
        refine ⟨d, c, p, q, s, r, A_a, E_a, M_g, ?_, ?_, ?_, hU, hD, hC⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; rw [hxi, hgi, hdst]; omega
          · have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by simp) (by intro h; cases h; exact hii rfl)
            have hui : B' (.u i) = B (.u i) := hoth (.u i) (by intro h; cases h; exact hii rfl) (by simp)
            rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
      | a | z | x _ => simp [TkGraph, tkAdj] at hadj
    | w i0 =>
      cases dst with
      | u j0 =>
        -- Internal move `w i0 → u i0`
        have heq : i0 = j0 := by simpa [TkGraph, tkAdj] using hadj
        subst heq
        refine ⟨d, c, p, q, s, r, A_a, E_a, M_g, ?_, ?_, ?_, hU, hD, hC⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; rw [hxi, hgi, hdst]; omega
          · have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by intro h; cases h; exact hii rfl) (by simp)
            have hui : B' (.u i) = B (.u i) := hoth (.u i) (by simp) (by intro h; cases h; exact hii rfl)
            rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
      | x j0 =>
        -- Internal move `w i0 → x i0`
        have heq : i0 = j0 := by simpa [TkGraph, tkAdj] using hadj
        subst heq
        refine ⟨d, c, p, q, s, r, A_a, E_a, M_g, ?_, ?_, ?_, hU, hD, hC⟩
        · intro i
          have hi := harm i
          have hui : B' (.u i) = B (.u i) := hoth (.u i) (by simp) (by simp)
          have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; rw [hui, hgi, hdst]; omega
          · have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by intro h; cases h; exact hii rfl)
            have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by intro h; cases h; exact hii rfl) (by simp)
            rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
      | z =>
        -- Move `w i0 → z`: `s i0 += 1`, `B' z = B z + 1`
        let s' : Fin k → Nat := fun i => if i = i0 then s i + 1 else s i
        refine ⟨d, c, p, q, s', r, A_a, E_a, M_g, ?_, ?_, ?_, hU, hD, hC⟩
        · intro i
          have hi := harm i
          have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by simp) (by simp)
          have hui : B' (.u i) = B (.u i) := hoth (.u i) (by simp) (by simp)
          have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; simp only [s', ↓reduceIte]; rw [hxi, hui, hgi]; omega
          · have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by intro h; cases h; exact hii rfl) (by simp)
            simp only [s', hii, ↓reduceIte]; rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · rw [total_inc_at s i0]; omega
      | a | g _ | w _ => simp [TkGraph, tkAdj] at hadj
    | x i0 =>
      cases dst with
      | w j0 =>
        -- Internal move `x i0 → w i0`
        have heq : i0 = j0 := by simpa [TkGraph, tkAdj] using hadj
        subst heq
        refine ⟨d, c, p, q, s, r, A_a, E_a, M_g, ?_, ?_, ?_, hU, hD, hC⟩
        · intro i
          have hi := harm i
          have hui : B' (.u i) = B (.u i) := hoth (.u i) (by simp) (by simp)
          have hgi : B' (.g i) = B (.g i) := hoth (.g i) (by simp) (by simp)
          by_cases hii : i = i0
          · subst hii; rw [hui, hgi, hdst]; omega
          · have hxi : B' (.x i) = B (.x i) := hoth (.x i) (by intro h; cases h; exact hii rfl) (by simp)
            have hwi : B' (.w i) = B (.w i) := hoth (.w i) (by simp) (by intro h; cases h; exact hii rfl)
            rw [hxi, hwi, hui, hgi]; exact hi
        · have ha' : B' .a = B .a := hoth .a (by simp) (by simp)
          rw [ha']; exact hA
        · have hz : B' .z = B .z := hoth .z (by simp) (by simp)
          rw [hz]; exact hZ
      | a | z | g _ | u _ | x _ => simp [TkGraph, tkAdj] at hadj

/-- **Theorem (Many-pebble obstruction):**
    `tkInitBoard k` (mass `15k`) cannot deliver `⌊3k/5⌋ + 1` pebbles to `a` in `T_k`. -/
theorem tkInitBoard_not_delivers (k : Nat) :
    ¬ Delivers (TkGraph k) (tkInitBoard k) .a (3 * k / 5 + 1) := by
  rintro ⟨B, hr, hBa⟩
  rcases tkInitBoard_play_invariant hr with ⟨d, c, p, q, s, r, A_a, E_a, M_g, harm, hA, hZ, hU, hD, hC⟩
  -- Apply `Inventory.arm` (`DemandArithmetic.lean`) to every arm `i : Fin k`!
  have harm_str : ∀ i : Fin k, 5 * d i + s i + 2 * p i ≤ 3 + 2 * r i + 2 * q i + 4 * c i := by
    intro i
    have hi := harm i
    exact Inventory.arm (d i) (c i) (p i) (q i) (s i) (r i) (by omega)
  -- Sum over all `i ∈ List.finRange k`!
  have hsum :
      5 * total (List.finRange k) d + total (List.finRange k) s + 2 * total (List.finRange k) p ≤
      3 * k + 2 * total (List.finRange k) r + 2 * total (List.finRange k) q + 4 * total (List.finRange k) c := by
    have haux := total_le_total (xs := List.finRange k) (fun i _ => harm_str i)
    simp only [total_add, total_scale_left, total_const, List.length_finRange] at haux
    omega
  rw [hD, hC, hU] at hsum
  have h5 := Inventory.sumOverArms k A_a E_a M_g (total (List.finRange k) q)
    (total (List.finRange k) s) (total (List.finRange k) r) hsum (by omega) (by omega)
  omega

/-- Combined parametric theorem for `T_k` (`k ≥ 2`). -/
theorem Tk_parametric_theorem {k : Nat} (hk : 2 ≤ k) :
    let G := TkGraph k
    let hconn := TkGraph_connected hk
    G.order = 4 * k + 2 ∧
    HasDiam G 4 ∧
    piK G hconn 1 ≤ 5 * k + 151 ∧
    15 * k + 1 ≤ piRooted G hconn .a (3 * k / 5 + 1) ∧
    15 * k + 1 ≤ piK G hconn (3 * k / 5 + 1) := by
  dsimp only
  let hconn := TkGraph_connected hk
  have hpi1 : piK (TkGraph k) hconn 1 ≤ 5 * k + 151 :=
    piK_le_of_upper (TkGraph k) hconn 1 (TkGraph_pi_upper hk)
  have hroot : 15 * k + 1 ≤ piRooted (TkGraph k) hconn .a (3 * k / 5 + 1) := by
    have hgt := piRooted_gt_of_fail (TkGraph k) hconn .a (3 * k / 5 + 1) (tkInitBoard_not_delivers k)
    rw [tkInitBoard_mass] at hgt; omega
  have hglob : 15 * k + 1 ≤ piK (TkGraph k) hconn (3 * k / 5 + 1) :=
    Nat.le_trans hroot (piRooted_le_piK (TkGraph k) hconn .a (3 * k / 5 + 1))
  exact ⟨TkGraph_order k, TkGraph_diam_four hk, hpi1, hroot, hglob⟩

/-! ## 5. Concrete `k = 400`, Increment ≥ 17, Unbounded Excess, and HHH 3.6/3.7 Refutations -/

/-- Exact `k = 400, t = 241` violation (`1,602` vertices, diameter `4`). -/
theorem Tk_k400_theorem :
    let G := TkGraph 400
    let hconn := TkGraph_connected (k := 400) (by omega)
    G.order = 1602 ∧
    HasDiam G 4 ∧
    piK G hconn 1 ≤ 2151 ∧
    6001 ≤ piK G hconn 241 ∧
    ¬ (piK G hconn 241 ≤ piK G hconn 1 + 2 ^ 4 * (241 - 1)) := by
  dsimp only
  have hp := Tk_parametric_theorem (k := 400) (by omega)
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2, ?_⟩
  exact Inventory.conflict _ _ hp.2.2.1 hp.2.2.2.2

/-- Telescoping: among steps `1 ≤ j ≤ 240` on `T_400`, some consecutive increment
    `π_{j+1}(T_400) - π_j(T_400)` is at least `17 = 2^diam + 1`! -/
theorem Tk_k400_consecutive_increment_ge_17 :
    let G := TkGraph 400
    let hconn := TkGraph_connected (k := 400) (by omega)
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 240 ∧ piK G hconn j + 17 ≤ piK G hconn (j + 1) := by
  dsimp only
  let G := TkGraph 400
  let hconn := TkGraph_connected (k := 400) (by omega)
  have h400 := Tk_k400_theorem
  apply Classical.byContradiction
  intro hno
  have hall : ∀ j : Nat, 1 ≤ j → j ≤ 240 → piK G hconn (j + 1) ≤ piK G hconn j + 16 := by
    intro j hj1 hj2
    by_cases h : piK G hconn j + 17 ≤ piK G hconn (j + 1)
    · exact absurd ⟨j, hj1, hj2, h⟩ hno
    · omega
  -- Telescope from `1` to `1 + m` for `m ≤ 240`
  have htel : ∀ m : Nat, m ≤ 240 → piK G hconn (1 + m) ≤ piK G hconn 1 + 16 * m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hall (1 + r) (by omega) (by omega)
      have heq : 1 + (r + 1) = (1 + r) + 1 := by omega
      rw [heq]; omega
  have h241 := htel 240 (Nat.le_refl 240)
  have hnot := h400.2.2.2.2
  exact hnot (by omega)

/-- Unbounded additive excess along multiples of 5 (`k = 5m`, `t = 3m + 1`):
    for all `m ≥ 76`, `π_{3m+1}(T_{5m}) ≥ π(T_{5m}) + 2^4 * (3m) + (2m - 150)`. -/
theorem Tk_mult5_excess (m : Nat) (hm : 76 ≤ m) :
    let k := 5 * m
    let G := TkGraph k
    let hconn := TkGraph_connected (k := k) (by omega)
    HasDiam G 4 ∧
    piK G hconn 1 + 2 ^ 4 * (3 * m) + (2 * m - 150) ≤ piK G hconn (3 * m + 1) := by
  dsimp only
  have hp := Tk_parametric_theorem (k := 5 * m) (by omega)
  have ht : 3 * (5 * m) / 5 + 1 = 3 * m + 1 := by omega
  have hlo := hp.2.2.2.2
  rw [ht] at hlo
  exact ⟨hp.2.1, by have hhi := hp.2.2.1; omega⟩

/-- Unbounded additive violation of HHH Conjecture 3.7: for every gap `R : Nat`,
    there exists a connected diameter-4 graph `T_k` and demand `t ≥ 1` with
    `π_t(T_k) ≥ π(T_k) + 2^4 (t - 1) + R`. -/
theorem Tk_unbounded_additive_violation (R : Nat) :
    ∃ (k : Nat) (hk : 2 ≤ k) (t : Nat), 1 ≤ t ∧
      let G := TkGraph k
      let hconn := TkGraph_connected hk
      HasDiam G 4 ∧
      piK G hconn 1 + 2 ^ 4 * (t - 1) + R ≤ piK G hconn t := by
  let m := 76 + R
  have hm : 76 ≤ m := by omega
  refine ⟨5 * m, by omega, 3 * m + 1, by omega, ?_⟩
  have he := Tk_mult5_excess m hm
  exact ⟨he.1, by dsimp only [m] at he ⊢; omega⟩

/-- Formal statement of Herscovici–Hester–Hurlbert Conjecture 3.7 (`arXiv:0905.3949`, §3.2):
    for every finite simple connected graph `G` of diameter `D` and every `t ≥ 1`,
    `π_t(G) ≤ π(G) + (t - 1) * 2^D`. -/
def HHH_Conj_3_7 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (hconn : Connected G) (D : Nat),
    HasDiam G D → ∀ t : Nat, 1 ≤ t → piK G hconn t ≤ piK G hconn 1 + (t - 1) * 2 ^ D

/-- Formal statement of Herscovici–Hester–Hurlbert Conjecture 3.6 (`arXiv:0905.3949`, §3.2):
    for every finite simple connected graph `G` of diameter `D` and every `t ≥ 1`,
    `π_{t+1}(G) ≤ π_t(G) + 2^D`. -/
def HHH_Conj_3_6 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (hconn : Connected G) (D : Nat),
    HasDiam G D → ∀ t : Nat, 1 ≤ t → piK G hconn (t + 1) ≤ piK G hconn t + 2 ^ D

/-- Explicit refutation of HHH Conjecture 3.7. -/
theorem refutes_HHH_Conj_3_7 : ¬ HHH_Conj_3_7 := by
  intro hconj
  have h400 := Tk_k400_theorem
  have hbound := hconj (TkVert 400) (TkGraph 400) (TkGraph_connected (by omega)) 4 h400.2.1 241 (by omega)
  exact h400.2.2.2.2 (by rw [Nat.mul_comm] at hbound; exact hbound)

/-- Explicit refutation of HHH Conjecture 3.6 (via the consecutive increment ≥ 17 on `T_400`). -/
theorem refutes_HHH_Conj_3_6 : ¬ HHH_Conj_3_6 := by
  intro hconj
  rcases Tk_k400_consecutive_increment_ge_17 with ⟨j, hj1, _, hinc⟩
  have hdiam := TkGraph_diam_four (k := 400) (by omega)
  have hbound := hconj (TkVert 400) (TkGraph 400) (TkGraph_connected (by omega)) 4 hdiam j hj1
  omega

/-- General partition upper bound `π_k(G, r) ≤ k * π(G, r)` and `π_k(G) ≤ k * π(G)`. -/
theorem subadditive_partition_upper_bound {V : Type} [DecidableEq V]
    (G : Graph V) (hconn : Connected G) (k : Nat) :
    (∀ r : V, piRooted G hconn r k ≤ k * piRooted G hconn r 1) ∧
    piK G hconn k ≤ k * piK G hconn 1 :=
  ⟨fun r => piRooted_mul_le G hconn r k, piK_mul_le G hconn k⟩

end GraphPebbling.PaperC
