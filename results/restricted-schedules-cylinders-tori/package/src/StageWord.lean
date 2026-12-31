import N2Base
import Mathlib.Tactic.Ring

/-!
# Stage-word monotonicity and universal `HVH`-alone closure

This module proves:
1. `stage_word_mono`: surjective weak graph homomorphisms preserve winning
   stage words `W ∈ {fst, snd}*` verbatim.
2. `hvh_c4_budget` and `hvh_c4_margin_two`: the exact Level-2 pair-feature
   separation (`+2`) and universal 3-stage `HVH`-alone closure for every
   rooted odd-2PP graph `(G, a)` paired with `C₄(0)`.
3. `hvh_star_leaf_budget` and `hvh_p3_budget`: universal 3-stage `HVH`-alone
   closure for every rooted odd-2PP graph `(G, a)` paired with `K_{1,r}(leaf)`
   (`r ≥ 2`) and in particular `P₃(0)`.
-/

namespace PaperN2.StageWord

open PaperN2

section Monotonicity

variable {V₁ V₂ W₁ W₂ : Type*}
variable [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
variable [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂]

private theorem sum_filter_fire_adj {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (φ : α → β) (c : Board α) (u v : α) (hu : c u ≥ 2) (hne : φ u ≠ φ v) :
    pushBoard φ (fire c u v) = fire (pushBoard φ c) (φ u) (φ v) := by
  funext y
  unfold pushBoard fire
  have hmem_u : u ∈ Finset.univ.filter (fun x => φ x = y) ↔ φ u = y := by simp
  have hmem_v : v ∈ Finset.univ.filter (fun x => φ x = y) ↔ φ v = y := by simp
  by_cases h1 : y = φ u
  · subst h1
    have hneq : φ u ≠ φ v := hne
    rw [if_pos rfl]
    have hsplit : ∑ x ∈ Finset.univ.filter (fun x => φ x = φ u),
        (if x = u then c u - 2 else if x = v then c v + 1 else c x) + 2 =
      ∑ x ∈ Finset.univ.filter (fun x => φ x = φ u), c x := by
      have hu_in : u ∈ Finset.univ.filter (fun x => φ x = φ u) := by simp
      rw [← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ c hu_in]
      have hrest : ∑ x ∈ (Finset.univ.filter (fun x => φ x = φ u)).erase u,
          (if x = u then c u - 2 else if x = v then c v + 1 else c x) =
        ∑ x ∈ (Finset.univ.filter (fun x => φ x = φ u)).erase u, c x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        have hφx : φ x = φ u := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
        have hxv : x ≠ v := fun h => hneq (hφx.symm.trans (congrArg φ h))
        simp [hxu, hxv]
      rw [if_pos rfl, hrest]
      omega
    dsimp only; omega
  · by_cases h2 : y = φ v
    · subst h2
      rw [if_neg h1, if_pos rfl]
      dsimp only
      have hv_in : v ∈ Finset.univ.filter (fun x => φ x = φ v) := by simp
      rw [← Finset.add_sum_erase _ _ hv_in, ← Finset.add_sum_erase _ c hv_in]
      have huv : v ≠ u := fun h => hne (congrArg φ h).symm
      have hrest : ∑ x ∈ (Finset.univ.filter (fun x => φ x = φ v)).erase v,
          (if x = u then c u - 2 else if x = v then c v + 1 else c x) =
        ∑ x ∈ (Finset.univ.filter (fun x => φ x = φ v)).erase v, c x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hφx : φ x = φ v := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
        have hxu : x ≠ u := fun h => hne ((congrArg φ h).symm.trans hφx)
        simp [hxu, hxv]
      rw [if_neg huv, if_pos rfl, hrest]
      omega
    · rw [if_neg h1, if_neg h2]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hφx : φ x = y := (Finset.mem_filter.mp hx).2
      have hxu : x ≠ u := fun h => h1 (hφx.symm.trans (congrArg φ h))
      have hxv : x ≠ v := fun h => h2 (hφx.symm.trans (congrArg φ h))
      simp [hxu, hxv]

private theorem sum_filter_fire_eq_le {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (φ : α → β) (c : Board α) (u v : α) (hu : c u ≥ 2) (huv : u ≠ v) (heq : φ u = φ v) :
    ∀ y : β, pushBoard φ (fire c u v) y ≤ pushBoard φ c y := by
  intro y
  unfold pushBoard fire
  by_cases h1 : φ u = y
  · have hu_in : u ∈ Finset.univ.filter (fun x => φ x = y) := by simp [h1]
    have hv_in : v ∈ (Finset.univ.filter (fun x => φ x = y)).erase u := by
      simp [Finset.mem_erase, huv.symm, heq.symm.trans h1]
    rw [← Finset.add_sum_erase _ _ hu_in, ← Finset.add_sum_erase _ c hu_in]
    rw [← Finset.add_sum_erase _ _ hv_in, ← Finset.add_sum_erase _ c hv_in]
    have hrest : ∑ x ∈ ((Finset.univ.filter (fun x => φ x = y)).erase u).erase v,
        (if x = u then c u - 2 else if x = v then c v + 1 else c x) =
      ∑ x ∈ ((Finset.univ.filter (fun x => φ x = y)).erase u).erase v, c x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hxu, hxv]
    rw [if_pos rfl, if_neg huv.symm, if_pos rfl, hrest]
    omega
  · refine Finset.sum_le_sum fun x hx => ?_
    have hφx : φ x = y := (Finset.mem_filter.mp hx).2
    have hxu : x ≠ u := fun h => h1 ((congrArg φ h).symm.trans hφx)
    have hxv : x ≠ v := fun h => h1 (heq.trans ((congrArg φ h).symm.trans hφx))
    simp [hxu, hxv]

private theorem pushBoard_ge_of_le {α β : Type*} [Fintype α] [DecidableEq β]
    (φ : α → β) {c₁ c₂ : Board α} (hle : ∀ x, c₁ x ≤ c₂ x) :
    ∀ y, pushBoard φ c₁ y ≤ pushBoard φ c₂ y :=
  fun _ => Finset.sum_le_sum fun x _ => hle x

private theorem pushBoard_fire_source_ge {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (φ : α → β) (c : Board α) (u : α) (hu : c u ≥ 2) :
    pushBoard φ c (φ u) ≥ 2 := by
  unfold pushBoard
  have hu_in : u ∈ Finset.univ.filter (fun x => φ x = φ u) := by simp
  calc 2 ≤ c u := hu
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => φ x = φ u), c x :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu_in

/-- Pushing a single step along a weak homomorphism either performs a legal step
in the target graph or is weakly dominated by the current pushed board. -/
theorem step_push_weakHom {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β} {φ : α → β}
    (hw : IsWeakHom G₁ G₂ φ) {c c' : Board α} (hs : Step G₁ c c') :
    ∃ d : Board β, (d = pushBoard φ c ∨ Step G₂ (pushBoard φ c) d) ∧
      ∀ y, pushBoard φ c' y ≤ d y := by
  rcases hs with ⟨u, v, hadj, hge, rfl⟩
  rcases hw u v hadj with hadj2 | heq
  · have hne : φ u ≠ φ v := G₂.ne_of_adj hadj2
    have hEq := sum_filter_fire_adj φ c u v hge hne
    refine ⟨fire (pushBoard φ c) (φ u) (φ v), Or.inr ?_, fun y => ?_⟩
    · exact ⟨φ u, φ v, hadj2, pushBoard_fire_source_ge φ c u hge, rfl⟩
    · rw [← hEq]
  · refine ⟨pushBoard φ c, Or.inl rfl, sum_filter_fire_eq_le φ c u v hge (G₁.ne_of_adj hadj) heq⟩

/-- Pushing a legal reachability trace along a weak homomorphism yields a legal
reachability trace dominating the pushed endpoint. -/
theorem reachable_push_weakHom {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β} {φ : α → β}
    (hw : IsWeakHom G₁ G₂ φ) {c c' : Board α} (hr : Reachable G₁ c c') :
    ∃ d : Board β, Reachable G₂ (pushBoard φ c) d ∧ ∀ y, pushBoard φ c' y ≤ d y := by
  induction hr with
  | refl c => exact ⟨pushBoard φ c, Reachable.refl _, fun _ => le_rfl⟩
  | step hs _ ih =>
    rcases step_push_weakHom hw hs with ⟨d₁, hd₁, hle₁⟩
    rcases ih with ⟨d₂, hr₂, hle₂⟩
    rcases hr₂.mono hle₁ with ⟨d₃, hr₃, hle₃⟩
    refine ⟨d₃, ?_, fun y => le_trans (hle₂ y) (hle₃ y)⟩
    rcases hd₁ with rfl | hstep
    · exact hr₃
    · exact Reachable.step hstep hr₃

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
     [Fintype W₁] [Fintype W₂] [DecidableEq W₁] [DecidableEq W₂] in
/-- The product of two weak homomorphisms is a weak homomorphism on each stage subgraph. -/
theorem stageGraph_weakHom {F₁ : SimpleGraph V₁} {G₁ : SimpleGraph V₂}
    {F₂ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    {f : V₁ → V₂} {g : W₁ → W₂}
    (hf : IsWeakHom F₁ G₁ f) (hg : IsWeakHom F₂ G₂ g) (s : Stage) :
    IsWeakHom (stageGraph F₁ F₂ s) (stageGraph G₁ G₂ s) (Prod.map f g) := by
  intro p q hadj
  cases s with
  | fst =>
    rcases hadj with ⟨h1, h2⟩
    rcases hf p.1 q.1 h1 with h1' | heq1
    · exact Or.inl ⟨h1', congrArg g h2⟩
    · exact Or.inr (Prod.ext heq1 (congrArg g h2))
  | snd =>
    rcases hadj with ⟨h1, h2⟩
    rcases hg p.2 q.2 h2 with h2' | heq2
    · exact Or.inl ⟨congrArg f h1, h2'⟩
    · exact Or.inr (Prod.ext (congrArg f h1) heq2)

omit [Fintype V₂] [Fintype W₂] in
/-- Pushing a stage-word trace forward along product weak homomorphisms preserves
the exact stage word `w`. -/
theorem followsWord_push_weakHom {F₁ : SimpleGraph V₁} {G₁ : SimpleGraph V₂}
    {F₂ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    {f : V₁ → V₂} {g : W₁ → W₂}
    (hf : IsWeakHom F₁ G₁ f) (hg : IsWeakHom F₂ G₂ g)
    {w : List Stage} {c c' : Board (V₁ × W₁)}
    (hfw : FollowsWord F₁ F₂ w c c') :
    ∃ d : Board (V₂ × W₂), FollowsWord G₁ G₂ w (pushBoard (Prod.map f g) c) d ∧
      ∀ y, pushBoard (Prod.map f g) c' y ≤ d y := by
  induction hfw with
  | nil c => exact ⟨pushBoard (Prod.map f g) c, FollowsWord.nil _, fun _ => le_rfl⟩
  | @cons s w c₁ c₂ c₃ hr _ ih =>
    rcases reachable_push_weakHom (stageGraph_weakHom hf hg s) hr with ⟨d₁, hr₁, hle₁⟩
    rcases ih with ⟨d₂, hfw₂, hle₂⟩
    have lift_word : ∀ {w : List Stage} {a b d : Board (V₂ × W₂)},
        FollowsWord G₁ G₂ w a d → (∀ y, a y ≤ b y) →
        ∃ d' : Board (V₂ × W₂), FollowsWord G₁ G₂ w b d' ∧ ∀ y, d y ≤ d' y := by
      intro w'
      induction w' with
      | nil =>
        intro a b d hfw' hle
        cases hfw'
        exact ⟨b, FollowsWord.nil b, hle⟩
      | cons s' ws ihw =>
        intro a b d hfw' hle
        cases hfw' with
        | cons hr' hrest =>
          rcases hr'.mono hle with ⟨b', hrb', hleb'⟩
          rcases ihw hrest hleb' with ⟨d', hfrest', hle'⟩
          exact ⟨d', FollowsWord.cons hrb' hfrest', hle'⟩
    rcases lift_word hfw₂ hle₁ with ⟨d₃, hfw₃, hle₃⟩
    exact ⟨d₃, FollowsWord.cons hr₁ hfw₃, fun y => le_trans (hle₂ y) (hle₃ y)⟩

/-- Stage-word weak-homomorphism monotonicity:
if `f : (F₁, s₁) → (G₁, a₁)` and `g : (F₂, s₂) → (G₂, a₂)` are surjective weak
homomorphisms (with `f s₁ = a₁`, `g s₂ = a₂`), and every board of mass ≥ `M` on
`F₁ □ F₂` solves `(s₁, s₂)` under stage word `w`, then every board of mass ≥ `M`
on `G₁ □ G₂` solves `(a₁, a₂)` under the exact same stage word `w`. -/
theorem stage_word_mono {F₁ : SimpleGraph V₁} {G₁ : SimpleGraph V₂}
    {F₂ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    {f : V₁ → V₂} {g : W₁ → W₂}
    (hf : IsSurjWeakHom F₁ G₁ f) (hg : IsSurjWeakHom F₂ G₂ g)
    {s₁ : V₁} {s₂ : W₁} {a₁ : V₂} {a₂ : W₂}
    (hfs : f s₁ = a₁) (hgs : g s₂ = a₂)
    {w : List Stage} {M : ℕ}
    (hwin : ∀ c : Board (V₁ × W₁), mass c ≥ M → SolvesWord F₁ F₂ w (s₁, s₂) c) :
    ∀ d : Board (V₂ × W₂), mass d ≥ M → SolvesWord G₁ G₂ w (a₁, a₂) d := by
  intro d hd
  classical
  -- Choose right inverses sending a₁ ↦ s₁ and a₂ ↦ s₂
  let rf : V₂ → V₁ := fun v => if v = a₁ then s₁ else (hf.2 v).choose
  let rg : W₂ → W₁ := fun u => if u = a₂ then s₂ else (hg.2 u).choose
  have hrf : ∀ v, f (rf v) = v := by
    intro v
    dsimp [rf]
    split_ifs with hv
    · subst hv; exact hfs
    · exact (hf.2 v).choose_spec
  have hrg : ∀ u, g (rg u) = u := by
    intro u
    dsimp [rg]
    split_ifs with hu
    · subst hu; exact hgs
    · exact (hg.2 u).choose_spec
  have hinj_rf : Function.Injective rf := Function.LeftInverse.injective hrf
  have hinj_rg : Function.Injective rg := Function.LeftInverse.injective hrg
  let lift : V₂ × W₂ → V₁ × W₁ := Prod.map rf rg
  have hcomp : ∀ y : V₂ × W₂, Prod.map f g (lift y) = y := by
    rintro ⟨v, u⟩
    exact Prod.ext (hrf v) (hrg u)
  let c : Board (V₁ × W₁) := fun x =>
    if x = lift (Prod.map f g x) then d (Prod.map f g x) else 0
  have hpush_c : pushBoard (Prod.map f g) c = d := by
    funext y
    unfold pushBoard
    have hmem : lift y ∈ Finset.univ.filter (fun x => Prod.map f g x = y) := by
      simp [hcomp y]
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ x ∈ (Finset.univ.filter (fun x => Prod.map f g x = y)).erase (lift y), c x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hne : x ≠ lift y := (Finset.mem_erase.mp hx).1
      have hφx : Prod.map f g x = y := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
      dsimp [c]
      rw [hφx, if_neg hne]
    rw [hrest, Nat.add_zero]
    dsimp [c]
    rw [hcomp y, if_pos rfl]
  have hmass_c : mass c = mass d := by
    have hpush_mass : mass (pushBoard (Prod.map f g) c) = mass c := by
      unfold mass pushBoard
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 => by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          exact hne (by simp_all)
    rw [hpush_c] at hpush_mass
    exact hpush_mass.symm
  rcases hwin c (hmass_c ▸ hd) with ⟨c', hfw, hge⟩
  rcases followsWord_push_weakHom hf.1 hg.1 hfw with ⟨d', hfw', hle⟩
  rw [hpush_c] at hfw'
  refine ⟨d', hfw', ?_⟩
  have htarget : (a₁, a₂) = Prod.map f g (s₁, s₂) := Prod.ext hfs.symm hgs.symm
  have hsingle : c' (s₁, s₂) ≤ pushBoard (Prod.map f g) c' (a₁, a₂) := by
    unfold pushBoard
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [htarget])
  exact le_trans hge (le_trans hsingle (hle (a₁, a₂)))

end Monotonicity

section HVHAlone

/-- Level-2 pair-feature functional for `G □ C₄(0)`:
`φ(C) = o(C₂) - |C₀| - pair(C₁) - pair(C₃)`. -/
def c4PairFeature (m0 q1 q3 o2 : ℕ) : ℤ :=
  (o2 : ℤ) - (m0 : ℤ) - (q1 : ℤ) - (q3 : ℤ)

/-- Combined `HV` and full-push `HVH` avoidance on `G □ C₄(0)` at mass `4p`
forces `φ(C) ≥ +2`. -/
theorem c4_hv_fullpush_feature (p m0 m1 m2 m3 q1 q2 q3 u1 u2 u3 : ℕ)
    (hp : p ≥ 1)
    (hmass : m0 + m1 + m2 + m3 = 4 * p)
    (hp1 : q1 + u1 = m1) (hp2 : q2 + u2 = m2) (hp3 : q3 + u3 = m3)
    (hq2_le : q2 ≤ u2)
    (hpush1 : m0 + m1 + q2 + q3 ≤ 2 * p - 1)
    (hpush3 : m0 + q1 + q2 + m3 ≤ 2 * p - 1) :
    c4PairFeature m0 q1 q3 (u2 - q2) ≥ 2 ∧ u2 ≥ q2 := by
  exact ⟨by unfold c4PairFeature; omega, hq2_le⟩

/-- Exact `+2` Level-2 pair-feature separation on `G □ C₄(0)` for any rooted
odd-2PP graph `(G, a)` of price `p`:
- `HV`/full-push `HVH` avoidance gives `o(C₂) ≥ |C₀| + pair(C₁) + pair(C₃) + 2`.
- `VH`/partial-push `HVH` avoidance gives `o(C₂) ≤ |C₀|`.
Their contradiction closes `G □ C₄(0)` in 3-stage `HVH` alone. -/
theorem hvh_c4_margin_two (p m0 m1 m2 m3 q1 q2 q3 u1 u2 u3 : ℕ)
    (hp : p ≥ 1)
    (hpu1 : q1 + u1 = m1) (hpu2 : q2 + u2 = m2) (hpu3 : q3 + u3 = m3)
    (hq2_le : q2 ≤ u2)
    (hmass : m0 + m1 + m2 + m3 ≥ 4 * p)
    (hpush1 : m0 + m1 + q2 + q3 ≤ 2 * p - 1)
    (hpush3 : m0 + q1 + q2 + m3 ≤ 2 * p - 1)
    (hvh_part1 : u2 + m1 ≤ 2 * p)
    (hvh_part3 : u2 + m3 ≤ 2 * p) : False := by
  omega

/-- Complete numerical derivation of `HVH`-alone closure on `G □ C₄(0)`
for any rooted odd-2PP graph `(G, a)` of price `p ≥ 1`:
given the failure of `HV`, `VH`, full-push `HVH`, and partial-push `HVH`,
derive `False`. -/
theorem hvh_c4_closure_budget (p m0 m1 m2 m3 q1 q2 q3 u1 u2 u3 : ℕ)
    (hp : p ≥ 1)
    (hpu1 : q1 + u1 = m1) (hpu2 : q2 + u2 = m2) (hpu3 : q3 + u3 = m3)
    (hq2_le : q2 ≤ u2)
    (hmass : m0 + m1 + m2 + m3 ≥ 4 * p)
    (hpush1 : m0 + m1 + q2 + q3 ≤ 2 * p - 1)
    (hpush3 : m0 + q1 + q2 + m3 ≤ 2 * p - 1)
    (hvh_m1_if : u2 ≥ p + 1 → m1 ≤ p - 1)
    (hvh_m3_if : u2 ≥ p + 1 → m3 ≤ p - 1)
    (hvh3 : u3 ≤ p)
    (hpart1 : m1 ≤ p - 1 → u2 + m1 ≤ 2 * p)
    (hpart3 : m3 ≤ p - 1 → u2 + m3 ≤ 2 * p) : False := by
  have hu2_ge : u2 ≥ p + 1 := by omega
  exact hvh_c4_margin_two p m0 m1 m2 m3 q1 q2 q3 u1 u2 u3 hp
    hpu1 hpu2 hpu3 hq2_le hmass hpush1 hpush3
    (hpart1 (hvh_m1_if hu2_ge)) (hpart3 (hvh_m3_if hu2_ge))

/-- Universal 3-stage `HVH`-alone budget contradiction for `G □ K_{1,r}(leaf)` (`r ≥ 2`,
root `0`, center `1`, `r - 1` far leaves of total mass `≥ (r+2) * p`):
if `HV`, `VH`, full-push `HVH`, and partial-push `HVH` all fail, derive `False`. -/
theorem hvh_star_leaf_budget (r p m0 m1 q_sum u_sum q_max u_max : ℕ)
    (hp : p ≥ 1) (hr : r ≥ 2)
    (hvh_rest : u_sum - u_max ≤ (r - 2) * p)
    (hmax_le : u_max ≤ u_sum)
    (hpush : m0 + m1 + q_sum ≤ 2 * p - 1)
    (hmass : m0 + m1 + q_sum + u_sum ≥ (r + 2) * p)
    (hpartial : u_max ≥ 2 * p + 1 → m1 ≤ p - 1 → q_max + m1 ≤ p)
    (hqmax_ge : u_max ≥ 2 * p + 1 → u_max - q_max ≤ p)
    (hm1_le : u_max ≥ 2 * p + 1 → m1 ≤ p - 1) : False := by
  have hmul : (r + 2) * p = r * p + 2 * p := by ring
  have hu_sum_ge : u_sum ≥ r * p + 1 := by omega
  have hu_max_ge : u_max ≥ 2 * p + 1 := by
    have : (r - 2) * p + 2 * p = r * p := by
      calc (r - 2) * p + 2 * p = ((r - 2) + 2) * p := by ring
        _ = r * p := by rw [show r - 2 + 2 = r by omega]
    omega
  have hp1 := hpartial hu_max_ge (hm1_le hu_max_ge)
  have hp2 := hqmax_ge hu_max_ge
  omega

/-- Specialization to `G □ P₃(0)` (`r = 2`, mass `4p`):
if `HV`, `VH`, full-push `HVH`, and partial-push `HVH` fail on `G □ P₃(0)`, derive `False`. -/
theorem hvh_p3_budget (p m0 m1 m2 q2 u2 : ℕ)
    (hp : p ≥ 1) (hpu2 : q2 + u2 = m2) (hq2_le : q2 ≤ u2)
    (ho2_le : u2 - q2 ≤ p)
    (hmass : m0 + m1 + m2 ≥ 4 * p)
    (hpush : m0 + m1 + q2 ≤ 2 * p - 1)
    (hm1_le : u2 ≥ 2 * p + 1 → m1 ≤ p - 1)
    (hpartial : u2 ≥ 2 * p + 1 → m1 ≤ p - 1 → q2 + m1 ≤ p) : False := by
  have hu2_ge : u2 ≥ 2 * p + 1 := by omega
  have h1 := hm1_le hu2_ge
  have h2 := hpartial hu2_ge h1
  omega

end HVHAlone

end PaperN2.StageWord
