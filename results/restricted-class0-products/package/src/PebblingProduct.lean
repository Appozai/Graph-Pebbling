import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

open Finset BigOperators

namespace PaperT2

/-- A pebble configuration (stock) on vertex set `V`. -/
abbrev Cfg (V : Type*) := V → ℕ

/-- Total mass of a configuration on a finite vertex set. -/
def mass {V : Type*} [Fintype V] (C : Cfg V) : ℕ := ∑ v : V, C v

/-- Mass of a configuration restricted to a finset `S`. -/
def massOn {V : Type*} (C : Cfg V) (S : Finset V) : ℕ := ∑ v ∈ S, C v

/-- Unit configuration placing one pebble at `v`. -/
def single {V : Type*} [DecidableEq V] (v : V) : Cfg V :=
  fun x => if x = v then 1 else 0

/-- Support of a configuration. -/
def supp {V : Type*} [Fintype V] (C : Cfg V) : Finset V :=
  Finset.univ.filter fun v => 0 < C v

/-- Closed neighborhood `N[D]` in a simple graph `G`. -/
def closedNhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- Exterior boundary `Γ(D) = N[D] \ D`. -/
def bdry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  closedNhd G D \ D

/-- Result of firing one pebble from `u` to `v`. -/
def move {V : Type*} [DecidableEq V] (C : Cfg V) (u v : V) : Cfg V :=
  fun x =>
    if x = u then C u - 2
    else if x = v then C v + 1
    else C x

/-- One legal pebbling step on `G`. -/
inductive Step {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Cfg V → Cfg V → Prop
  | fire {C : Cfg V} {u v : V} (hadj : G.Adj u v) (hge : 2 ≤ C u) : Step G C (move C u v)

/-- Multi-step reachability under legal pebbling moves. -/
def Reach {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Cfg V → Cfg V → Prop :=
  Relation.ReflTransGen (Step G)

/-- One legal pebbling step whose source lies in `S`. -/
inductive StepFrom {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Set V) :
    Cfg V → Cfg V → Prop
  | fire {C : Cfg V} {u v : V} (hu : u ∈ S) (hadj : G.Adj u v) (hge : 2 ≤ C u) :
      StepFrom G S C (move C u v)

/-- Reachability using only moves originating in `S`. -/
def ReachFrom {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Set V) :
    Cfg V → Cfg V → Prop :=
  Relation.ReflTransGen (StepFrom G S)

/-- `C` can deliver at least `k` pebbles to `r` on `G`. -/
def Delivers {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) (r : V) (k : ℕ) : Prop :=
  ∃ C', Reach G C C' ∧ k ≤ C' r

/-- `C` can deliver at least `k` pebbles to `r` using only moves originating in `S`. -/
def DeliversFrom {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Set V)
    (C : Cfg V) (r : V) (k : ℕ) : Prop :=
  ∃ C', ReachFrom G S C C' ∧ k ≤ C' r

/-- `C` solves root `r` (delivers at least 1 pebble). -/
def Solves {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) (r : V) : Prop :=
  Delivers G C r 1

/-- `C` avoids root `r` (never delivers a pebble). -/
def Avoider {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) (r : V) : Prop :=
  ¬ Solves G C r

/-- Set of vertices individually reachable from `C` on `G`. -/
noncomputable def reachSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v => Solves G C v

lemma mem_reachSet_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Cfg V} {v : V} : v ∈ reachSet G C ↔ Solves G C v := by
  classical
  simp [reachSet]

/-- Set of active vertices (those that can ever hold at least 2 pebbles from `C`). -/
def Active {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) : Set V :=
  {v | Delivers G C v 2}

/-- `p` is an upper bound on the rooted pebbling number `π(G, r)`. -/
def IsRootedPebblingBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  ∀ C : Cfg V, p ≤ mass C → Solves G C r

/-- Rooted Class 0: `π(G, r) ≤ |V|`. -/
def IsRootedClass0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) : Prop :=
  IsRootedPebblingBound G r (Fintype.card V)

/-- `s` is an admissible price at root `r` for threshold `p`:
    `|C| ≤ p - 1 + s * h_r(C)` for every stock `C`. -/
def IsAdmissiblePrice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p s : ℕ) : Prop :=
  ∀ (C : Cfg V) (k : ℕ), (∀ j, Delivers G C r j → j ≤ k) → mass C ≤ p - 1 + s * k

/-- `D` is an eligible firing region avoiding root `r`. -/
def IsEligible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (D : Finset V) : Prop :=
  D.Nonempty ∧ (G.induce (D : Set V)).Connected ∧ r ∉ closedNhd G D

/-- A stock `C` is trapped in `D` if it is supported in `D` and cannot deliver 2 pebbles
    to any boundary vertex `g ∈ Γ(D)` using only moves originating in `D`. -/
def IsTrapped {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (C : Cfg V) : Prop :=
  (∀ v ∉ D, C v = 0) ∧ (∀ g ∈ bdry G D, ¬ DeliversFrom G (D : Set V) C g 2)

/-- Cartesian product `G □ H` as a `SimpleGraph` on `V × W`. -/
def cartProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact H.loopless.irrefl p.2 h2
    · exact G.loopless.irrefl p.1 h2⟩

instance cartProdDecidableAdj {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (cartProd G H).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ = _ ∧ H.Adj _ _) ∨ (_ = _ ∧ G.Adj _ _)))

/-! ### Basic move, reachability, and padding lemmas -/

lemma move_src {V : Type*} [DecidableEq V] (C : Cfg V) (u v : V) :
    move C u v u = C u - 2 := by
  simp [move]

lemma move_dst {V : Type*} [DecidableEq V] (C : Cfg V) {u v : V} (hne : v ≠ u) :
    move C u v v = C v + 1 := by
  simp [move, hne]

lemma move_other {V : Type*} [DecidableEq V] (C : Cfg V) {u v x : V}
    (hu : x ≠ u) (hv : x ≠ v) : move C u v x = C x := by
  simp [move, hu, hv]

lemma reach_refl {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Cfg V) :
    Reach G C C := Relation.ReflTransGen.refl

lemma reachFrom_refl {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Set V) (C : Cfg V) :
    ReachFrom G S C C := Relation.ReflTransGen.refl

lemma reachFrom_to_reach {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {C C' : Cfg V} (h : ReachFrom G S C C') : Reach G C C' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    cases hs with
    | fire _ hadj hge => exact Relation.ReflTransGen.tail ih (Step.fire hadj hge)

lemma reachFrom_unchanged {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {C C' : Cfg V} (h : ReachFrom G S C C') {x : V} (hx : x ∉ S) :
    C x ≤ C' x := by
  induction h with
  | refl => exact le_rfl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hu hadj _ =>
      have hne : x ≠ u := fun heq => hx (heq ▸ hu)
      by_cases hv : x = v
      · subst hv; rw [move_dst Cmid hne]; omega
      · rw [move_other Cmid hne hv]; exact ih

lemma reachFrom_eq_outside_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    {C C' : Cfg V} (h : ReachFrom G (D : Set V) C C') {x : V} (hx : x ∉ closedNhd G D) :
    C' x = C x := by
  induction h with
  | refl => rfl
  | @tail Cmid _ _ hs ih =>
    cases hs with
    | @fire u v hu hadj _ =>
      have hne_u : x ≠ u := by
        intro heq; apply hx; subst heq
        simp only [closedNhd, mem_filter, mem_univ, true_and]; exact Or.inl hu
      have hne_v : x ≠ v := by
        intro heq; apply hx; subst heq
        simp only [closedNhd, mem_filter, mem_univ, true_and]; exact Or.inr ⟨u, hu, hadj⟩
      rw [move_other Cmid hne_u hne_v]; exact ih

/-- Firing from `D` cannot put two pebbles on any vertex outside `D` if `C` is trapped in `D`. -/
lemma trapped_reachFrom_outside_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} {C C' : Cfg V}
    (htrap : IsTrapped G D C) (hr : ReachFrom G (D : Set V) C C') {x : V} (hx : x ∉ D) :
    C' x ≤ 1 := by
  by_cases hN : x ∈ closedNhd G D
  · have hB : x ∈ bdry G D := Finset.mem_sdiff.mpr ⟨hN, hx⟩
    by_contra h2; push Not at h2
    exact htrap.2 x hB ⟨C', hr, by omega⟩
  · rw [reachFrom_eq_outside_closed hr hN, htrap.1 x hx]; omega

/-- First-departure principle: if `C` can reach `C'` with a step leaving `Sᶜ`,
    there is a first such step whose prefix stays inside `S` and delivers ≥ 2 to the source. -/
lemma first_departure_principle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {C C' : Cfg V} (hr : Reach G C C')
    (hdep : ¬ ReachFrom G S C C') :
    ∃ (C0 : Cfg V) (u : V), ReachFrom G S C C0 ∧ u ∉ S ∧ 2 ≤ C0 u := by
  induction hr with
  | refl => exact absurd Relation.ReflTransGen.refl hdep
  | @tail Cmid Cnext hpre hs ih =>
    by_cases hm : ReachFrom G S C Cmid
    · cases hs with
      | @fire u v hadj hge =>
        by_cases hu : u ∈ S
        · exact absurd (Relation.ReflTransGen.tail hm (StepFrom.fire hu hadj hge)) hdep
        · exact ⟨Cmid, u, hm, hu, hge⟩
    · exact ih hm

/-- If no play originating in `S` puts 2 pebbles on any vertex outside `S`,
    then every vertex outside `S` remains ≤ 1 and no move ever leaves `S`. -/
lemma stay_inside_of_no_departure {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {C : Cfg V}
    (hno : ∀ C0 u, ReachFrom G S C C0 → u ∉ S → C0 u ≤ 1) :
    ∀ C', Reach G C C' → ReachFrom G S C C' := by
  intro C' hr
  by_contra hdep
  obtain ⟨C0, u, hpre, hu, hge⟩ := first_departure_principle hr hdep
  have hle := hno C0 u hpre hu
  omega

/-- A stock trapped in `D` can never fire outside `D`, hence `R_G(C) ⊆ N_G[D]`. -/
lemma trapped_reach_eq_reachFrom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} {C : Cfg V}
    (htrap : IsTrapped G D C) :
    ∀ C', Reach G C C' → ReachFrom G (D : Set V) C C' :=
  stay_inside_of_no_departure (fun _ _ hr hu => trapped_reachFrom_outside_le_one htrap hr hu)

lemma trapped_reachSet_subset_closedNhd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} {C : Cfg V}
    (htrap : IsTrapped G D C) :
    reachSet G C ⊆ closedNhd G D := by
  intro v hv
  rw [mem_reachSet_iff] at hv
  obtain ⟨C', hr, hge⟩ := hv
  have hrf := trapped_reach_eq_reachFrom htrap C' hr
  by_contra hN
  rw [reachFrom_eq_outside_closed hrf hN, htrap.1 v (fun hd => hN (by simp [closedNhd, hd]))] at hge
  omega

/-- Adding `1` pebble at every vertex outside `closedNhd G D` (except root `r`) preserves
    avoidance of `r` whenever `C` is trapped in `D` and `r ∉ closedNhd G D`. -/
lemma pad_trapped_avoider {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} {r : V} {C : Cfg V}
    (hr_out : r ∉ closedNhd G D) (htrap : IsTrapped G D C) :
    let P : Cfg V := fun v => if v ∈ D then C v else if v ∈ closedNhd G D ∨ v = r then 0 else 1
    Avoider G P r := by
  intro P
  have hP_agree : ∀ v ∈ D, P v = C v := fun v hv => by simp [P, hv]
  have hno_dep : ∀ C0 u, ReachFrom G (D : Set V) P C0 → u ∉ (D : Set V) → C0 u ≤ 1 := by
    intro C0 u hrf hu
    have hsim : ∀ (C1 C2 : Cfg V), ReachFrom G (D : Set V) C1 C2 →
        ∀ (D1 : Cfg V), (∀ v ∈ D, D1 v = C1 v) →
        ∃ D2, ReachFrom G (D : Set V) D1 D2 ∧
          (∀ v ∈ D, D2 v = C2 v) ∧
          (∀ v ∉ D, D2 v + C1 v = D1 v + C2 v) := by
      intro C1 C2 h
      induction h with
      | refl =>
        intro D1 hD1
        exact ⟨D1, Relation.ReflTransGen.refl, hD1, fun v _ => by omega⟩
      | @tail Cm Cn _ hs ih =>
        intro D1 hD1
        obtain ⟨Dm, hDm, hagree, hdiff⟩ := ih D1 hD1
        cases hs with
        | @fire x y hx hadj hge =>
          have hge' : 2 ≤ Dm x := by rw [hagree x hx]; exact hge
          refine ⟨move Dm x y, Relation.ReflTransGen.tail hDm (StepFrom.fire hx hadj hge'), ?_, ?_⟩
          · intro v hv
            by_cases hvx : v = x
            · subst hvx; simp [move, hagree v hv]
            · by_cases hvy : v = y
              · subst hvy; simp [move, hvx, hagree v hv]
              · simp [move, hvx, hvy, hagree v hv]
          · intro v hv
            have hne_x : v ≠ x := fun heq => hv (heq ▸ hx)
            by_cases hvy : v = y
            · subst hvy
              have hd := hdiff v hv
              rw [move_dst Dm hne_x, move_dst Cm hne_x]
              omega
            · rw [move_other Dm hne_x hvy, move_other Cm hne_x hvy]
              exact hdiff v hv
    have hmono : ∀ (C1 C2 : Cfg V), ReachFrom G (D : Set V) C1 C2 →
        ∀ v ∉ D, C1 v ≤ C2 v := fun _ _ h _ hv => reachFrom_unchanged h hv
    obtain ⟨D0, hD0, _, hdiff⟩ := hsim P C0 hrf C (fun v hv => (hP_agree v hv).symm)
    have hle1 : D0 u ≤ 1 := trapped_reachFrom_outside_le_one htrap hD0 hu
    have hCu : C u = 0 := htrap.1 u hu
    have hd := hdiff u hu
    have hu' : u ∉ D := hu
    by_cases hN : u ∈ closedNhd G D
    · have hPu : P u = 0 := by simp [P, hu', hN]
      omega
    · have heq := reachFrom_eq_outside_closed hrf hN
      rw [heq]
      simp only [P, hu', hN, false_or, ↓reduceIte]
      split_ifs <;> omega
  intro ⟨C', hr, hge⟩
  have hrf := stay_inside_of_no_departure hno_dep C' hr
  have heq := reachFrom_eq_outside_closed hrf hr_out
  have hPr : P r = 0 := by
    have : r ∉ D := fun hd => hr_out (by simp [closedNhd, hd])
    simp [P, this, hr_out]
  omega

/-- Mass of any avoider is strictly below the rooted pebbling bound. -/
lemma mass_lt_of_avoider {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {p : ℕ} {C : Cfg V}
    (hp : IsRootedPebblingBound G r p) (hav : Avoider G C r) :
    mass C ≤ p - 1 := by
  by_contra h
  have hge : p ≤ mass C := by omega
  exact hav (hp C hge)

/-- Reachable-set lower bound:
    if `C` avoids `r` on a graph with `π(G, r) ≤ |V| + δ`, then `|C| ≤ |R_G(C)| + δ`. -/
lemma mass_le_reachSet_add_surplus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {δ : ℕ} {C : Cfg V}
    (hp : IsRootedPebblingBound G r (Fintype.card V + δ)) (hav : Avoider G C r) :
    mass C ≤ (reachSet G C).card + δ := by
  classical
  let R := reachSet G C
  let P : Cfg V := fun v => if v ∈ R then C v else if v = r then 0 else 1
  have hr_not_R : r ∉ R := by
    show r ∉ reachSet G C; rw [mem_reachSet_iff]; exact hav
  have hC_zero_out : ∀ v ∉ R, C v = 0 := by
    intro v hv
    by_contra hpos
    apply hv
    show v ∈ reachSet G C; rw [mem_reachSet_iff]
    exact ⟨C, reach_refl G C, Nat.pos_of_ne_zero hpos⟩
  have hsim_gen : ∀ C1 C2, ReachFrom G (R : Set V) C1 C2 →
      ∀ D1, ReachFrom G (R : Set V) C D1 → (∀ v ∈ R, D1 v = C1 v) →
      ∃ D2, ReachFrom G (R : Set V) C D2 ∧ (∀ v ∈ R, D2 v = C2 v) ∧
        (∀ v ∉ R, C2 v = C1 v) := by
    intro C1 C2 h
    induction h with
    | refl =>
      intro D1 hD1 hagree
      exact ⟨D1, hD1, hagree, fun _ _ => rfl⟩
    | @tail Cm Cn _ hs ih =>
      intro D1 hD1 hagree
      obtain ⟨Dm, hDm, hagree_m, hfix_m⟩ := ih D1 hD1 hagree
      cases hs with
      | @fire x y hx hadj hge =>
        have hge_m : 2 ≤ Dm x := by rw [hagree_m x hx]; exact hge
        have hy_R : y ∈ R := by
          show y ∈ reachSet G C; rw [mem_reachSet_iff]
          exact ⟨move Dm x y,
            Relation.ReflTransGen.tail (reachFrom_to_reach hDm) (Step.fire hadj hge_m),
            by rw [move_dst Dm hadj.ne.symm]; omega⟩
        refine ⟨move Dm x y,
          Relation.ReflTransGen.tail hDm (StepFrom.fire hx hadj hge_m), ?_, ?_⟩
        · intro v hv
          by_cases hvx : v = x
          · subst hvx; simp [move, hagree_m v hv]
          · by_cases hvy : v = y
            · subst hvy; simp [move, hvx, hagree_m v hv]
            · simp [move, hvx, hvy, hagree_m v hv]
        · intro v hv
          have hne_x : v ≠ x := fun heq => hv (heq ▸ hx)
          have hne_y : v ≠ y := fun heq => hv (heq ▸ hy_R)
          rw [move_other Cm hne_x hne_y]
          exact hfix_m v hv
  have hP_avoid : Avoider G P r := by
    have hno_dep : ∀ C0 u, ReachFrom G (R : Set V) P C0 → u ∉ (R : Set V) → C0 u ≤ 1 := by
      intro C0 u hrf hu
      obtain ⟨_, _, _, hfix⟩ := hsim_gen P C0 hrf C Relation.ReflTransGen.refl
        (fun v hv => by simp [P, hv])
      have hu' : u ∉ R := hu
      rw [hfix u hu']
      simp only [P, hu', ↓reduceIte]
      split_ifs <;> omega
    intro ⟨C', hr, hge⟩
    have hrf := stay_inside_of_no_departure hno_dep C' hr
    obtain ⟨_, _, _, hfix⟩ := hsim_gen P C' hrf C Relation.ReflTransGen.refl
      (fun v hv => by simp [P, hv])
    rw [hfix r hr_not_R] at hge
    simp [P, hr_not_R] at hge
  have hP_mass_lt : mass P ≤ Fintype.card V + δ - 1 := mass_lt_of_avoider hp hP_avoid
  have hP_mass_eq : mass P + (R.card + 1) = mass C + Fintype.card V := by
    have h1 : mass P = (∑ v ∈ R, C v) + (Finset.univ \ (R ∪ {r})).card := by
      simp only [mass, P]
      have hsplit : ∑ v : V, (if v ∈ R then C v else if v = r then 0 else 1) =
          (∑ v ∈ R, C v) + ∑ v ∈ Finset.univ \ R, (if v = r then 0 else 1) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ R), add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun v hv => by simp [hv]
        · exact Finset.sum_congr rfl fun v hv => by
            have hnR : v ∉ R := (Finset.mem_sdiff.mp hv).2
            simp [hnR]
      rw [hsplit]
      congr 1
      have : ∑ v ∈ Finset.univ \ R, (if v = r then 0 else 1) =
          ((Finset.univ \ R).filter (· ≠ r)).card := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun v _ => by by_cases h : v = r <;> simp [h]
      rw [this]
      congr 1
      ext v
      simp [and_comm]
    have hC_mass : mass C = ∑ v ∈ R, C v := by
      simp only [mass]
      rw [← Finset.sum_sdiff (Finset.subset_univ R)]
      have hz : ∑ v ∈ Finset.univ \ R, C v = 0 :=
        Finset.sum_eq_zero fun v hv => hC_zero_out v (Finset.mem_sdiff.mp hv).2
      omega
    have hcard : (Finset.univ \ (R ∪ {r})).card + (R.card + 1) = Fintype.card V := by
      have h1' : (R ∪ {r}).card = R.card + 1 := by
        rw [Finset.card_union_of_disjoint (by simp [hr_not_R]), Finset.card_singleton]
      have h2' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (R ∪ {r}))
      simp only [Finset.card_univ] at h2'
      omega
    omega
  change mass P + ((reachSet G C).card + 1) = mass C + Fintype.card V at hP_mass_eq
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- Exact closed neighborhood of a factor rectangle `univ ×ˢ A` in `G □ H`. -/
lemma closedNhd_factor_rect {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (A : Finset W) :
    closedNhd (cartProd G H) (Finset.univ ×ˢ A) = Finset.univ ×ˢ closedNhd H A := by
  ext ⟨u, v⟩
  simp only [closedNhd, mem_filter, mem_univ, true_and, mem_product]
  constructor
  · rintro (hv | ⟨⟨u', v'⟩, hv', h⟩)
    · exact Or.inl hv
    · rcases h with ⟨_, hadj⟩ | ⟨heq, _⟩
      · exact Or.inr ⟨v', hv', hadj⟩
      · exact Or.inl (by dsimp at heq; exact heq ▸ hv')
  · rintro (hv | ⟨v', hv', hadj⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨(u, v'), hv', Or.inl ⟨rfl, hadj⟩⟩

/-- Every guard of a rectangle `A ×ˢ B` in `G □ H` lies strictly in `(bdry A × B) ∪ (A × bdry B)`. -/
lemma bdry_rect_mem_or {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (A : Finset V) (B : Finset W)
    {u : V} {v : W} (hg : (u, v) ∈ bdry (cartProd G H) (A ×ˢ B)) :
    (u ∈ bdry G A ∧ v ∈ B) ∨ (u ∈ A ∧ v ∈ bdry H B) := by
  simp only [bdry, mem_sdiff, closedNhd, mem_filter, mem_univ, true_and, mem_product] at hg
  obtain ⟨hmem, hnot⟩ := hg
  rcases hmem with hAB | ⟨⟨u', v'⟩, ⟨hu', hv'⟩, h⟩
  · exact absurd hAB hnot
  · rcases h with ⟨heq, hadj⟩ | ⟨heq, hadj⟩
    · dsimp at heq; subst heq
      right
      refine ⟨hu', ?_⟩
      simp only [bdry, mem_sdiff, closedNhd, mem_filter, mem_univ, true_and]
      exact ⟨Or.inr ⟨v', hv', hadj⟩, fun hv => hnot ⟨hu', hv⟩⟩
    · dsimp at heq; subst heq
      left
      refine ⟨?_, hv'⟩
      simp only [bdry, mem_sdiff, closedNhd, mem_filter, mem_univ, true_and]
      exact ⟨Or.inr ⟨u', hu', hadj⟩, fun hu => hnot ⟨hu, hv'⟩⟩

/-- Exact cardinality of the exterior boundary of a rectangle `A ×ˢ B` in `G □ H`. -/
lemma card_bdry_rect {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (A : Finset V) (B : Finset W) :
    (bdry (cartProd G H) (A ×ˢ B)).card =
      (bdry G A).card * B.card + A.card * (bdry H B).card := by
  have heq : bdry (cartProd G H) (A ×ˢ B) = (bdry G A ×ˢ B) ∪ (A ×ˢ bdry H B) := by
    ext ⟨u, v⟩
    constructor
    · intro hg
      simp only [mem_union, mem_product]
      exact bdry_rect_mem_or G H A B hg
    · intro hu
      simp only [mem_union, mem_product] at hu
      simp only [bdry, mem_sdiff, closedNhd, mem_filter, mem_univ, true_and, mem_product] at hu ⊢
      rcases hu with ⟨⟨h1, h2⟩, hv⟩ | ⟨huA, ⟨h1, h2⟩⟩
      · refine ⟨?_, fun ⟨hA, _⟩ => h2 hA⟩
        rcases h1 with hA | ⟨u', hu', hadj⟩
        · exact absurd hA h2
        · exact Or.inr ⟨(u', v), ⟨hu', hv⟩, Or.inr ⟨rfl, hadj⟩⟩
      · refine ⟨?_, fun ⟨_, hB⟩ => h2 hB⟩
        rcases h1 with hB | ⟨v', hv', hadj⟩
        · exact absurd hB h2
        · exact Or.inr ⟨(u, v'), ⟨huA, hv'⟩, Or.inl ⟨rfl, hadj⟩⟩
  have hdisj : Disjoint (bdry G A ×ˢ B) (A ×ˢ bdry H B) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [mem_product, bdry, mem_sdiff] at h1 h2
    exact h1.1.2 h2.1
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]

/-- In a rectangle `A ×ˢ B`, a guard's neighbors inside `A ×ˢ B` lie in a single fibre:
    either `{u} ×ˢ (N_H(v) ∩ B)` (when `u ∈ A, v ∈ Γ(B)`) or `(N_G(u) ∩ A) ×ˢ {v}` (when `u ∈ Γ(A), v ∈ B`). -/
lemma rect_guard_neighbors_single_fibre {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (A : Finset V) (B : Finset W)
    {u : V} {v : W} (hg : (u, v) ∈ bdry (cartProd G H) (A ×ˢ B)) :
    (∀ x ∈ A, ∀ y ∈ B, (cartProd G H).Adj (x, y) (u, v) →
      (u ∈ bdry G A ∧ y = v ∧ G.Adj x u) ∨ (v ∈ bdry H B ∧ x = u ∧ H.Adj y v)) := by
  intro x hx y hy hadj
  have hor := bdry_rect_mem_or G H A B hg
  rcases hadj with ⟨hxu, hvy⟩ | ⟨hyv, hux⟩
  · subst hxu
    rcases hor with ⟨huB, _⟩ | ⟨_, hvB⟩
    · exact absurd hx (Finset.mem_sdiff.mp huB).2
    · exact Or.inr ⟨hvB, rfl, hvy⟩
  · subst hyv
    rcases hor with ⟨huB, _⟩ | ⟨_, hvB⟩
    · exact Or.inl ⟨huB, rfl, hux⟩
    · exact absurd hy (Finset.mem_sdiff.mp hvB).2

/-- Lifting a pebbling move in `G` to a fixed `H`-slice `G × {y}` of `G □ H`. -/
lemma step_lift_left {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    {C : Cfg (V × W)} {u u' : V} (y : W)
    (hadj : G.Adj u u') (hge : 2 ≤ C (u, y)) :
    Step (cartProd G H) C (move C (u, y) (u', y)) :=
  Step.fire (Or.inr ⟨rfl, hadj⟩) hge

/-- Lifting a pebbling move in `H` to a fixed `G`-column `{x} × H` of `G □ H`. -/
lemma step_lift_right {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    {C : Cfg (V × W)} (x : V) {v v' : W}
    (hadj : H.Adj v v') (hge : 2 ≤ C (x, v)) :
    Step (cartProd G H) C (move C (x, v) (x, v')) :=
  Step.fire (Or.inl ⟨rfl, hadj⟩) hge

end PaperT2
