/-!
# Core Graph-Pebbling Library (`core/PebblingCore.lean`)

Zero-dependency Lean 4.34.1 foundation for finite simple undirected graph pebbling,
multi-pebble delivery, general target distributions, Cartesian products, graph distances,
homomorphisms/isomorphisms, and exact pebbling numbers.

Designed to be shared cleanly across Papers C, D, E, F, G and Paper A's appendices,
while keeping Papers A (main) and B independently buildable with proved semantic bridges
in `core/Bridges.lean`.
-/

namespace GraphPebbling.Core

/-! ## 1. Finite Sums Over Lists -/

def total {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

@[simp] theorem total_nil {α : Type} (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_append {α : Type} (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih, Nat.add_assoc]

theorem total_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [total_cons]
    rw [h x (List.Mem.head rest), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem total_le_total {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [total_cons]
    exact Nat.add_le_add (h x (List.Mem.head rest)) (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [total_cons, ih]; omega

theorem total_scale_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp only [total_cons, ih, Nat.mul_add]

theorem total_const {α : Type} (xs : List α) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ rest ih => simp only [total_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

theorem total_zero_of_all_zero {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 0) : total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [total_cons, h x (List.Mem.head rest), Nat.zero_add]
    exact ih (fun y hy => h y (List.Mem.tail x hy))

theorem total_eq_zero_iff {α : Type} {xs : List α} {f : α → Nat} :
    total xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [total_cons, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨hx, hrest⟩ y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hrest y hy'
    · intro h
      exact ⟨h x (List.Mem.head rest), fun y hy => h y (List.Mem.tail x hy)⟩

theorem le_total_of_mem {α : Type} {xs : List α} {f : α → Nat} {x : α} (hx : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    simp only [total_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := ih hx'; omega

theorem total_ite_eq {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {a : α} (ha : a ∈ xs) (c : Nat) :
    total xs (fun x => if x = a then c else 0) = c := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [total_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [↓reduceIte]
      have h0 : total rest (fun y => if y = a then c else 0) = 0 :=
        total_zero_of_all_zero (fun y hy => by simp [show y ≠ a from fun h => hnd.1 (h ▸ hy)])
      omega
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ ha')
      simp only [hne, ↓reduceIte, Nat.zero_add]
      exact ih hnd.2 ha'

theorem total_filter_split {α : Type} (xs : List α) (P : α → Bool) (f : α → Nat) :
    total xs f = total (xs.filter P) f + total (xs.filter (fun x => !P x)) f := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [total_cons, List.filter_cons]
    cases P x <;> simp <;> omega

theorem total_eq_sum_map {α : Type} (xs : List α) (f : α → Nat) :
    total xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [total_cons, ih]

theorem total_nodup_perm_eq {α : Type} [DecidableEq α] (xs ys : List α)
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) (f : α → Nat) :
    total xs f = total ys f := by
  induction xs generalizing ys with
  | nil =>
    have hnil : ys = [] := by
      cases ys with
      | nil => rfl
      | cons b _ => exact absurd ((hiff b).mpr (List.Mem.head _)) (by simp)
    subst hnil; rfl
  | cons a rest ih =>
    rw [List.nodup_cons] at hx
    have ha_y : a ∈ ys := (hiff a).mp (List.Mem.head rest)
    have hsplit : ∀ (l : List α), l.Nodup → a ∈ l →
        total l f = f a + total (l.filter (fun x => decide (x ≠ a))) f := by
      intro l hl hal
      induction l with
      | nil => cases hal
      | cons b t iht =>
        rw [List.nodup_cons] at hl
        simp only [total_cons, List.filter_cons]
        rcases List.mem_cons.mp hal with rfl | hal'
        · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hfeq : t.filter (fun x => decide (x ≠ a)) = t :=
            List.filter_eq_self.mpr (fun x hx => decide_eq_true (fun h => hl.1 (h ▸ hx)))
          rw [hfeq]
        · have hba : b ≠ a := fun h => hl.1 (h ▸ hal')
          simp only [hba, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, total_cons]
          have h1 := iht hl.2 hal'
          have hfeq : t.filter (fun x => decide (¬x = a)) = t.filter (fun x => decide (x ≠ a)) := rfl
          rw [hfeq]
          omega
    rw [total_cons, hsplit ys hy ha_y]
    congr 1
    have hnd_filt : (ys.filter (fun x => decide (x ≠ a))).Nodup := by
      have haux : ∀ (l : List α) (p : α → Bool), l.Nodup → (l.filter p).Nodup := by
        intro l p hl; induction l with
        | nil => simp
        | cons b t iht =>
          rw [List.nodup_cons] at hl
          rw [List.filter_cons]
          cases p b
          · exact iht hl.2
          · simp only [↓reduceIte, List.nodup_cons]
            exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, iht hl.2⟩
      exact haux ys _ hy
    apply ih (ys.filter (fun x => decide (x ≠ a))) hx.2 hnd_filt
    intro x
    rw [List.mem_filter]
    constructor
    · intro hxr
      have hxa : x ≠ a := fun h => hx.1 (h ▸ hxr)
      exact ⟨(hiff x).mp (List.Mem.tail a hxr), decide_eq_true hxa⟩
    · rintro ⟨hxy, hne⟩
      have hxa : x ≠ a := of_decide_eq_true hne
      rcases List.mem_cons.mp ((hiff x).mpr hxy) with rfl | hxr
      · exact absurd rfl hxa
      · exact hxr

/-! ## 2. Finite Simple Undirected Graphs and Pebbling Semantics -/

structure Graph (V : Type) where
  verts : List V
  nodup : verts.Nodup
  complete : ∀ v : V, v ∈ verts
  adj : V → V → Prop
  irrefl : ∀ v : V, ¬ adj v v
  symm : ∀ {u v : V}, adj u v → adj v u

def Graph.order {V : Type} (G : Graph V) : Nat := G.verts.length

abbrev Board (V : Type) := V → Nat

def mass {V : Type} (G : Graph V) (B : Board V) : Nat := total G.verts B

def single {V : Type} [DecidableEq V] (v : V) (k : Nat) : Board V :=
  fun x => if x = v then k else 0

def addBoard {V : Type} (A B : Board V) : Board V := fun v => A v + B v

def leBoard {V : Type} (A B : Board V) : Prop := ∀ v, A v ≤ B v

def support {V : Type} (G : Graph V) (B : Board V) : List V :=
  G.verts.filter (fun v => decide (0 < B v))

def supportSize {V : Type} (G : Graph V) (B : Board V) : Nat :=
  (support G B).length

def oddCount {V : Type} (G : Graph V) (B : Board V) : Nat :=
  (G.verts.filter (fun v => decide (B v % 2 = 1))).length

def pairSum {V : Type} (G : Graph V) (B : Board V) : Nat :=
  total G.verts (fun v => B v / 2)

theorem mass_single {V : Type} [DecidableEq V] (G : Graph V) (v : V) (k : Nat) :
    mass G (single v k) = k :=
  total_ite_eq G.nodup (G.complete v) k

theorem mass_add {V : Type} (G : Graph V) (A B : Board V) :
    mass G (addBoard A B) = mass G A + mass G B :=
  total_add G.verts A B

theorem mass_mono {V : Type} (G : Graph V) {A B : Board V} (h : leBoard A B) :
    mass G A ≤ mass G B :=
  total_le_total (fun v _ => h v)

theorem leBoard_refl {V : Type} (A : Board V) : leBoard A A := fun _ => Nat.le_refl _

theorem leBoard_trans {V : Type} {A B C : Board V} (h1 : leBoard A B) (h2 : leBoard B C) :
    leBoard A C := fun v => Nat.le_trans (h1 v) (h2 v)

/-- Standard unrestricted pebbling move: remove 2 pebbles from `u`, add 1 pebble to adjacent `v`. -/
def Step {V : Type} (G : Graph V) (B B' : Board V) : Prop :=
  ∃ u v : V, G.adj u v ∧ 2 ≤ B u ∧
    B' u + 2 = B u ∧ B' v = B v + 1 ∧ ∀ w, w ≠ u → w ≠ v → B' w = B w

/-- Arbitrary finite (possibly empty) sequence of legal pebbling moves. -/
inductive Reach {V : Type} (G : Graph V) : Board V → Board V → Prop where
  | refl (B : Board V) : Reach G B B
  | tail {A B C : Board V} : Reach G A B → Step G B C → Reach G A C

/-- Exact-length reachability in `n` moves. -/
inductive ReachN {V : Type} (G : Graph V) : Nat → Board V → Board V → Prop where
  | zero (B : Board V) : ReachN G 0 B B
  | succ {n : Nat} {A B C : Board V} : ReachN G n A B → Step G B C → ReachN G (n + 1) A C

def Solves {V : Type} (G : Graph V) (B : Board V) (t : V) : Prop :=
  ∃ E : Board V, Reach G B E ∧ 1 ≤ E t

def Delivers {V : Type} (G : Graph V) (B : Board V) (t : V) (k : Nat) : Prop :=
  ∃ E : Board V, Reach G B E ∧ k ≤ E t

def CoversDist {V : Type} (G : Graph V) (B D : Board V) : Prop :=
  ∃ E : Board V, Reach G B E ∧ leBoard D E

theorem reach_trans {V : Type} {G : Graph V} {A B C : Board V}
    (h1 : Reach G A B) (h2 : Reach G B C) : Reach G A C := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact Reach.tail ih hstep

theorem reach_step {V : Type} {G : Graph V} {A B : Board V} (h : Step G A B) : Reach G A B :=
  Reach.tail (Reach.refl A) h

theorem reach_head {V : Type} {G : Graph V} {A B C : Board V}
    (h1 : Step G A B) (h2 : Reach G B C) : Reach G A C :=
  reach_trans (reach_step h1) h2

theorem reach_iff_exists_reachN {V : Type} {G : Graph V} {A B : Board V} :
    Reach G A B ↔ ∃ n, ReachN G n A B := by
  constructor
  · intro h; induction h with
    | refl => exact ⟨0, .zero _⟩
    | tail _ hs ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .succ hn hs⟩
  · rintro ⟨n, hn⟩; induction hn with
    | zero _ => exact .refl _
    | succ _ hs ih => exact .tail ih hs

theorem solves_iff_delivers_one {V : Type} {G : Graph V} {B : Board V} {t : V} :
    Solves G B t ↔ Delivers G B t 1 := Iff.rfl

theorem delivers_iff_coversDist_single {V : Type} [DecidableEq V] {G : Graph V}
    {B : Board V} {t : V} {k : Nat} :
    Delivers G B t k ↔ CoversDist G B (single t k) := by
  constructor
  · rintro ⟨E, hr, hkt⟩
    refine ⟨E, hr, fun v => ?_⟩
    unfold single; split
    · next h => subst h; exact hkt
    · exact Nat.zero_le _
  · rintro ⟨E, hr, hle⟩
    refine ⟨E, hr, ?_⟩
    have := hle t; simpa [single] using this

/-! ## 3. Mass Conservation, Monotonicity, Superposition, Trimming -/

theorem step_mass {V : Type} [DecidableEq V] (G : Graph V) {B B' : Board V}
    (h : Step G B B') : mass G B' + 1 = mass G B := by
  rcases h with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  have huv : u ≠ v := fun heq => G.irrefl u (heq ▸ hadj)
  have haux : ∀ l : List V, l.Nodup →
      total l B' + (if u ∈ l then 2 else 0) = total l B + (if v ∈ l then 1 else 0) := by
    intro l hnd; induction l with
    | nil => simp
    | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [total_cons]
      have ih' := ih hnd.2
      by_cases hxu : x = u
      · subst hxu
        have hvx : v ≠ x := Ne.symm huv
        have hu_r : x ∉ rest := hnd.1
        simp only [List.mem_cons, true_or, ↓reduceIte, hu_r, hvx, false_or] at ih' ⊢
        omega
      · by_cases hxv : x = v
        · subst hxv
          have hux : u ≠ x := huv
          have hv_r : x ∉ rest := hnd.1
          simp only [List.mem_cons, hux, false_or, true_or, ↓reduceIte, hv_r] at ih' ⊢
          omega
        · have hx_eq : B' x = B x := hoth x hxu hxv
          have hux : u ≠ x := Ne.symm hxu
          have hvx : v ≠ x := Ne.symm hxv
          simp only [List.mem_cons, hux, hvx, false_or] at ih' ⊢
          omega
  have hfull := haux G.verts G.nodup
  simp only [G.complete u, G.complete v, ↓reduceIte] at hfull
  unfold mass; omega

theorem reachN_mass {V : Type} [DecidableEq V] (G : Graph V) {n : Nat} {A B : Board V}
    (h : ReachN G n A B) : mass G B + n = mass G A := by
  induction h with
  | zero _ => omega
  | succ _ hs ih => have := step_mass G hs; omega

theorem reach_mass_le {V : Type} [DecidableEq V] (G : Graph V) {A B : Board V}
    (h : Reach G A B) : mass G B ≤ mass G A := by
  rcases reach_iff_exists_reachN.mp h with ⟨n, hn⟩
  have := reachN_mass G hn; omega

theorem step_add_right {V : Type} (G : Graph V) {A A' : Board V} (D : Board V)
    (h : Step G A A') : Step G (addBoard A D) (addBoard A' D) := by
  rcases h with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  refine ⟨u, v, hadj, ?_, ?_, ?_, ?_⟩
  · unfold addBoard; omega
  · unfold addBoard; omega
  · unfold addBoard; omega
  · intro w hwu hwv; unfold addBoard; rw [hoth w hwu hwv]

theorem reach_add_right {V : Type} (G : Graph V) {A A' : Board V} (D : Board V)
    (h : Reach G A A') : Reach G (addBoard A D) (addBoard A' D) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (step_add_right G D hs)

theorem reach_add_left {V : Type} (G : Graph V) (D : Board V) {A A' : Board V}
    (h : Reach G A A') : Reach G (addBoard D A) (addBoard D A') := by
  have hcomm : ∀ X Y : Board V, addBoard X Y = addBoard Y X := by
    intro X Y; funext v; unfold addBoard; exact Nat.add_comm _ _
  rw [hcomm D A, hcomm D A']
  exact reach_add_right G D h

theorem reach_add {V : Type} (G : Graph V) {A₁ B₁ A₂ B₂ : Board V}
    (h1 : Reach G A₁ B₁) (h2 : Reach G A₂ B₂) :
    Reach G (addBoard A₁ A₂) (addBoard B₁ B₂) :=
  reach_trans (reach_add_right G A₂ h1) (reach_add_left G B₁ h2)

theorem reach_mono {V : Type} (G : Graph V) {A B E : Board V}
    (hle : leBoard A B) (hr : Reach G A E) :
    ∃ E', Reach G B E' ∧ leBoard E E' := by
  let diff : Board V := fun v => B v - A v
  have hB : B = addBoard A diff := by
    funext v; unfold addBoard diff; have := hle v; omega
  rw [hB]
  exact ⟨addBoard E diff, reach_add_right G diff hr, fun v => by unfold addBoard; omega⟩

theorem coversDist_mono {V : Type} (G : Graph V) {A B D : Board V}
    (hle : leBoard A B) (hc : CoversDist G A D) : CoversDist G B D := by
  rcases hc with ⟨E, hr, hDE⟩
  rcases reach_mono G hle hr with ⟨E', hr', hEE'⟩
  exact ⟨E', hr', leBoard_trans hDE hEE'⟩

theorem delivers_mono {V : Type} (G : Graph V) {A B : Board V} {t : V} {k : Nat}
    (hle : leBoard A B) (hd : Delivers G A t k) : Delivers G B t k := by
  rcases hd with ⟨E, hr, hk⟩
  rcases reach_mono G hle hr with ⟨E', hr', hEE'⟩
  exact ⟨E', hr', Nat.le_trans hk (hEE' t)⟩

theorem solves_mono {V : Type} (G : Graph V) {A B : Board V} {t : V}
    (hle : leBoard A B) (hs : Solves G A t) : Solves G B t :=
  delivers_mono G hle hs

theorem coversDist_add {V : Type} (G : Graph V) {A B D₁ D₂ : Board V}
    (h1 : CoversDist G A D₁) (h2 : CoversDist G B D₂) :
    CoversDist G (addBoard A B) (addBoard D₁ D₂) := by
  rcases h1 with ⟨E₁, hr1, hD1⟩
  rcases h2 with ⟨E₂, hr2, hD2⟩
  exact ⟨addBoard E₁ E₂, reach_add G hr1 hr2, fun v => Nat.add_le_add (hD1 v) (hD2 v)⟩

/-- Trim any board `B` of mass `≥ m` to a subboard `A ≤ B` of exact mass `m`. -/
theorem trim_board {V : Type} [DecidableEq V] (G : Graph V) (B : Board V) (m : Nat)
    (hm : m ≤ mass G B) : ∃ A : Board V, leBoard A B ∧ mass G A = m := by
  have haux : ∀ (l : List V) (m : Nat), l.Nodup → m ≤ total l B →
      ∃ A : Board V, (∀ v ∈ l, A v ≤ B v) ∧ (∀ v, v ∉ l → A v = 0) ∧ total l A = m := by
    intro l
    induction l with
    | nil =>
      intro m _ hm0
      have hm_eq : m = 0 := by simp at hm0; exact hm0
      exact ⟨fun _ => 0, by simp, fun _ _ => rfl, by simp [hm_eq]⟩
    | cons x rest ih =>
      intro m hnd hm'
      rw [List.nodup_cons] at hnd
      simp only [total_cons] at hm'
      let take := min m (B x)
      have hrem : m - take ≤ total rest B := by omega
      rcases ih (m - take) hnd.2 hrem with ⟨A', hle', hzero', htot'⟩
      refine ⟨fun v => if v = x then take else A' v, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · simp only [↓reduceIte, take]; exact Nat.min_le_right m (B v)
        · have hne : v ≠ x := fun h => hnd.1 (h ▸ hv')
          simp [hne, hle' v hv']
      · intro v hv
        have hne : v ≠ x := fun h => hv (h ▸ List.Mem.head rest)
        have hnr : v ∉ rest := fun h => hv (List.Mem.tail x h)
        simp [hne, hzero' v hnr]
      · simp only [total_cons, ↓reduceIte]
        have hcongr : total rest (fun v => if v = x then take else A' v) = total rest A' :=
          total_congr (fun y hy => by simp [show y ≠ x from fun h => hnd.1 (h ▸ hy)])
        rw [hcongr, htot']; omega
  rcases haux G.verts m G.nodup hm with ⟨A, hle, _, htot⟩
  exact ⟨A, fun v => hle v (G.complete v), htot⟩

theorem coversDist_of_ge_mass {V : Type} [DecidableEq V] (G : Graph V) (D : Board V) (M : Nat)
    (hall : ∀ B : Board V, mass G B = M → CoversDist G B D)
    {B : Board V} (hge : M ≤ mass G B) : CoversDist G B D := by
  rcases trim_board G B M hge with ⟨A, hAB, hAm⟩
  exact coversDist_mono G hAB (hall A hAm)

/-! ## 4. Walks, Connectivity, Distances, Diameter, Path Delivery, Dyadic Potential -/

inductive WalkLen {V : Type} (G : Graph V) : V → V → Nat → Prop where
  | refl (u : V) : WalkLen G u u 0
  | step {u v w : V} {d : Nat} : G.adj u v → WalkLen G v w d → WalkLen G u w (d + 1)

def Connected {V : Type} (G : Graph V) : Prop :=
  ∀ u v : V, ∃ d, WalkLen G u v d

def HasDist {V : Type} (G : Graph V) (u v : V) (d : Nat) : Prop :=
  WalkLen G u v d ∧ ∀ d', WalkLen G u v d' → d ≤ d'

def HasDiam {V : Type} (G : Graph V) (D : Nat) : Prop :=
  (∀ u v : V, ∃ d, d ≤ D ∧ WalkLen G u v d) ∧
  (∃ u v : V, HasDist G u v D)

def HasEcc {V : Type} (G : Graph V) (r : V) (e : Nat) : Prop :=
  (∀ u : V, ∃ d, d ≤ e ∧ WalkLen G u r d) ∧
  (∃ u : V, HasDist G u r e)

theorem walkLen_trans {V : Type} {G : Graph V} {u v w : V} {d₁ d₂ : Nat}
    (h1 : WalkLen G u v d₁) (h2 : WalkLen G v w d₂) : WalkLen G u w (d₁ + d₂) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hadj _ ih =>
    have h := WalkLen.step hadj (ih h2)
    rwa [Nat.succ_add]

theorem walkLen_symm {V : Type} {G : Graph V} {u v : V} {d : Nat}
    (h : WalkLen G u v d) : WalkLen G v u d := by
  induction h with
  | refl _ => exact .refl _
  | @step a b c d hadj _ ih =>
    have h1 := walkLen_trans ih (WalkLen.step (G.symm hadj) (WalkLen.refl a))
    simpa [Nat.add_comm] using h1

/-- Pushing `2 * k` pebbles across a single edge `u ~ v` yields `k` pebbles at `v`. -/
theorem reach_edge_push {V : Type} [DecidableEq V] (G : Graph V) {u v : V}
    (hadj : G.adj u v) (k : Nat) :
    Reach G (single u (2 * k)) (single v k) := by
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  induction k with
  | zero =>
    have h0 : single u (2 * 0) = single v 0 := by funext x; unfold single; simp
    rw [h0]; exact .refl _
  | succ m ih =>
    have hsplit : single u (2 * (m + 1)) = addBoard (single u (2 * m)) (single u 2) := by
      funext x; unfold addBoard single; split <;> omega
    have hsplit_v : single v (m + 1) = addBoard (single v m) (single v 1) := by
      funext x; unfold addBoard single; split <;> omega
    have hstep1 : Step G (single u 2) (single v 1) := by
      refine ⟨u, v, hadj, by simp [single], by simp [single, huv], by simp [single, Ne.symm huv], ?_⟩
      intro w hwu hwv; simp [single, hwu, hwv]
    rw [hsplit, hsplit_v]
    exact reach_add G ih (reach_step hstep1)

/-- Pushing `k * 2^d` pebbles along a walk of length `d` delivers `k` pebbles to the endpoint. -/
theorem reach_walk_push {V : Type} [DecidableEq V] (G : Graph V) {u v : V} {d : Nat}
    (hw : WalkLen G u v d) (k : Nat) :
    Reach G (single u (k * 2 ^ d)) (single v k) := by
  induction hw generalizing k with
  | refl _ => simpa using Reach.refl (single _ k)
  | @step a b c r hadj _ ih =>
    have hpow : k * 2 ^ (r + 1) = 2 * (k * 2 ^ r) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hpow]
    exact reach_trans (reach_edge_push G hadj (k * 2 ^ r)) (ih k)

/-- General path-delivery theorem: if `WalkLen G u v d` and `B u ≥ k * 2^d`, then `Delivers G B v k`. -/
theorem delivers_of_walkLen {V : Type} [DecidableEq V] (G : Graph V) {B : Board V}
    {u v : V} {d k : Nat} (hw : WalkLen G u v d) (hge : k * 2 ^ d ≤ B u) :
    Delivers G B v k := by
  have hle : leBoard (single u (k * 2 ^ d)) B := by
    intro x; unfold single; split
    · next h => subst h; exact hge
    · exact Nat.zero_le _
  have hr := reach_walk_push G hw k
  rcases reach_mono G hle hr with ⟨E, hrE, hleE⟩
  exact ⟨E, hrE, by have := hleE v; simpa [single] using this⟩

/-- General dyadic potential obstruction:
    if `phi : V → Nat` satisfies `phi u ≤ phi v + 1` along every edge `u ~ v`,
    then `∑ B(v) * 2^(M - phi v)` cannot increase along any pebbling move! -/
theorem dyadic_potential_step {V : Type} [DecidableEq V] (G : Graph V)
    (M : Nat) (phi : V → Nat)
    (hbound : ∀ v, phi v ≤ M)
    (hlip : ∀ {u v}, G.adj u v → phi u ≤ phi v + 1)
    {B B' : Board V} (hs : Step G B B') :
    total G.verts (fun w => B' w * 2 ^ (M - phi w)) ≤
    total G.verts (fun w => B w * 2 ^ (M - phi w)) := by
  rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  have hwt : 2 ^ (M - phi v) ≤ 2 * 2 ^ (M - phi u) := by
    have h1 := hlip hadj
    have h2 := hbound u
    have h3 := hbound v
    have hle : M - phi v ≤ (M - phi u) + 1 := by omega
    calc 2 ^ (M - phi v) ≤ 2 ^ ((M - phi u) + 1) := Nat.pow_le_pow_right (by omega) hle
      _ = 2 * 2 ^ (M - phi u) := by rw [Nat.pow_succ, Nat.mul_comm]
  have haux : ∀ l : List V, l.Nodup →
      total l (fun w => B' w * 2 ^ (M - phi w)) + (if u ∈ l then 2 * 2 ^ (M - phi u) else 0) =
      total l (fun w => B w * 2 ^ (M - phi w)) + (if v ∈ l then 2 ^ (M - phi v) else 0) := by
    intro l hnd; induction l with
    | nil => simp
    | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [total_cons]
      have ih' := ih hnd.2
      by_cases hxu : x = u
      · subst hxu
        have hvx : v ≠ x := Ne.symm huv
        have hu_r : x ∉ rest := hnd.1
        simp only [List.mem_cons, true_or, ↓reduceIte, hu_r, hvx, false_or] at ih' ⊢
        have hbu : B' x * 2 ^ (M - phi x) + 2 * 2 ^ (M - phi x) = B x * 2 ^ (M - phi x) := by
          rw [← Nat.add_mul, hu]
        omega
      · by_cases hxv : x = v
        · subst hxv
          have hux : u ≠ x := huv
          have hv_r : x ∉ rest := hnd.1
          simp only [List.mem_cons, hux, false_or, true_or, ↓reduceIte, hv_r] at ih' ⊢
          have hbv : B' x * 2 ^ (M - phi x) = B x * 2 ^ (M - phi x) + 2 ^ (M - phi x) := by
            rw [hv, Nat.add_mul, Nat.one_mul]
          omega
        · have hx_eq : B' x = B x := hoth x hxu hxv
          have hux : u ≠ x := Ne.symm hxu
          have hvx : v ≠ x := Ne.symm hxv
          simp only [List.mem_cons, hux, hvx, false_or] at ih' ⊢
          rw [hx_eq]; omega
  have hfull := haux G.verts G.nodup
  simp only [G.complete u, G.complete v, ↓reduceIte] at hfull
  omega

theorem dyadic_potential_reach {V : Type} [DecidableEq V] (G : Graph V)
    (M : Nat) (phi : V → Nat)
    (hbound : ∀ v, phi v ≤ M)
    (hlip : ∀ {u v}, G.adj u v → phi u ≤ phi v + 1)
    {A B : Board V} (hr : Reach G A B) :
    total G.verts (fun w => B w * 2 ^ (M - phi w)) ≤
    total G.verts (fun w => A w * 2 ^ (M - phi w)) := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (dyadic_potential_step G M phi hbound hlip hs) ih

/-! ## 5. Cartesian Products, Homomorphisms, and Graph Isomorphisms -/

def Cart {V W : Type} (G : Graph V) (H : Graph W) : Graph (V × W) where
  verts := G.verts.flatMap (fun v => H.verts.map (fun w => (v, w)))
  nodup := by
    have haux : ∀ l : List V, l.Nodup →
        (l.flatMap (fun v => H.verts.map (fun w => (v, w)))).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hl.2, ?_⟩
        · have hm : ∀ m : List W, m.Nodup → (m.map (fun w => (a, w))).Nodup := by
            intro m hm'; induction m with
            | nil => simp
            | cons b s ihs =>
              rw [List.nodup_cons] at hm'; rw [List.map_cons, List.nodup_cons]
              refine ⟨fun h => ?_, ihs hm'.2⟩
              rcases List.mem_map.mp h with ⟨y, hy, hxy⟩; cases hxy; exact hm'.1 hy
          exact hm H.verts H.nodup
        · intro p hp1 p2 hp2 heq; subst heq
          rcases List.mem_map.mp hp1 with ⟨w1, _, rfl⟩
          rcases List.mem_flatMap.mp hp2 with ⟨v2, hv2, hw2⟩
          rcases List.mem_map.mp hw2 with ⟨w2, _, heq2⟩
          cases heq2; exact hl.1 hv2
    exact haux G.verts G.nodup
  complete := by
    intro ⟨v, w⟩
    rw [List.mem_flatMap]
    exact ⟨v, G.complete v, List.mem_map.mpr ⟨w, H.complete w, rfl⟩⟩
  adj := fun p q => (p.1 = q.1 ∧ H.adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.adj p.1 q.1)
  irrefl := by
    intro p h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact H.irrefl p.2 h
    · exact G.irrefl p.1 h
  symm := by
    intro p q h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, H.symm h2⟩
    · exact Or.inr ⟨h1.symm, G.symm h2⟩

theorem Cart_order {V W : Type} (G : Graph V) (H : Graph W) :
    (Cart G H).order = G.order * H.order := by
  unfold Graph.order Cart
  have haux : ∀ l : List V,
      (l.flatMap (fun v => H.verts.map (fun w => (v, w)))).length = l.length * H.verts.length := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
        Nat.add_mul, Nat.one_mul]
      omega
  exact haux G.verts

theorem Cart_connected {V W : Type} {G : Graph V} {H : Graph W}
    (hG : Connected G) (hH : Connected H) : Connected (Cart G H) := by
  intro ⟨u1, v1⟩ ⟨u2, v2⟩
  rcases hG u1 u2 with ⟨d1, hw1⟩
  rcases hH v1 v2 with ⟨d2, hw2⟩
  have hlift1 : ∀ {a b : V} {d : Nat}, WalkLen G a b d → WalkLen (Cart G H) (a, v1) (b, v1) d := by
    intro a b d hw; induction hw with
    | refl _ => exact .refl _
    | @step x y z _ hadj _ ih => exact WalkLen.step (v := (y, v1)) (Or.inr ⟨rfl, hadj⟩) ih
  have hlift2 : ∀ {a b : W} {d : Nat}, WalkLen H a b d → WalkLen (Cart G H) (u2, a) (u2, b) d := by
    intro a b d hw; induction hw with
    | refl _ => exact .refl _
    | @step x y z _ hadj _ ih => exact WalkLen.step (v := (u2, y)) (Or.inl ⟨rfl, hadj⟩) ih
  exact ⟨d1 + d2, walkLen_trans (hlift1 hw1) (hlift2 hw2)⟩

/-- Pushforward of a board along any vertex map `f : V → W`. -/
def pushBoard {V W : Type} [DecidableEq W] (G : Graph V) (f : V → W) (B : Board V) : Board W :=
  fun w => total G.verts (fun v => if f v = w then B v else 0)

theorem pushBoard_mass {V W : Type} [DecidableEq W] (G : Graph V) (H : Graph W)
    (f : V → W) (B : Board V) :
    mass H (pushBoard G f B) = mass G B := by
  unfold mass pushBoard
  have hswap : ∀ (lv : List V) (lw : List W), lw.Nodup → (∀ v ∈ lv, f v ∈ lw) →
      total lw (fun w => total lv (fun v => if f v = w then B v else 0)) = total lv B := by
    intro lv; induction lv with
    | nil =>
      intro lw _ _
      exact total_zero_of_all_zero (fun _ _ => rfl)
    | cons x rest ih =>
      intro lw hnd hmem
      have hsplit : total lw (fun w => (if f x = w then B x else 0) +
          total rest (fun v => if f v = w then B v else 0)) =
          total lw (fun w => if f x = w then B x else 0) +
          total lw (fun w => total rest (fun v => if f v = w then B v else 0)) :=
        total_add lw _ _
      simp only [total_cons] at hsplit ⊢
      rw [hsplit]
      have hfx : total lw (fun w => if f x = w then B x else 0) = B x := by
        have hc : total lw (fun w => if f x = w then B x else 0) =
            total lw (fun w => if w = f x then B x else 0) :=
          total_congr (fun w _ => by by_cases h : w = f x <;> simp [h, Ne.symm])
        rw [hc]
        exact total_ite_eq hnd (hmem x (List.Mem.head rest)) (B x)
      rw [hfx, ih lw hnd (fun y hy => hmem y (List.Mem.tail x hy))]
  exact hswap G.verts H.verts H.nodup (fun v _ => H.complete (f v))

theorem pushBoard_ge_point {V W : Type} [DecidableEq W] (G : Graph V) (f : V → W)
    (B : Board V) (v : V) : B v ≤ pushBoard G f B (f v) := by
  unfold pushBoard
  have h := le_total_of_mem (f := fun x => if f x = f v then B x else 0) (G.complete v)
  simpa using h

/-- Graph isomorphism with bidirectional adjacency and pebbling transport. -/
structure GraphIso {V W : Type} (G : Graph V) (H : Graph W) where
  toFun : V → W
  invFun : W → V
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ w, toFun (invFun w) = w
  map_adj : ∀ {u v}, G.adj u v → H.adj (toFun u) (toFun v)
  inv_adj : ∀ {u v}, H.adj u v → G.adj (invFun u) (invFun v)

def GraphIso.symm {V W : Type} {G : Graph V} {H : Graph W} (e : GraphIso G H) : GraphIso H G where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_adj := e.inv_adj
  inv_adj := e.map_adj

def GraphIso.mapBoard {V W : Type} {G : Graph V} {H : Graph W} (e : GraphIso G H) (B : Board V) : Board W :=
  fun w => B (e.invFun w)

theorem GraphIso.mapBoard_mass {V W : Type} [DecidableEq V] [DecidableEq W] {G : Graph V} {H : Graph W}
    (e : GraphIso G H) (B : Board V) :
    mass H (e.mapBoard B) = mass G B := by
  have heq : e.mapBoard B = pushBoard G e.toFun B := by
    funext w; unfold mapBoard pushBoard
    have hcongr : total G.verts (fun v => if e.toFun v = w then B v else 0) =
        total G.verts (fun v => if v = e.invFun w then B (e.invFun w) else 0) := by
      apply total_congr; intro v _
      by_cases hv : v = e.invFun w
      · subst hv; simp [e.right_inv]
      · have hne : e.toFun v ≠ w := fun h => hv (by rw [← e.left_inv v, h])
        simp [hv, hne]
    rw [hcongr, total_ite_eq G.nodup (G.complete (e.invFun w))]
  rw [heq]
  exact pushBoard_mass G H e.toFun B

theorem GraphIso.map_step {V W : Type} {G : Graph V} {H : Graph W} (e : GraphIso G H)
    {B B' : Board V} (hs : Step G B B') : Step H (e.mapBoard B) (e.mapBoard B') := by
  rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  refine ⟨e.toFun u, e.toFun v, e.map_adj hadj, ?_, ?_, ?_, ?_⟩
  · unfold mapBoard; rwa [e.left_inv]
  · unfold mapBoard; rw [e.left_inv]; exact hu
  · unfold mapBoard; rw [e.left_inv]; exact hv
  · intro w hwu hwv
    unfold mapBoard
    have h1 : e.invFun w ≠ u := fun h => hwu (by rw [← h, e.right_inv])
    have h2 : e.invFun w ≠ v := fun h => hwv (by rw [← h, e.right_inv])
    exact hoth (e.invFun w) h1 h2

theorem GraphIso.map_reach {V W : Type} {G : Graph V} {H : Graph W} (e : GraphIso G H)
    {B E : Board V} (hr : Reach G B E) : Reach H (e.mapBoard B) (e.mapBoard E) := by
  induction hr with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (e.map_step hs)

theorem GraphIso.map_delivers {V W : Type} {G : Graph V} {H : Graph W} (e : GraphIso G H)
    {B : Board V} {t : V} {k : Nat} (hd : Delivers G B t k) :
    Delivers H (e.mapBoard B) (e.toFun t) k := by
  rcases hd with ⟨E, hr, hk⟩
  refine ⟨e.mapBoard E, e.map_reach hr, ?_⟩
  unfold mapBoard; rwa [e.left_inv]

theorem GraphIso.map_coversDist {V W : Type} {G : Graph V} {H : Graph W} (e : GraphIso G H)
    {B D : Board V} (hc : CoversDist G B D) :
    CoversDist H (e.mapBoard B) (e.mapBoard D) := by
  rcases hc with ⟨E, hr, hle⟩
  exact ⟨e.mapBoard E, e.map_reach hr, fun w => hle (e.invFun w)⟩

theorem GraphIso.map_walkLen {V W : Type} {G : Graph V} {H : Graph W} (e : GraphIso G H)
    {u v : V} {d : Nat} (hw : WalkLen G u v d) : WalkLen H (e.toFun u) (e.toFun v) d := by
  induction hw with
  | refl _ => exact .refl _
  | step hadj _ ih => exact .step (e.map_adj hadj) ih

/-! ## 6. Exact Pebbling Numbers and Well-Definedness -/

def HasDistUpper {V : Type} (G : Graph V) (D : Board V) (P : Nat) : Prop :=
  ∀ B : Board V, P ≤ mass G B → CoversDist G B D

def HasExactDistPrice {V : Type} (G : Graph V) (D : Board V) (P : Nat) : Prop :=
  HasDistUpper G D P ∧ (0 < P → ∃ B : Board V, mass G B = P - 1 ∧ ¬ CoversDist G B D)

def HasRootedUpper {V : Type} (G : Graph V) (r : V) (k P : Nat) : Prop :=
  ∀ B : Board V, P ≤ mass G B → Delivers G B r k

def HasExactRootedPrice {V : Type} (G : Graph V) (r : V) (k P : Nat) : Prop :=
  HasRootedUpper G r k P ∧ (0 < P → ∃ B : Board V, mass G B = P - 1 ∧ ¬ Delivers G B r k)

def HasGlobalKUpper {V : Type} (G : Graph V) (k P : Nat) : Prop :=
  ∀ r : V, HasRootedUpper G r k P

def HasExactGlobalKPrice {V : Type} (G : Graph V) (k P : Nat) : Prop :=
  HasGlobalKUpper G k P ∧ (0 < P → ∃ r : V, ∃ B : Board V, mass G B = P - 1 ∧ ¬ Delivers G B r k)

def HasUpperPrice {V : Type} (G : Graph V) (P : Nat) : Prop :=
  HasGlobalKUpper G 1 P

def HasExactPrice {V : Type} (G : Graph V) (P : Nat) : Prop :=
  HasExactGlobalKPrice G 1 P

/-- Pigeonhole on `total`: if `total l f ≥ l.length * c + 1` (or `l ≠ []` and `total l f ≥ l.length * c`),
    some element achieves `f x ≥ c` (resp. `≥ c + 1`). -/
theorem exists_ge_of_total_gt {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : l.length * c < total l f) : ∃ x ∈ l, c + 1 ≤ f x := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.length_cons, total_cons, Nat.add_mul, Nat.one_mul] at h
    by_cases ha : c + 1 ≤ f a
    · exact ⟨a, List.Mem.head rest, ha⟩
    · rcases ih (by omega) with ⟨x, hx, hfx⟩
      exact ⟨x, List.Mem.tail a hx, hfx⟩

/-- Every connected graph has a finite upper bound on `HasRootedUpper G r k` for all `r, k`. -/
theorem exists_rooted_upper {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (k : Nat) : ∃ P, HasRootedUpper G r k P := by
  -- Find a uniform max distance `D` from all vertices in `G.verts` to `r`.
  have hexD : ∀ l : List V, ∃ D, ∀ v ∈ l, ∃ d, d ≤ D ∧ WalkLen G v r d := by
    intro l; induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a rest ih =>
      rcases ih with ⟨D1, hD1⟩
      rcases hconn a r with ⟨da, hwa⟩
      refine ⟨max D1 da, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨da, Nat.le_max_right _ _, hwa⟩
      · rcases hD1 v hv' with ⟨dv, hdv, hwv⟩
        exact ⟨dv, Nat.le_trans hdv (Nat.le_max_left _ _), hwv⟩
  rcases hexD G.verts with ⟨D, hD⟩
  -- With `M = G.order * (2^D - 1) + 1`, any single board solves `r` once;
  -- by induction on `k`, `k * (G.order * 2^D + 1)` delivers `k` pebbles!
  have h1 : HasRootedUpper G r 1 (G.order * (2 ^ D) + 1) := by
    intro B hB
    have hgt : G.verts.length * (2 ^ D - 1) < total G.verts B := by
      have hpos : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      have hmul : G.verts.length * (2 ^ D - 1) ≤ G.verts.length * (2 ^ D) :=
        Nat.mul_le_mul_left _ (by omega)
      unfold mass Graph.order at hB; omega
    rcases exists_ge_of_total_gt G.verts B (2 ^ D - 1) hgt with ⟨u, hu, hBu⟩
    rcases hD u hu with ⟨d, hdD, hwu⟩
    have hpow : 1 * 2 ^ d ≤ B u := by
      have hle : 2 ^ d ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) hdD
      have hpos : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      omega
    exact delivers_of_walkLen G hwu hpow
  -- Partition inductively for `k`
  have hk : ∀ m, HasRootedUpper G r m (m * (G.order * (2 ^ D) + 1)) := by
    intro m; induction m with
    | zero => intro B _; exact ⟨B, .refl B, Nat.zero_le _⟩
    | succ t ih =>
      intro B hB
      let P1 := G.order * (2 ^ D) + 1
      have hge1 : P1 ≤ mass G B := by
        have : P1 ≤ (t + 1) * P1 := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.le_trans this hB
      rcases trim_board G B P1 hge1 with ⟨A, hAB, hAm⟩
      let R : Board V := fun v => B v - A v
      have hB_eq : B = addBoard A R := by
        funext v; unfold addBoard R; have := hAB v; omega
      have hRm : t * P1 ≤ mass G R := by
        have hsum : mass G B = mass G A + mass G R := by rw [hB_eq, mass_add]
        have hmul : (t + 1) * P1 = t * P1 + P1 := by rw [Nat.add_mul, Nat.one_mul]
        dsimp only [P1] at hAm hmul ⊢
        omega
      rcases h1 A (by omega) with ⟨E1, hr1, hE1⟩
      rcases ih R hRm with ⟨E2, hr2, hE2⟩
      refine ⟨addBoard E1 E2, ?_, ?_⟩
      · rw [hB_eq]; exact reach_add G hr1 hr2
      · unfold addBoard; omega
  exact ⟨k * (G.order * (2 ^ D) + 1), hk k⟩

/-- Well-ordering of `Nat`: every nonempty predicate `P : Nat → Prop` has a least element. -/
theorem nat_least (P : Nat → Prop) (hne : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  classical
  rcases hne with ⟨N, hN⟩
  have haux : ∀ n, (∃ k ≤ n, P k) → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
    intro n; induction n with
    | zero =>
      rintro ⟨k, hk, hPk⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨0, hPk, fun _ hlt => by omega⟩
    | succ r ih =>
      intro h
      by_cases hprev : ∃ k ≤ r, P k
      · exact ih hprev
      · rcases h with ⟨k, hk, hPk⟩
        have hkeq : k = r + 1 := by
          by_cases hle : k ≤ r
          · exact absurd ⟨k, hle, hPk⟩ hprev
          · omega
        subst hkeq
        exact ⟨r + 1, hPk, fun j hj hPj => hprev ⟨j, by omega, hPj⟩⟩
  exact haux N ⟨N, Nat.le_refl N, hN⟩

/-- Every connected graph has an exact rooted `k`-pebbling number `π_k(G, r)`. -/
theorem exists_exact_rooted_price {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (k : Nat) : ∃ P, HasExactRootedPrice G r k P := by
  classical
  rcases nat_least (HasRootedUpper G r k) (exists_rooted_upper G hconn r k) with ⟨P, hP, hmin⟩
  refine ⟨P, hP, ?_⟩
  intro hpos
  have hnot : ¬ HasRootedUpper G r k (P - 1) := hmin (P - 1) (by omega)
  unfold HasRootedUpper at hnot
  have hex : ∃ B : Board V, P - 1 ≤ mass G B ∧ ¬ Delivers G B r k := by
    apply Classical.byContradiction; intro h
    apply hnot; intro B hB
    apply Classical.byContradiction; intro hnd
    exact h ⟨B, hB, hnd⟩
  rcases hex with ⟨B, hBm, hnd⟩
  rcases trim_board G B (P - 1) hBm with ⟨A, hAB, hAm⟩
  exact ⟨A, hAm, fun hd => hnd (delivers_mono G hAB hd)⟩

/-- Every connected graph has an exact global `k`-pebbling number `π_k(G)`. -/
theorem exists_exact_globalK_price {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (k : Nat) : ∃ P, HasExactGlobalKPrice G k P := by
  classical
  have hbound : ∀ l : List V, ∃ P, ∀ r ∈ l, HasRootedUpper G r k P := by
    intro l; induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a rest ih =>
      rcases ih with ⟨P1, hP1⟩
      rcases exists_rooted_upper G hconn a k with ⟨Pa, hPa⟩
      refine ⟨max P1 Pa, fun r hr B hB => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hPa B (Nat.le_trans (Nat.le_max_right _ _) hB)
      · exact hP1 r hr' B (Nat.le_trans (Nat.le_max_left _ _) hB)
  rcases hbound G.verts with ⟨Pub, hPub⟩
  rcases nat_least (HasGlobalKUpper G k) ⟨Pub, fun r => hPub r (G.complete r)⟩ with ⟨P, hP, hmin⟩
  refine ⟨P, hP, ?_⟩
  intro hpos
  have hnot : ¬ HasGlobalKUpper G k (P - 1) := hmin (P - 1) (by omega)
  unfold HasGlobalKUpper HasRootedUpper at hnot
  have hex : ∃ r : V, ∃ B : Board V, P - 1 ≤ mass G B ∧ ¬ Delivers G B r k := by
    apply Classical.byContradiction; intro h
    apply hnot; intro r B hB
    apply Classical.byContradiction; intro hnd
    exact h ⟨r, B, hB, hnd⟩
  rcases hex with ⟨r, B, hBm, hnd⟩
  rcases trim_board G B (P - 1) hBm with ⟨A, hAB, hAm⟩
  exact ⟨r, A, hAm, fun hd => hnd (delivers_mono G hAB hd)⟩

/-- Every connected graph has an exact distribution pebbling number `π(G, D)`. -/
theorem exists_exact_dist_price {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (D : Board V) : ∃ P, HasExactDistPrice G D P := by
  classical
  -- Induct over list `l` of vertices to get an upper bound for `D` restricted to `l`.
  have hbound : ∀ l : List V, l.Nodup →
      ∃ P, ∀ B : Board V, P ≤ mass G B → CoversDist G B (fun v => if v ∈ l then D v else 0) := by
    intro l; induction l with
    | nil =>
      intro _
      refine ⟨0, fun B _ => ⟨B, .refl B, fun v => by simp⟩⟩
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rcases ih hnd.2 with ⟨Pr, hPr⟩
      rcases exists_rooted_upper G hconn a (D a) with ⟨Pa, hPa⟩
      refine ⟨Pa + Pr, fun B hB => ?_⟩
      rcases trim_board G B Pa (by omega) with ⟨A, hAB, hAm⟩
      let R : Board V := fun v => B v - A v
      have hBeq : B = addBoard A R := by funext v; unfold addBoard R; have := hAB v; omega
      have hRm : Pr ≤ mass G R := by
        have hsum : mass G B = mass G A + mass G R := by rw [hBeq, mass_add]
        omega
      have hc1 : CoversDist G A (single a (D a)) :=
        delivers_iff_coversDist_single.mp (hPa A (by omega))
      have hc2 : CoversDist G R (fun v => if v ∈ rest then D v else 0) := hPr R hRm
      rcases coversDist_add G hc1 hc2 with ⟨E, hrE, hleE⟩
      refine ⟨E, hBeq ▸ hrE, fun v => ?_⟩
      have hv := hleE v
      unfold addBoard single at hv
      by_cases hva : v = a
      · subst hva; simp [hnd.1] at hv ⊢; omega
      · simp [hva] at hv ⊢; exact hv
  rcases hbound G.verts G.nodup with ⟨Pub, hPub⟩
  have hPub' : HasDistUpper G D Pub := by
    intro B hB
    have hc := hPub B hB
    have hD : (fun v => if v ∈ G.verts then D v else 0) = D := by
      funext v; simp [G.complete v]
    rwa [hD] at hc
  rcases nat_least (HasDistUpper G D) ⟨Pub, hPub'⟩ with ⟨P, hP, hmin⟩
  refine ⟨P, hP, ?_⟩
  intro hpos
  have hnot : ¬ HasDistUpper G D (P - 1) := hmin (P - 1) (by omega)
  unfold HasDistUpper at hnot
  have hex : ∃ B : Board V, P - 1 ≤ mass G B ∧ ¬ CoversDist G B D := by
    apply Classical.byContradiction; intro h
    apply hnot; intro B hB
    apply Classical.byContradiction; intro hnc
    exact h ⟨B, hB, hnc⟩
  rcases hex with ⟨B, hBm, hnc⟩
  rcases trim_board G B (P - 1) hBm with ⟨A, hAB, hAm⟩
  exact ⟨A, hAm, fun hc => hnc (coversDist_mono G hAB hc)⟩

/-- Uniqueness of exact pebbling numbers (`HasExactDistPrice`, `HasExactRootedPrice`, `HasExactGlobalKPrice`). -/
theorem exactDistPrice_unique {V : Type} {G : Graph V} {D : Board V} {P₁ P₂ : Nat}
    (h1 : HasExactDistPrice G D P₁) (h2 : HasExactDistPrice G D P₂) : P₁ = P₂ := by
  by_cases hlt : P₁ < P₂
  · rcases h2.2 (by omega) with ⟨B, hBm, hnc⟩
    exact absurd (h1.1 B (by omega)) hnc
  · by_cases hgt : P₂ < P₁
    · rcases h1.2 (by omega) with ⟨B, hBm, hnc⟩
      exact absurd (h2.1 B (by omega)) hnc
    · omega

theorem exactRootedPrice_unique {V : Type} {G : Graph V} {r : V} {k P₁ P₂ : Nat}
    (h1 : HasExactRootedPrice G r k P₁) (h2 : HasExactRootedPrice G r k P₂) : P₁ = P₂ := by
  by_cases hlt : P₁ < P₂
  · rcases h2.2 (by omega) with ⟨B, hBm, hnd⟩
    exact absurd (h1.1 B (by omega)) hnd
  · by_cases hgt : P₂ < P₁
    · rcases h1.2 (by omega) with ⟨B, hBm, hnd⟩
      exact absurd (h2.1 B (by omega)) hnd
    · omega

theorem exactGlobalKPrice_unique {V : Type} {G : Graph V} {k P₁ P₂ : Nat}
    (h1 : HasExactGlobalKPrice G k P₁) (h2 : HasExactGlobalKPrice G k P₂) : P₁ = P₂ := by
  by_cases hlt : P₁ < P₂
  · rcases h2.2 (by omega) with ⟨r, B, hBm, hnd⟩
    exact absurd (h1.1 r B (by omega)) hnd
  · by_cases hgt : P₂ < P₁
    · rcases h1.2 (by omega) with ⟨r, B, hBm, hnd⟩
      exact absurd (h2.1 r B (by omega)) hnd
    · omega

/-- Canonical noncomputable pebbling number functions for connected graphs. -/
noncomputable def piDist {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (D : Board V) : Nat :=
  Classical.choose (exists_exact_dist_price G hconn D)

theorem piDist_spec {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G) (D : Board V) :
    HasExactDistPrice G D (piDist G hconn D) :=
  Classical.choose_spec (exists_exact_dist_price G hconn D)

noncomputable def piRooted {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (k : Nat) : Nat :=
  Classical.choose (exists_exact_rooted_price G hconn r k)

theorem piRooted_spec {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (k : Nat) : HasExactRootedPrice G r k (piRooted G hconn r k) :=
  Classical.choose_spec (exists_exact_rooted_price G hconn r k)

noncomputable def piK {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (k : Nat) : Nat :=
  Classical.choose (exists_exact_globalK_price G hconn k)

theorem piK_spec {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G) (k : Nat) :
    HasExactGlobalKPrice G k (piK G hconn k) :=
  Classical.choose_spec (exists_exact_globalK_price G hconn k)

theorem piDist_le_of_upper {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (D : Board V) {P : Nat} (hU : HasDistUpper G D P) : piDist G hconn D ≤ P := by
  by_cases hle : piDist G hconn D ≤ P
  · exact hle
  · rcases (piDist_spec G hconn D).2 (by omega) with ⟨B, hBm, hnc⟩
    exact absurd (hU B (by omega)) hnc

theorem piDist_gt_of_fail {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (D : Board V) {B : Board V} (hfail : ¬ CoversDist G B D) : mass G B < piDist G hconn D := by
  by_cases hlt : mass G B < piDist G hconn D
  · exact hlt
  · exact absurd ((piDist_spec G hconn D).1 B (by omega)) hfail

theorem piRooted_le_of_upper {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (k : Nat) {P : Nat} (hU : HasRootedUpper G r k P) : piRooted G hconn r k ≤ P := by
  by_cases hle : piRooted G hconn r k ≤ P
  · exact hle
  · rcases (piRooted_spec G hconn r k).2 (by omega) with ⟨B, hBm, hnd⟩
    exact absurd (hU B (by omega)) hnd

theorem piRooted_gt_of_fail {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (k : Nat) {B : Board V} (hfail : ¬ Delivers G B r k) :
    mass G B < piRooted G hconn r k := by
  by_cases hlt : mass G B < piRooted G hconn r k
  · exact hlt
  · exact absurd ((piRooted_spec G hconn r k).1 B (by omega)) hfail

theorem piK_le_of_upper {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (k : Nat) {P : Nat} (hU : HasGlobalKUpper G k P) : piK G hconn k ≤ P := by
  by_cases hle : piK G hconn k ≤ P
  · exact hle
  · rcases (piK_spec G hconn k).2 (by omega) with ⟨r, B, hBm, hnd⟩
    exact absurd (hU r B (by omega)) hnd

theorem piK_gt_of_fail {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (k : Nat) {r : V} {B : Board V} (hfail : ¬ Delivers G B r k) :
    mass G B < piK G hconn k := by
  by_cases hlt : mass G B < piK G hconn k
  · exact hlt
  · exact absurd ((piK_spec G hconn k).1 r B (by omega)) hfail

theorem piRooted_le_piK {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (k : Nat) : piRooted G hconn r k ≤ piK G hconn k :=
  piRooted_le_of_upper G hconn r k ((piK_spec G hconn k).1 r)

theorem piDist_single_eq_piRooted {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (k : Nat) : piDist G hconn (single r k) = piRooted G hconn r k := by
  apply Nat.le_antisymm
  · apply piDist_le_of_upper
    intro B hB
    exact delivers_iff_coversDist_single.mp ((piRooted_spec G hconn r k).1 B hB)
  · apply piRooted_le_of_upper
    intro B hB
    exact delivers_iff_coversDist_single.mpr ((piDist_spec G hconn (single r k)).1 B hB)

/-- General subadditive partition upper bound: `π(G, D₁ + D₂) ≤ π(G, D₁) + π(G, D₂)`
    (and in fact `≤ π(G, D₁) + π(G, D₂) - 1` when both `≥ 1`, Wait: `π(G, D₁) + π(G, D₂)`
    holds unconditionally; for `π_k(G, r) ≤ k * π(G, r)` this is immediate!). -/
theorem piDist_add_le {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (D₁ D₂ : Board V) :
    piDist G hconn (addBoard D₁ D₂) ≤ piDist G hconn D₁ + piDist G hconn D₂ := by
  apply piDist_le_of_upper
  intro B hB
  rcases trim_board G B (piDist G hconn D₁) (by omega) with ⟨A, hAB, hAm⟩
  let R : Board V := fun v => B v - A v
  have hBeq : B = addBoard A R := by funext v; unfold addBoard R; have := hAB v; omega
  have hRm : piDist G hconn D₂ ≤ mass G R := by
    have hsum : mass G B = mass G A + mass G R := by rw [hBeq, mass_add]
    omega
  rw [hBeq]
  exact coversDist_add G
    ((piDist_spec G hconn D₁).1 A (by omega))
    ((piDist_spec G hconn D₂).1 R hRm)

theorem piRooted_mul_le {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G)
    (r : V) (k : Nat) :
    piRooted G hconn r k ≤ k * piRooted G hconn r 1 := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact piRooted_le_of_upper G hconn r 0 (fun B _ => ⟨B, .refl B, Nat.zero_le _⟩)
  | succ m ih =>
    have hadd : single r (m + 1) = addBoard (single r m) (single r 1) := by
      funext v; unfold addBoard single; split <;> omega
    have h1 := piDist_add_le G hconn (single r m) (single r 1)
    rw [← hadd, piDist_single_eq_piRooted, piDist_single_eq_piRooted, piDist_single_eq_piRooted] at h1
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem piK_mul_le {V : Type} [DecidableEq V] (G : Graph V) (hconn : Connected G) (k : Nat) :
    piK G hconn k ≤ k * piK G hconn 1 := by
  apply piK_le_of_upper
  intro r B hB
  have h1 := piRooted_mul_le G hconn r k
  have h2 := piRooted_le_piK G hconn r 1
  have h3 : piRooted G hconn r k ≤ k * piK G hconn 1 :=
    Nat.le_trans h1 (Nat.mul_le_mul_left k h2)
  exact (piRooted_spec G hconn r k).1 B (Nat.le_trans h3 hB)

end GraphPebbling.Core
