/-
  Paper D: Infinite Layered Odd-Split Family `Λ_D^{ttf}` & `Λ_D^{(t)}`
  (Structural properties, rooted prices, odd-2PP failure envelope, & unconditional full PZL-2PP).

  Self-contained in Lean 4.34.1 (no Mathlib, zero sorry, zero custom axioms).
  Imports `PebblingCore`, `Splitting`, and `PaperD_TwoPebbling`.
-/
import PebblingCore
import Splitting
import PaperD_TwoPebbling

namespace GraphPebbling.PaperD

open GraphPebbling.Core

private def restrictBoard {V : Type} [DecidableEq V] (S : List V) (B : Board V) : Board V :=
  fun v => if v ∈ S then B v else 0

private theorem restrictBoard_le {V : Type} [DecidableEq V] (S : List V) (B : Board V) :
    leBoard (restrictBoard S B) B := fun v => by
  unfold restrictBoard; split <;> omega

private theorem total_scale_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    total xs (fun x => f x * c) = total xs f * c := by
  induction xs with
  | nil => simp [total]
  | cons a t ih => simp only [total_cons, ih, Nat.add_mul]

private theorem total_le_on {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g :=
  total_le_total h

private theorem le_total_mem {α : Type} (xs : List α) (f : α → Nat) {x : α} (hx : x ∈ xs) :
    f x ≤ total xs f :=
  le_total_of_mem hx

private theorem total_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    total (l.map g) f = total l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, total_cons, ih]

private theorem total_finRange_add (a b : Nat) (f : Fin (a + b) → Nat) :
    total (List.finRange (a + b)) f =
    total (List.finRange a) (fun x => f ⟨x.val, by omega⟩) +
    total (List.finRange b) (fun x => f ⟨a + x.val, by omega⟩) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hL : total (List.finRange ((a + b) + 1)) f =
        total (List.finRange (a + b)) (fun x => f x.castSucc) + f (Fin.last (a + b)) := by
      rw [List.finRange_succ_last, total_append, total_map, total_cons, total_nil, Nat.add_zero]
    have hR : total (List.finRange (b + 1)) (fun x => f ⟨a + x.val, by omega⟩) =
        total (List.finRange b) (fun x => f ⟨a + x.val, by omega⟩) + f ⟨a + b, by omega⟩ := by
      rw [List.finRange_succ_last, total_append, total_map, total_cons, total_nil]
      simp only [Nat.add_zero]
      congr 1
    change total (List.finRange ((a + b) + 1)) f = _
    rw [hL, ih (fun x => f x.castSucc), hR]
    have h1 : total (List.finRange a) (fun x : Fin a => f (⟨x.val, by omega⟩ : Fin (a + b)).castSucc) =
        total (List.finRange a) (fun x : Fin a => f ⟨x.val, by omega⟩) :=
      total_congr (fun _ _ => rfl)
    have h2 : total (List.finRange b) (fun x : Fin b => f (⟨a + x.val, by omega⟩ : Fin (a + b)).castSucc) =
        total (List.finRange b) (fun x : Fin b => f ⟨a + x.val, by omega⟩) :=
      total_congr (fun _ _ => rfl)
    have h3 : f (Fin.last (a + b)) = f ⟨a + b, by omega⟩ := rfl
    rw [h1, h2, h3]; omega

private theorem total_finRange_split {n : Nat} (a b : Nat) (h : n = a + b) (f : Fin n → Nat) :
    total (List.finRange n) f =
    total (List.finRange a) (fun x => f ⟨x.val, by omega⟩) +
    total (List.finRange b) (fun x => f ⟨a + x.val, by omega⟩) := by
  subst h
  exact total_finRange_add a b f

/-! ## 1. Vertex Type, Graph Definition `LambdaTTF`, and Enumeration -/

/-- Vertices of the `(D + 1)`-layer true-twin-free graph `Λ_D^{ttf}(s; r3, r1)`:
    - `v0`: root layer `L_0`
    - `up j k`: independent-set layer `L_{j+1}` (`0 ≤ j < D - 3`, `0 ≤ k < s j`)
    - `mid i`: clique layer `L_{D-2}` (`0 ≤ i < r3 + r1`)
    - `bot3 i t`: size-3 group `C_i ⊆ L_{D-1}` (`0 ≤ i < r3`, `t ∈ Fin 3`)
    - `bot1 i`: size-1 group `C_{r3 + i} ⊆ L_{D-1}` (`0 ≤ i < r1`)
    - `vx`: bottom apex `L_D = {x}` -/
inductive LambdaVert (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat) : Type where
  | v0 : LambdaVert D s r3 r1
  | up (j : Fin (D - 3)) (k : Fin (s j)) : LambdaVert D s r3 r1
  | mid (i : Fin (r3 + r1)) : LambdaVert D s r3 r1
  | bot3 (i : Fin r3) (t : Fin 3) : LambdaVert D s r3 r1
  | bot1 (i : Fin r1) : LambdaVert D s r3 r1
  | vx : LambdaVert D s r3 r1
  deriving DecidableEq

/-- Layer index `0, 1, ..., D` of a vertex in `Λ_D^{ttf}`. -/
def lambdaLayer {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} :
    LambdaVert D s r3 r1 → Nat
  | .v0 => 0
  | .up j _ => j.val + 1
  | .mid _ => D - 2
  | .bot3 _ _ => D - 1
  | .bot1 _ => D - 1
  | .vx => D

/-- Decidable adjacency of `Λ_D^{ttf}(s; r3, r1)`. -/
def lambdaAdjBool {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} :
    LambdaVert D s r3 r1 → LambdaVert D s r3 r1 → Bool
  | .v0, .up j _ => decide (j.val = 0)
  | .up j _, .v0 => decide (j.val = 0)
  | .up j1 _, .up j2 _ => decide (j1.val + 1 = j2.val ∨ j2.val + 1 = j1.val)
  | .up j _, .mid _ => decide (j.val + 1 = D - 3)
  | .mid _, .up j _ => decide (j.val + 1 = D - 3)
  | .mid i1, .mid i2 => decide (i1 ≠ i2)
  | .mid i, .bot3 i' _ => decide (i.val = i'.val)
  | .bot3 i' _, .mid i => decide (i.val = i'.val)
  | .mid i, .bot1 i' => decide (i.val = r3 + i'.val)
  | .bot1 i', .mid i => decide (i.val = r3 + i'.val)
  | .bot3 i1 _, .bot3 i2 _ => decide (i1 ≠ i2)
  | .bot3 _ _, .bot1 _ => true
  | .bot1 _, .bot3 _ _ => true
  | .bot1 i1, .bot1 i2 => decide (i1 ≠ i2)
  | .bot3 _ _, .vx => true
  | .vx, .bot3 _ _ => true
  | .bot1 _, .vx => true
  | .vx, .bot1 _ => true
  | _, _ => false

theorem lambdaAdjBool_irrefl {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (u : LambdaVert D s r3 r1) : lambdaAdjBool u u = false := by
  cases u <;> simp [lambdaAdjBool]

theorem lambdaAdjBool_symm {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (u v : LambdaVert D s r3 r1) : lambdaAdjBool u v = lambdaAdjBool v u := by
  cases u <;> cases v <;> simp [lambdaAdjBool, Or.comm, ne_comm]

/-- Sum of upper layer widths `∑_{j=0}^{D-4} s_j`. -/
def sumUp (D : Nat) (s : Fin (D - 3) → Nat) : Nat :=
  total (List.finRange (D - 3)) s

/-- Explicit duplicate-free vertex list for `Λ_D^{ttf}`. -/
def lambdaVerts (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat) : List (LambdaVert D s r3 r1) :=
  [.v0]
  ++ (List.finRange (D - 3)).flatMap (fun j => (List.finRange (s j)).map (LambdaVert.up j))
  ++ (List.finRange (r3 + r1)).map LambdaVert.mid
  ++ (List.finRange r3).flatMap (fun i => (List.finRange 3).map (LambdaVert.bot3 i))
  ++ (List.finRange r1).map LambdaVert.bot1
  ++ [.vx]

private theorem nodup_singleton {α : Type} (a : α) : ([a] : List α).Nodup :=
  List.nodup_cons.mpr ⟨by simp, .nil⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hn : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hn.1 (hinj b a hfb ▸ hb)

private theorem nodup_append_disj {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rcases List.mem_append.mp hmem with ht | hl2
    · exact h1.1 ht
    · exact hdisj a (List.mem_cons_self ..) hl2

private theorem nodup_flatMap_disj {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    apply nodup_append_disj (hf a (List.mem_cons_self ..))
    · exact ih hl.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
    · intro x hxa hxt
      rcases List.mem_flatMap.mp hxt with ⟨b, hb, hxb⟩
      have hab : a ≠ b := fun h => hl.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab x hxa hxb

theorem lambdaVerts_nodup (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat) :
    (lambdaVerts D s r3 r1).Nodup := by
  unfold lambdaVerts
  have h1 : ([LambdaVert.v0 (D := D) (s := s) (r3 := r3) (r1 := r1)]).Nodup :=
    nodup_singleton _
  have h2 : ((List.finRange (D - 3)).flatMap
      (fun j => (List.finRange (s j)).map (LambdaVert.up (D := D) (s := s) (r3 := r3) (r1 := r1) j))).Nodup := by
    apply nodup_flatMap_disj (List.nodup_finRange _)
    · intro j _; exact nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange _)
    · intro j1 _ j2 _ hne x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨k1, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨k2, _, heq⟩
      injection heq with hj; exact hne hj.symm
  have h3 : ((List.finRange (r3 + r1)).map
      (LambdaVert.mid (D := D) (s := s) (r3 := r3) (r1 := r1))).Nodup :=
    nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange _)
  have h4 : ((List.finRange r3).flatMap
      (fun i => (List.finRange 3).map (LambdaVert.bot3 (D := D) (s := s) (r3 := r3) (r1 := r1) i))).Nodup := by
    apply nodup_flatMap_disj (List.nodup_finRange _)
    · intro i _; exact nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange _)
    · intro i1 _ i2 _ hne x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨t1, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨t2, _, heq⟩
      injection heq with hi; exact hne hi.symm
  have h5 : ((List.finRange r1).map
      (LambdaVert.bot1 (D := D) (s := s) (r3 := r3) (r1 := r1))).Nodup :=
    nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange _)
  have h6 : ([LambdaVert.vx (D := D) (s := s) (r3 := r3) (r1 := r1)]).Nodup :=
    nodup_singleton _
  have h12 := nodup_append_disj h1 h2 (fun x hx1 hx2 => by
    simp only [List.mem_singleton] at hx1; subst hx1
    rcases List.mem_flatMap.mp hx2 with ⟨_, _, hm⟩
    rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc)
  have h123 := nodup_append_disj h12 h3 (fun x hx1 hx2 => by
    rcases List.mem_map.mp hx2 with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx1 with h1' | h2'
    · simp only [List.mem_singleton] at h1'; cases h1'
    · rcases List.mem_flatMap.mp h2' with ⟨_, _, hm⟩
      rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc)
  have h1234 := nodup_append_disj h123 h4 (fun x hx1 hx2 => by
    rcases List.mem_flatMap.mp hx2 with ⟨_, _, hm⟩
    rcases List.mem_map.mp hm with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx1 with h12' | h3'
    · rcases List.mem_append.mp h12' with h1' | h2'
      · simp only [List.mem_singleton] at h1'; cases h1'
      · rcases List.mem_flatMap.mp h2' with ⟨_, _, hm2⟩
        rcases List.mem_map.mp hm2 with ⟨_, _, hc⟩; cases hc
    · rcases List.mem_map.mp h3' with ⟨_, _, hc⟩; cases hc)
  have h12345 := nodup_append_disj h1234 h5 (fun x hx1 hx2 => by
    rcases List.mem_map.mp hx2 with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx1 with h123' | h4'
    · rcases List.mem_append.mp h123' with h12' | h3'
      · rcases List.mem_append.mp h12' with h1' | h2'
        · simp only [List.mem_singleton] at h1'; cases h1'
        · rcases List.mem_flatMap.mp h2' with ⟨_, _, hm⟩
          rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
      · rcases List.mem_map.mp h3' with ⟨_, _, hc⟩; cases hc
    · rcases List.mem_flatMap.mp h4' with ⟨_, _, hm⟩
      rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc)
  exact nodup_append_disj h12345 h6 (fun x hx1 hx2 => by
    simp only [List.mem_singleton] at hx2; subst hx2
    rcases List.mem_append.mp hx1 with h1234' | h5'
    · rcases List.mem_append.mp h1234' with h123' | h4'
      · rcases List.mem_append.mp h123' with h12' | h3'
        · rcases List.mem_append.mp h12' with h1' | h2'
          · simp only [List.mem_singleton] at h1'; cases h1'
          · rcases List.mem_flatMap.mp h2' with ⟨_, _, hm⟩
            rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
        · rcases List.mem_map.mp h3' with ⟨_, _, hc⟩; cases hc
      · rcases List.mem_flatMap.mp h4' with ⟨_, _, hm⟩
        rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
    · rcases List.mem_map.mp h5' with ⟨_, _, hc⟩; cases hc)

theorem lambdaVerts_complete (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat)
    (v : LambdaVert D s r3 r1) : v ∈ lambdaVerts D s r3 r1 := by
  unfold lambdaVerts
  cases v with
  | v0 => simp
  | up j k =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    left; left; left; left; right; exact ⟨j, k, rfl⟩
  | mid i =>
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
    left; left; left; right; exact ⟨i, rfl⟩
  | bot3 i t =>
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    left; left; right; exact ⟨i, t, rfl⟩
  | bot1 i =>
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
    left; right; exact ⟨i, rfl⟩
  | vx => simp

/-- The true-twin-free layered graph `Λ_D^{ttf}(s_1, …, s_{D-3}; r3, r1)`. -/
def LambdaTTF (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat) :
    Graph (LambdaVert D s r3 r1) where
  verts := lambdaVerts D s r3 r1
  nodup := lambdaVerts_nodup D s r3 r1
  complete := lambdaVerts_complete D s r3 r1
  adj u v := lambdaAdjBool u v = true
  symm := fun h => by rw [lambdaAdjBool_symm]; exact h
  irrefl := fun u h => by rw [lambdaAdjBool_irrefl] at h; cases h

instance instDecidableLambdaAdj {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (u v : LambdaVert D s r3 r1) : Decidable ((LambdaTTF D s r3 r1).adj u v) :=
  inferInstanceAs (Decidable (lambdaAdjBool u v = true))

/-- Canonical Class-0 family `Λ_D^{ttf}(s)` with `r3 = r1 = 2^(D-3)`. -/
def LambdaCanon (D : Nat) (s : Fin (D - 3) → Nat) :
    Graph (LambdaVert D s (2 ^ (D - 3)) (2 ^ (D - 3))) :=
  LambdaTTF D s (2 ^ (D - 3)) (2 ^ (D - 3))

/-- Standard power-of-2 upper widths `s_j = 2^(j + 1)` (`n = 2^D` when `t = 0`). -/
def stdWidths (D : Nat) : Fin (D - 3) → Nat := fun j => 2 ^ (j.val + 1)

/-- Standard order-`2^D` canonical graph `Λ_D^{ttf}` (`s_j = 2^j`, `r3 = r1 = 2^(D-3)`). -/
def LambdaStd (D : Nat) :
    Graph (LambdaVert D (stdWidths D) (2 ^ (D - 3)) (2 ^ (D - 3))) :=
  LambdaCanon D (stdWidths D)

/-- Truncated non-Class-0 family `Λ_D^{(t)}` (`s_j = 2^j`, `r3 = 2^(D-3)`, `r1 = 2^(D-3) - t`). -/
def LambdaTrunc (D t : Nat) :
    Graph (LambdaVert D (stdWidths D) (2 ^ (D - 3)) (2 ^ (D - 3) - t)) :=
  LambdaTTF D (stdWidths D) (2 ^ (D - 3)) (2 ^ (D - 3) - t)

/-! ### Sum & Order Helper Lemmas -/

private theorem total_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    total (l.flatMap g) f = total l (fun a => total (g a) f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, total_append, total_cons, ih]

private theorem length_flatMap_eq_total {α β : Type} (l : List α) (g : α → List β) :
    (l.flatMap g).length = total l (fun a => (g a).length) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.length_append, total_cons, ih]

private theorem total_const_list {α : Type} (l : List α) (c : Nat) :
    total l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    simp only [total_cons, List.length_cons, ih, Nat.succ_mul]; omega

/-- Exact decomposition of any sum over `V(Λ_D^{ttf})` into the 6 vertex families. -/
theorem lambda_total_eq {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (f : LambdaVert D s r3 r1 → Nat) :
    total (LambdaTTF D s r3 r1).verts f =
      f .v0 +
      total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => f (.up j k))) +
      total (List.finRange (r3 + r1)) (fun i => f (.mid i)) +
      total (List.finRange r3) (fun i => total (List.finRange 3) (fun t => f (.bot3 i t))) +
      total (List.finRange r1) (fun i => f (.bot1 i)) +
      f .vx := by
  change total (lambdaVerts D s r3 r1) f = _
  unfold lambdaVerts
  simp only [total_append, total_cons, total_nil, Nat.add_zero, total_flatMap, total_map]

/-- Exact vertex count of `Λ_D^{ttf}(s; r3, r1)`: `2 + ∑ s_j + 4 r3 + 2 r1`. -/
theorem lambda_order (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat) :
    (LambdaTTF D s r3 r1).order = 2 + sumUp D s + 4 * r3 + 2 * r1 := by
  change (lambdaVerts D s r3 r1).length = _
  unfold lambdaVerts sumUp
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_flatMap_eq_total, List.length_map, List.length_finRange, total_const_list]
  have heta : total (List.finRange (D - 3)) (fun a => s a) = total (List.finRange (D - 3)) s := rfl
  rw [heta]; omega

/-- Exact sum `∑_{j=0}^{m-1} 2^(j+1) = 2^(m+1) - 2`. -/
theorem sum_pow2_succ : ∀ m : Nat,
    total (List.finRange m) (fun j : Fin m => 2 ^ (j.val + 1)) + 2 = 2 ^ (m + 1)
  | 0 => by decide
  | m + 1 => by
    rw [List.finRange_succ_last, total_append, total_map, total_cons, total_nil, Nat.add_zero]
    have ih := sum_pow2_succ m
    simp only [Fin.val_castSucc, Fin.val_last] at *
    have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
      rw [Nat.pow_succ]; omega
    omega

theorem sumUp_stdWidths (D : Nat) (hD : 4 ≤ D) :
    sumUp D (stdWidths D) + 2 = 2 ^ (D - 2) := by
  unfold sumUp stdWidths
  have h := sum_pow2_succ (D - 3)
  have hD' : D - 3 + 1 = D - 2 := by omega
  rw [hD'] at h; exact h

theorem lambdaStd_order (D : Nat) (hD : 4 ≤ D) :
    (LambdaStd D).order = 2 ^ D := by
  unfold LambdaStd LambdaCanon
  rw [lambda_order]
  have hsum := sumUp_stdWidths D hD
  have h1 : 2 ^ (D - 2) = 2 * 2 ^ (D - 3) := by
    calc 2 ^ (D - 2) = 2 ^ ((D - 3) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (D - 3) := by rw [Nat.pow_succ]; omega
  have h2 : 2 ^ D = 8 * 2 ^ (D - 3) := by
    calc 2 ^ D = 2 ^ ((D - 3) + 3) := congrArg (2 ^ ·) (by omega)
      _ = 8 * 2 ^ (D - 3) := by rw [Nat.pow_add]; omega
  omega

theorem lambdaTrunc_order (D t : Nat) (hD : 4 ≤ D) (ht : t ≤ 2 ^ (D - 3)) :
    (LambdaTrunc D t).order = 2 ^ D - 2 * t := by
  unfold LambdaTrunc
  rw [lambda_order]
  have hsum := sumUp_stdWidths D hD
  have h1 : 2 ^ (D - 2) = 2 * 2 ^ (D - 3) := by
    calc 2 ^ (D - 2) = 2 ^ ((D - 3) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (D - 3) := by rw [Nat.pow_succ]; omega
  have h2 : 2 ^ D = 8 * 2 ^ (D - 3) := by
    calc 2 ^ D = 2 ^ ((D - 3) + 3) := congrArg (2 ^ ·) (by omega)
      _ = 8 * 2 ^ (D - 3) := by rw [Nat.pow_add]; omega
  omega

/-! ## 2. True-Twin-Free, Diameter `D`, and Exact Connectivity `κ` -/

/-- Helper witness inside group `i : Fin (r3 + r1)` in `L_{D-1}`. -/
private def groupMember {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) : LambdaVert D s r3 r1 :=
  if h : i.val < r3 then .bot3 ⟨i.val, h⟩ ⟨0, by decide⟩
  else .bot1 ⟨i.val - r3, by omega⟩

private theorem groupMember_adj_mid {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i j : Fin (r3 + r1)) :
    (LambdaTTF D s r3 r1).adj (groupMember i) (.mid j) ↔ j = i := by
  unfold groupMember LambdaTTF; dsimp only
  by_cases h : i.val < r3
  · simp only [h, ↓reduceDIte, lambdaAdjBool, decide_eq_true_eq]
    constructor
    · intro heq; exact Fin.ext heq
    · intro heq; subst heq; rfl
  · simp only [h, ↓reduceDIte, lambdaAdjBool, decide_eq_true_eq]
    constructor
    · intro heq; exact Fin.ext (by omega)
    · intro heq; subst heq; omega

/-- `Λ_D^{ttf}` is true-twin-free for all `D ≥ 4`, `s_j ≥ 2`, `r3 ≥ 1`, `r3 + r1 ≥ 2`. -/
theorem lambda_true_twin_free (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat)
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (_hr3 : 1 ≤ r3) (hs2 : 2 ≤ r3 + r1) :
    IsTrueTwinFree (LambdaTTF D s r3 r1) := by
  rintro ⟨u, v, huv, htwin⟩
  have hadj : ∀ x y, (LambdaTTF D s r3 r1).adj x y ↔ lambdaAdjBool x y = true := fun _ _ => Iff.rfl
  cases u with
  | v0 =>
    cases v with
    | up j k =>
      have hj0 : j.val = 0 := by simpa [LambdaTTF, lambdaAdjBool] using huv
      by_cases hD4 : D = 4
      · have hw := (htwin (.mid ⟨0, by omega⟩)).mpr (Or.inr (by
          simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega))
        rcases hw with hc | hc
        · cases hc
        · simp [LambdaTTF, lambdaAdjBool] at hc
      · have hj1 : 1 < D - 3 := by omega
        have hk1 : 0 < s ⟨1, hj1⟩ := by have := hs ⟨1, hj1⟩; omega
        have hw := (htwin (.up ⟨1, hj1⟩ ⟨0, hk1⟩)).mpr (Or.inr (by
          simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega))
        rcases hw with hc | hc
        · cases hc
        · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc; omega
    | _ => simp [LambdaTTF, lambdaAdjBool] at huv
  | up j1 k1 =>
    cases v with
    | v0 =>
      have hj0 : j1.val = 0 := by simpa [LambdaTTF, lambdaAdjBool] using huv
      by_cases hD4 : D = 4
      · have hw := (htwin (.mid ⟨0, by omega⟩)).mp (Or.inr (by
          simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega))
        rcases hw with hc | hc
        · cases hc
        · simp [LambdaTTF, lambdaAdjBool] at hc
      · have hj1 : 1 < D - 3 := by omega
        have hk1 : 0 < s ⟨1, hj1⟩ := by have := hs ⟨1, hj1⟩; omega
        have hw := (htwin (.up ⟨1, hj1⟩ ⟨0, hk1⟩)).mp (Or.inr (by
          simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega))
        rcases hw with hc | hc
        · cases hc
        · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc; omega
    | up j2 k2 =>
      have hdiff : j1.val + 1 = j2.val ∨ j2.val + 1 = j1.val := by
        simpa [LambdaTTF, lambdaAdjBool] using huv
      rcases hdiff with hlt | hgt
      · by_cases hj0 : j1.val = 0
        · have hw := (htwin .v0).mp (Or.inr (by
            simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; exact hj0))
          rcases hw with hc | hc
          · cases hc
          · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc; omega
        · have hprev : j1.val - 1 < D - 3 := by omega
          have hkp : 0 < s ⟨j1.val - 1, hprev⟩ := by have := hs ⟨j1.val - 1, hprev⟩; omega
          have hw := (htwin (.up ⟨j1.val - 1, hprev⟩ ⟨0, hkp⟩)).mp (Or.inr (by
            simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega))
          rcases hw with hc | hc
          · injection hc with hj _; have := congrArg Fin.val hj; dsimp only at this; omega
          · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc; omega
      · by_cases hj0 : j2.val = 0
        · have hw := (htwin .v0).mpr (Or.inr (by
            simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; exact hj0))
          rcases hw with hc | hc
          · cases hc
          · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc; omega
        · have hprev : j2.val - 1 < D - 3 := by omega
          have hkp : 0 < s ⟨j2.val - 1, hprev⟩ := by have := hs ⟨j2.val - 1, hprev⟩; omega
          have hw := (htwin (.up ⟨j2.val - 1, hprev⟩ ⟨0, hkp⟩)).mpr (Or.inr (by
            simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega))
          rcases hw with hc | hc
          · injection hc with hj _; have := congrArg Fin.val hj; dsimp only at this; omega
          · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc; omega
    | mid i =>
      have hw := (htwin (groupMember i)).mpr (Or.inr ((groupMember_adj_mid i i).mpr rfl))
      rcases hw with hc | hc
      · unfold groupMember at hc; split at hc <;> cases hc
      · unfold groupMember LambdaTTF at hc; dsimp only at hc
        split at hc <;> simp [lambdaAdjBool] at hc
    | _ => simp [LambdaTTF, lambdaAdjBool] at huv
  | mid i1 =>
    cases v with
    | up j2 k2 =>
      have hw := (htwin (groupMember i1)).mp (Or.inr ((groupMember_adj_mid i1 i1).mpr rfl))
      rcases hw with hc | hc
      · unfold groupMember at hc; split at hc <;> cases hc
      · unfold groupMember LambdaTTF at hc; dsimp only at hc
        split at hc <;> simp [lambdaAdjBool] at hc
    | mid i2 =>
      have hne : i1 ≠ i2 := by simpa [LambdaTTF, lambdaAdjBool] using huv
      have hw := (htwin (groupMember i1)).mp (Or.inr ((groupMember_adj_mid i1 i1).mpr rfl))
      rcases hw with hc | hc
      · unfold groupMember at hc; split at hc <;> cases hc
      · exact hne ((groupMember_adj_mid i1 i2).mp hc).symm
    | bot3 i2 t2 =>
      have hw := (htwin .vx).mpr (Or.inr (by simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp [LambdaTTF, lambdaAdjBool] at hc
    | bot1 i2 =>
      have hw := (htwin .vx).mpr (Or.inr (by simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp [LambdaTTF, lambdaAdjBool] at hc
    | _ => simp [LambdaTTF, lambdaAdjBool] at huv
  | bot3 i1 t1 =>
    cases v with
    | mid i2 =>
      have hw := (htwin .vx).mp (Or.inr (by simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp [LambdaTTF, lambdaAdjBool] at hc
    | bot3 i2 t2 =>
      have hne : i1 ≠ i2 := by simpa [LambdaTTF, lambdaAdjBool] using huv
      have hw := (htwin (.mid ⟨i1.val, by omega⟩)).mp (Or.inr (by
        simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc
        exact hne (Fin.ext hc)
    | bot1 i2 =>
      have hw := (htwin (.mid ⟨i1.val, by omega⟩)).mp (Or.inr (by
        simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc; omega
    | vx =>
      have hw := (htwin (.mid ⟨i1.val, by omega⟩)).mp (Or.inr (by
        simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp [LambdaTTF, lambdaAdjBool] at hc
    | _ => simp [LambdaTTF, lambdaAdjBool] at huv
  | bot1 i1 =>
    cases v with
    | mid i2 =>
      have hw := (htwin .vx).mp (Or.inr (by simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp [LambdaTTF, lambdaAdjBool] at hc
    | bot3 i2 t2 =>
      have hw := (htwin (.mid ⟨r3 + i1.val, by omega⟩)).mp (Or.inr (by
        simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc; omega
    | bot1 i2 =>
      have hne : i1 ≠ i2 := by simpa [LambdaTTF, lambdaAdjBool] using huv
      have hw := (htwin (.mid ⟨r3 + i1.val, by omega⟩)).mp (Or.inr (by
        simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq] at hc
        exact hne (Fin.ext (by omega))
    | vx =>
      have hw := (htwin (.mid ⟨r3 + i1.val, by omega⟩)).mp (Or.inr (by
        simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp [LambdaTTF, lambdaAdjBool] at hc
    | _ => simp [LambdaTTF, lambdaAdjBool] at huv
  | vx =>
    cases v with
    | bot3 i2 t2 =>
      have hw := (htwin (.mid ⟨i2.val, by omega⟩)).mpr (Or.inr (by
        simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp [LambdaTTF, lambdaAdjBool] at hc
    | bot1 i2 =>
      have hw := (htwin (.mid ⟨r3 + i2.val, by omega⟩)).mpr (Or.inr (by
        simp [LambdaTTF, lambdaAdjBool]))
      rcases hw with hc | hc
      · cases hc
      · simp [LambdaTTF, lambdaAdjBool] at hc
    | _ => simp [LambdaTTF, lambdaAdjBool] at huv

/-! ### Layer Distance Bounds & Diameter `D` -/

theorem lambdaLayer_adj_diff {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} (hD : 4 ≤ D)
    {u v : LambdaVert D s r3 r1} (h : (LambdaTTF D s r3 r1).adj u v) :
    lambdaLayer v ≤ lambdaLayer u + 1 ∧ lambdaLayer u ≤ lambdaLayer v + 1 := by
  cases u <;> cases v <;> simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq, lambdaLayer] at h ⊢ <;>
    (try cases h) <;> omega

theorem walkLen_layer_le {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} (hD : 4 ≤ D)
    {u v : LambdaVert D s r3 r1} {d : Nat} (w : WalkLen (LambdaTTF D s r3 r1) u v d) :
    lambdaLayer v ≤ lambdaLayer u + d := by
  induction w with
  | refl => omega
  | step hadj _ ih =>
    have h1 := (lambdaLayer_adj_diff hD hadj).1; omega

private theorem walk_up_chain {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (hs : ∀ j, 2 ≤ s j) :
    ∀ (d : Nat) (a b : Fin (D - 3)) (ka : Fin (s a)) (kb : Fin (s b)),
      a.val + d = b.val →
      WalkLen (LambdaTTF D s r3 r1) (.up a ka) (.up b kb) (if d = 0 ∧ ka.val ≠ kb.val then 2 else d) := by
  intro d; induction d with
  | zero =>
    intro a b ka kb hab
    have heq : a = b := Fin.ext (by omega)
    subst heq
    by_cases hk : ka.val = kb.val
    · have hkeq : ka = kb := Fin.ext hk
      subst hkeq; simp; exact .refl _
    · have hcond : (0 = 0 ∧ ka.val ≠ kb.val) := ⟨rfl, hk⟩
      have hite : (if 0 = 0 ∧ ka.val ≠ kb.val then 2 else 0) = 2 := by simp [hk]
      rw [hite]
      by_cases ha0 : a.val = 0
      · exact WalkLen.step (G := LambdaTTF D s r3 r1) (v := LambdaVert.v0)
          (by simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; exact ha0)
          (WalkLen.step (by simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; exact ha0) (.refl _))
      · have hp : a.val - 1 < D - 3 := by omega
        have hkp : 0 < s ⟨a.val - 1, hp⟩ := by have := hs ⟨a.val - 1, hp⟩; omega
        exact WalkLen.step (G := LambdaTTF D s r3 r1) (v := LambdaVert.up ⟨a.val - 1, hp⟩ ⟨0, hkp⟩)
          (by simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega)
          (WalkLen.step (by simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega) (.refl _))
  | succ d ih =>
    intro a b ka kb hab
    have hne : d + 1 ≠ 0 := Nat.succ_ne_zero d
    simp only [hne, false_and, ↓reduceIte]
    cases d with
    | zero =>
      exact .step (by simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega) (.refl _)
    | succ d' =>
      have hm : a.val + 1 < D - 3 := by omega
      have hkm : 0 < s ⟨a.val + 1, hm⟩ := by have := hs ⟨a.val + 1, hm⟩; omega
      have hrest := ih ⟨a.val + 1, hm⟩ b ⟨0, hkm⟩ kb (by dsimp only; omega)
      have hne' : d' + 1 ≠ 0 := Nat.succ_ne_zero d'
      simp only [hne', false_and, ↓reduceIte] at hrest
      exact .step (by simp [LambdaTTF, lambdaAdjBool]) hrest

private theorem walk_v0_to_mid {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (i : Fin (r3 + r1)) :
    WalkLen (LambdaTTF D s r3 r1) .v0 (.mid i) (D - 2) := by
  have h0 : 0 < D - 3 := by omega
  have hl : D - 4 < D - 3 := by omega
  have hk0 : 0 < s ⟨0, h0⟩ := by have := hs ⟨0, h0⟩; omega
  have hkl : 0 < s ⟨D - 4, hl⟩ := by have := hs ⟨D - 4, hl⟩; omega
  have hchain : WalkLen (LambdaTTF D s r3 r1) (.up ⟨0, h0⟩ ⟨0, hk0⟩) (.up ⟨D - 4, hl⟩ ⟨0, hkl⟩) (D - 4) := by
    have h := walk_up_chain (r3 := r3) (r1 := r1) hs (D - 4) ⟨0, h0⟩ ⟨D - 4, hl⟩ ⟨0, hk0⟩ ⟨0, hkl⟩ (by dsimp only; omega)
    simpa using h
  have hstep1 : (LambdaTTF D s r3 r1).adj .v0 (.up ⟨0, h0⟩ ⟨0, hk0⟩) := by
    simp [LambdaTTF, lambdaAdjBool]
  have hstep2 : (LambdaTTF D s r3 r1).adj (.up ⟨D - 4, hl⟩ ⟨0, hkl⟩) (.mid i) := by
    simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega
  have hwalk := walkLen_trans (.step hstep1 hchain) (.step hstep2 (.refl _))
  have hlen : (D - 4 + 1) + 1 = D - 2 := by omega
  rwa [hlen] at hwalk

private theorem walk_up_to_mid {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (j : Fin (D - 3)) (k : Fin (s j)) (i : Fin (r3 + r1)) :
    WalkLen (LambdaTTF D s r3 r1) (.up j k) (.mid i) (D - 3 - j.val) := by
  have hl : D - 4 < D - 3 := by omega
  by_cases hlast : j.val = D - 4
  · have hlen : D - 3 - j.val = 1 := by omega
    rw [hlen]
    exact .step (by simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega) (.refl _)
  · have hkl : 0 < s ⟨D - 4, hl⟩ := by have := hs ⟨D - 4, hl⟩; omega
    have hch := walk_up_chain (r3 := r3) (r1 := r1) hs (D - 4 - j.val) j ⟨D - 4, hl⟩ k ⟨0, hkl⟩ (by dsimp only; omega)
    have hne : D - 4 - j.val ≠ 0 := by omega
    simp only [hne, false_and, ↓reduceIte] at hch
    have hstep : (LambdaTTF D s r3 r1).adj (.up ⟨D - 4, hl⟩ ⟨0, hkl⟩) (.mid i) := by
      simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega
    have hw := walkLen_trans hch (.step hstep (.refl _))
    have hlen : D - 4 - j.val + 1 = D - 3 - j.val := by omega
    rwa [hlen] at hw

private theorem walk_mid_to_bot {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) (v : LambdaVert D s r3 r1)
    (hv : (∃ i' t', v = .bot3 i' t') ∨ (∃ i', v = .bot1 i')) :
    ∃ d ≤ 2, WalkLen (LambdaTTF D s r3 r1) (.mid i) v d := by
  rcases hv with ⟨i', t', rfl⟩ | ⟨i', rfl⟩
  · by_cases heq : i.val = i'.val
    · exact ⟨1, by omega, .step (by simp [LambdaTTF, lambdaAdjBool, heq]) (.refl _)⟩
    · refine ⟨2, by omega, .step (v := .mid ⟨i'.val, by omega⟩) (by simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; intro h; apply heq; exact congrArg Fin.val h) ?_⟩
      exact .step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _)
  · by_cases heq : i.val = r3 + i'.val
    · exact ⟨1, by omega, .step (by simp [LambdaTTF, lambdaAdjBool, heq]) (.refl _)⟩
    · refine ⟨2, by omega, .step (v := .mid ⟨r3 + i'.val, by omega⟩) (by simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; intro h; apply heq; exact congrArg Fin.val h) ?_⟩
      exact .step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _)

/-- `Λ_D^{ttf}` is connected with exact diameter `D` and `d(v_0, x) = D`. -/
theorem lambda_diam_eq_D (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat)
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hr3 : 1 ≤ r3) :
    (∀ u v : LambdaVert D s r3 r1, ∃ d ≤ D, WalkLen (LambdaTTF D s r3 r1) u v d) ∧
    WalkLen (LambdaTTF D s r3 r1) .v0 .vx D ∧
    (∀ d < D, ¬ WalkLen (LambdaTTF D s r3 r1) .v0 .vx d) := by
  have hmid0 : 0 < r3 + r1 := by omega
  have hv0_vx : WalkLen (LambdaTTF D s r3 r1) .v0 .vx D := by
    have w1 := walk_v0_to_mid (r3 := r3) (r1 := r1) hD hs ⟨0, hmid0⟩
    have w2 : WalkLen (LambdaTTF D s r3 r1) (.mid ⟨0, hmid0⟩) .vx 2 :=
      .step (v := .bot3 ⟨0, by omega⟩ ⟨0, by decide⟩) (by simp [LambdaTTF, lambdaAdjBool])
        (.step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _))
    have wt := walkLen_trans w1 w2
    have hlen : D - 2 + 2 = D := by omega
    rwa [hlen] at wt
  have hno_short : ∀ d < D, ¬ WalkLen (LambdaTTF D s r3 r1) .v0 .vx d := fun d hd w => by
    have := walkLen_layer_le hD w
    simp [lambdaLayer] at this; omega
  have hall_le : ∀ u v : LambdaVert D s r3 r1, lambdaLayer u ≤ lambdaLayer v →
      ∃ d ≤ D, WalkLen (LambdaTTF D s r3 r1) u v d := by
    intro u v huv
    cases u with
    | v0 =>
      cases v with
      | v0 => exact ⟨0, by omega, .refl _⟩
      | up j k =>
        by_cases hj0 : j.val = 0
        · exact ⟨1, by omega, .step (by simp [LambdaTTF, lambdaAdjBool, hj0]) (.refl _)⟩
        · have h0 : 0 < D - 3 := by omega
          have hk0 : 0 < s ⟨0, h0⟩ := by have := hs ⟨0, h0⟩; omega
          have wch := walk_up_chain (r3 := r3) (r1 := r1) hs j.val ⟨0, h0⟩ j ⟨0, hk0⟩ k (by dsimp only; omega)
          simp only [hj0, false_and, ↓reduceIte] at wch
          exact ⟨j.val + 1, by omega, .step (by simp [LambdaTTF, lambdaAdjBool]) wch⟩
      | mid i => exact ⟨D - 2, by omega, walk_v0_to_mid hD hs i⟩
      | bot3 i t =>
        have w1 := walk_v0_to_mid (r3 := r3) (r1 := r1) hD hs ⟨i.val, by omega⟩
        exact ⟨D - 2 + 1, by omega, walkLen_trans w1 (.step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _))⟩
      | bot1 i =>
        have w1 := walk_v0_to_mid (r3 := r3) (r1 := r1) hD hs ⟨r3 + i.val, by omega⟩
        exact ⟨D - 2 + 1, by omega, walkLen_trans w1 (.step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _))⟩
      | vx => exact ⟨D, Nat.le_refl D, hv0_vx⟩
    | up j1 k1 =>
      cases v with
      | v0 => simp [lambdaLayer] at huv
      | up j2 k2 =>
        simp [lambdaLayer] at huv
        have w := walk_up_chain (r3 := r3) (r1 := r1) hs (j2.val - j1.val) j1 j2 k1 k2 (by omega)
        refine ⟨if j2.val - j1.val = 0 ∧ k1.val ≠ k2.val then 2 else j2.val - j1.val, ?_, w⟩
        split <;> omega
      | mid i => exact ⟨D - 3 - j1.val, by omega, walk_up_to_mid hD hs j1 k1 i⟩
      | bot3 i t =>
        have w1 := walk_up_to_mid (r3 := r3) (r1 := r1) hD hs j1 k1 ⟨i.val, by omega⟩
        exact ⟨D - 3 - j1.val + 1, by omega, walkLen_trans w1 (.step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _))⟩
      | bot1 i =>
        have w1 := walk_up_to_mid (r3 := r3) (r1 := r1) hD hs j1 k1 ⟨r3 + i.val, by omega⟩
        exact ⟨D - 3 - j1.val + 1, by omega, walkLen_trans w1 (.step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _))⟩
      | vx =>
        have w1 := walk_up_to_mid (r3 := r3) (r1 := r1) hD hs j1 k1 ⟨0, hmid0⟩
        have w2 : WalkLen (LambdaTTF D s r3 r1) (.mid ⟨0, hmid0⟩) .vx 2 :=
          .step (v := .bot3 ⟨0, by omega⟩ ⟨0, by decide⟩) (by simp [LambdaTTF, lambdaAdjBool])
            (.step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _))
        exact ⟨D - 3 - j1.val + 2, by omega, walkLen_trans w1 w2⟩
    | mid i1 =>
      cases v with
      | v0 => simp [lambdaLayer] at huv; omega
      | up j2 _ => simp [lambdaLayer] at huv; omega
      | mid i2 =>
        by_cases h : i1 = i2
        · subst h; exact ⟨0, by omega, .refl _⟩
        · exact ⟨1, by omega, .step (by simp [LambdaTTF, lambdaAdjBool, h]) (.refl _)⟩
      | bot3 i2 t2 =>
        rcases walk_mid_to_bot i1 (.bot3 i2 t2) (Or.inl ⟨i2, t2, rfl⟩) with ⟨d, hd, w⟩
        exact ⟨d, by omega, w⟩
      | bot1 i2 =>
        rcases walk_mid_to_bot i1 (.bot1 i2) (Or.inr ⟨i2, rfl⟩) with ⟨d, hd, w⟩
        exact ⟨d, by omega, w⟩
      | vx =>
        exact ⟨2, by omega, .step ((groupMember_adj_mid i1 i1).mpr rfl |> (LambdaTTF D s r3 r1).symm)
          (.step (by unfold groupMember LambdaTTF; dsimp only; split <;> simp [lambdaAdjBool]) (.refl _))⟩
    | bot3 i1 t1 =>
      cases v with
      | v0 | up _ _ | mid _ => simp [lambdaLayer] at huv; omega
      | bot3 i2 t2 =>
        exact ⟨2, by omega, .step (v := .vx) (by simp [LambdaTTF, lambdaAdjBool]) (.step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _))⟩
      | bot1 i2 =>
        exact ⟨1, by omega, .step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _)⟩
      | vx => exact ⟨1, by omega, .step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _)⟩
    | bot1 i1 =>
      cases v with
      | v0 | up _ _ | mid _ => simp [lambdaLayer] at huv; omega
      | bot3 i2 t2 =>
        exact ⟨1, by omega, .step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _)⟩
      | bot1 i2 =>
        exact ⟨2, by omega, .step (v := .vx) (by simp [LambdaTTF, lambdaAdjBool]) (.step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _))⟩
      | vx => exact ⟨1, by omega, .step (by simp [LambdaTTF, lambdaAdjBool]) (.refl _)⟩
    | vx =>
      cases v with
      | vx => exact ⟨0, by omega, .refl _⟩
      | _ => simp [lambdaLayer] at huv; omega
  refine ⟨fun u v => ?_, hv0_vx, hno_short⟩
  by_cases h : lambdaLayer u ≤ lambdaLayer v
  · exact hall_le u v h
  · rcases hall_le v u (by omega) with ⟨d, hd, w⟩
    exact ⟨d, hd, walkLen_symm w⟩

theorem lambda_connected (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat)
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hr3 : 1 ≤ r3) :
    Connected (LambdaTTF D s r3 r1) := fun u v => by
  rcases (lambda_diam_eq_D D s r3 r1 hD hs hr3).1 u v with ⟨d, _, w⟩
  exact ⟨d, w⟩

/-! ### Exact Vertex Connectivity `κ(Λ_D^{ttf}) = min(s_1, …, s_{D-3}, r3 + r1)` -/

/-- Exact minimum of `{s_0, …, s_{D-4}, r3 + r1}`. -/
def lambdaKappa (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat) : Nat :=
  (List.finRange (D - 3)).foldl (fun acc j => min acc (s j)) (r3 + r1)

private theorem foldl_min_le_init {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc a => min acc (f a)) init ≤ init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    ∀ a ∈ l, l.foldl (fun acc x => min acc (f x)) init ≤ f a := by
  induction l generalizing init with
  | nil => intro _ h; cases h
  | cons b t ih =>
    intro a ha; simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact Nat.le_trans (foldl_min_le_init t f _) (Nat.min_le_right _ _)
    · exact ih (min init (f b)) a ht

private theorem foldl_min_eq_some {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => min acc (f x)) init = init ∨
    ∃ a ∈ l, l.foldl (fun acc x => min acc (f x)) init = f a := by
  induction l generalizing init with
  | nil => left; rfl
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases ih (min init (f b)) with heq | ⟨a, ha, heq⟩
    · by_cases h : init ≤ f b
      · left; rw [heq, Nat.min_eq_left h]
      · right; refine ⟨b, List.mem_cons_self .., ?_⟩; rw [heq, Nat.min_eq_right (by omega)]
    · right; exact ⟨a, List.mem_cons_of_mem b ha, heq⟩

theorem lambdaKappa_le_mid (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat) :
    lambdaKappa D s r3 r1 ≤ r3 + r1 :=
  foldl_min_le_init _ _ _

theorem lambdaKappa_le_up (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat) (j : Fin (D - 3)) :
    lambdaKappa D s r3 r1 ≤ s j :=
  foldl_min_le_mem _ _ _ j (List.mem_finRange j)

/-- Pigeonhole on pairwise-disjoint lists: if `S.length < n`, some index `i : Fin n` has `f i ∉ S`. -/
private theorem exists_not_mem_of_lt {α : Type} [DecidableEq α] {n : Nat} (f : Fin n → α)
    (hinj : ∀ i j, f i = f j → i = j) (S : List α) (hS : S.length < n) :
    ∃ i : Fin n, f i ∉ S := by
  apply Classical.byContradiction; intro hall
  have hsub : ∀ x ∈ (List.finRange n).map f, x ∈ S := fun x hx => by
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact Classical.byContradiction fun hni => hall ⟨i, hni⟩
  have hnd : ((List.finRange n).map f).Nodup := nodup_map_inj hinj (List.nodup_finRange n)
  have hlen := length_le_of_nodup_sub hnd hsub
  simp only [List.length_map, List.length_finRange] at hlen; omega
where
  length_le_of_nodup_sub {β : Type} [DecidableEq β] :
      ∀ {l₁ l₂ : List β}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁; induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro l₂ hnd hsub
      rw [List.nodup_cons] at hnd
      have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
      have hpos : 1 ≤ l₂.length := by cases l₂ with | nil => cases ha | cons _ _ => simp
      have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx => by
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
      have hlen_t := ih hnd.2 hsub'
      have hlen_er := List.length_erase_of_mem ha
      simp only [List.length_cons]; omega

/-- Pigeonhole for `n` pairwise-disjoint nonempty buckets `{b_i, m_i}` against a list `S` of length `< n`:
    some bucket `i : Fin n` avoids `S` completely. -/
private theorem exists_bucket_disjoint {α : Type} [DecidableEq α] {n : Nat}
    (P : Fin n → α → Prop) [∀ i x, Decidable (P i x)]
    (hdisj : ∀ i j x, P i x → P j x → i = j)
    (S : List α) (hS : S.length < n) :
    ∃ i : Fin n, ∀ x, P i x → x ∉ S := by
  -- Every element `x ∈ S` hits at most one bucket `i`.
  have hcount : ∀ (L : List α),
      total (List.finRange n) (fun i => if ∃ x ∈ L, P i x then 1 else 0) ≤ L.length := by
    intro L; induction L with
    | nil =>
      have : total (List.finRange n) (fun _ : Fin n => 0) = 0 := total_zero_of_all_zero (fun _ _ => rfl)
      simpa using this
    | cons a t ih =>
      have hstep : ∀ i : Fin n,
          (if ∃ x ∈ a :: t, P i x then 1 else 0) ≤
          (if ∃ x ∈ t, P i x then 1 else 0) + (if P i a then 1 else 0) := fun i => by
        by_cases h1 : ∃ x ∈ t, P i x
        · simp [h1]
        · by_cases h2 : P i a
          · simp [h1, h2]
          · have h3 : ¬ ∃ x ∈ a :: t, P i x := by
              rintro ⟨x, hx, hpx⟩
              rcases List.mem_cons.mp hx with rfl | hxt
              · exact h2 hpx
              · exact h1 ⟨x, hxt, hpx⟩
            simp [h1, h2]
      have hsum1 := total_le_on (List.finRange n) (fun i => if ∃ x ∈ a :: t, P i x then 1 else 0)
        (fun i => (if ∃ x ∈ t, P i x then 1 else 0) + (if P i a then 1 else 0)) (fun i _ => hstep i)
      rw [total_add] at hsum1
      have ha1 : total (List.finRange n) (fun i => if P i a then 1 else 0) ≤ 1 := by
        by_cases hex : ∃ i₀ : Fin n, P i₀ a
        · rcases hex with ⟨i₀, hi₀⟩
          have hcongr : total (List.finRange n) (fun i => if P i a then 1 else 0) =
              total (List.finRange n) (fun i => if i = i₀ then 1 else 0) := by
            apply total_congr; intro i _
            by_cases h : i = i₀
            · subst h; simp [hi₀]
            · have hnp : ¬ P i a := fun hp => h (hdisj i i₀ a hp hi₀)
              simp [h, hnp]
          rw [hcongr, total_ite_eq (List.nodup_finRange n) (List.mem_finRange i₀) 1]; exact Nat.le_refl 1
        · have hz : total (List.finRange n) (fun i => if P i a then 1 else 0) = 0 :=
            total_zero_of_all_zero (fun i _ => by
              have hnp : ¬ P i a := fun hp => hex ⟨i, hp⟩
              simp [hnp])
          omega
      simp only [List.length_cons]; omega
  apply Classical.byContradiction; intro hall
  have hfull : total (List.finRange n) (fun i => if ∃ x ∈ S, P i x then 1 else 0) = n := by
    have hcongr : total (List.finRange n) (fun i => if ∃ x ∈ S, P i x then 1 else 0) =
        total (List.finRange n) (fun _ => 1) := by
      apply total_congr; intro i _
      have hex : ∃ x ∈ S, P i x := by
        apply Classical.byContradiction; intro hno
        exact hall ⟨i, fun x hpx hxS => hno ⟨x, hxS, hpx⟩⟩
      simp [hex]
    rw [hcongr, total_const_list, List.length_finRange]; omega
  have hc := hcount S; omega

/-- Every walk from layer `0` to layer `D` hits every intermediate layer `ℓ ∈ {1, …, D - 2}`. -/
private theorem walkAvoid_hits_layer {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} (hD : 4 ≤ D)
    {S : List (LambdaVert D s r3 r1)} {u v : LambdaVert D s r3 r1}
    (w : WalkAvoid (LambdaTTF D s r3 r1) S u v) :
    ∀ ℓ : Nat, lambdaLayer u ≤ ℓ → ℓ ≤ lambdaLayer v →
      ∃ z : LambdaVert D s r3 r1, z ∉ S ∧ lambdaLayer z = ℓ := by
  induction w with
  | @refl a ha =>
    intro ℓ h1 h2; exact ⟨a, ha, by omega⟩
  | @step a b c ha hadj hbc ih =>
    intro ℓ h1 h2
    by_cases hEq : lambdaLayer a = ℓ
    · exact ⟨a, ha, hEq⟩
    · have hstep := (lambdaLayer_adj_diff hD hadj).1
      exact ih ℓ (by omega) h2

/-- Exact vertex connectivity `κ(Λ_D^{ttf}) = min(s_1, …, s_{D-3}, r3 + r1)`. -/
theorem lambda_kappa_eq_min (D : Nat) (s : Fin (D - 3) → Nat) (r3 r1 : Nat)
    (hD : 4 ≤ D) (_hs : ∀ j, 2 ≤ s j) (hr3 : 1 ≤ r3) (hs2 : 2 ≤ r3 + r1) :
    IsKConnected (LambdaTTF D s r3 r1) (lambdaKappa D s r3 r1) ∧
    ¬ IsKConnected (LambdaTTF D s r3 r1) (lambdaKappa D s r3 r1 + 1) := by
  let K := lambdaKappa D s r3 r1
  have hK_mid : K ≤ r3 + r1 := lambdaKappa_le_mid D s r3 r1
  have hK_up : ∀ j, K ≤ s j := lambdaKappa_le_up D s r3 r1
  constructor
  · -- Lower bound: `IsKConnected G K`
    refine ⟨?_, ?_⟩
    · rw [lambda_order]; omega
    · intro S hSlen
      -- Surviving vertex `u_j ∈ L_{j+1} \ S` for each upper layer `j : Fin (D - 3)`.
      have hsurv_up : ∀ j : Fin (D - 3), ∃ k : Fin (s j), LambdaVert.up j k ∉ S := fun j =>
        exists_not_mem_of_lt (LambdaVert.up j) (fun _ _ h => by injection h) S (Nat.lt_of_lt_of_le hSlen (hK_up j))
      -- Surviving bucket `i* : Fin (r3 + r1)` with BOTH `mid i* ∉ S` and `groupMember i* ∉ S`!
      let inBucket : Fin (r3 + r1) → LambdaVert D s r3 r1 → Prop := fun i x =>
        x = .mid i ∨ x = groupMember i
      haveI : ∀ i x, Decidable (inBucket i x) := fun i x => inferInstanceAs (Decidable (_ ∨ _))
      have hbuck_disj : ∀ i j x, inBucket i x → inBucket j x → i = j := by
        intro i j x hi hj
        rcases hi with rfl | rfl <;> rcases hj with h2 | h2
        · injection h2
        · unfold groupMember at h2; split at h2 <;> cases h2
        · unfold groupMember at h2; split at h2 <;> cases h2
        · unfold groupMember at h2
          by_cases h1 : i.val < r3 <;> by_cases h2' : j.val < r3 <;>
            simp only [h1, h2', ↓reduceDIte] at h2
          · injection h2 with hi' _; have := congrArg Fin.val hi'; dsimp only at this; exact Fin.ext this
          · cases h2
          · cases h2
          · injection h2 with hi'; have := congrArg Fin.val hi'; dsimp only at this; exact Fin.ext (by omega)
      rcases exists_bucket_disjoint inBucket hbuck_disj S (Nat.lt_of_lt_of_le hSlen hK_mid) with ⟨iStar, hiStar⟩
      have hmidStar : LambdaVert.mid iStar ∉ S := hiStar (.mid iStar) (Or.inl rfl)
      have hbotStar : groupMember iStar ∉ S := hiStar (groupMember iStar) (Or.inr rfl)
      -- Connect every surviving vertex `w ∉ S` to the anchor `mid iStar` inside `G - S`!
      have hchain_up : ∀ (d : Nat) (j : Fin (D - 3)) (k : Fin (s j)),
          j.val + d = D - 3 → LambdaVert.up j k ∉ S →
          WalkAvoid (LambdaTTF D s r3 r1) S (.up j k) (.mid iStar) := by
        intro d; induction d with
        | zero => intro j _ hj; omega
        | succ d ih =>
          intro j k hj hjkS
          cases d with
          | zero =>
            exact .step hjkS (by simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega) (.refl hmidStar)
          | succ d' =>
            have jnext : j.val + 1 < D - 3 := by omega
            rcases hsurv_up ⟨j.val + 1, jnext⟩ with ⟨kn, hknS⟩
            exact .step hjkS (by simp [LambdaTTF, lambdaAdjBool])
              (ih ⟨j.val + 1, jnext⟩ kn (by dsimp only; omega) hknS)
      have hto_anchor : ∀ w : LambdaVert D s r3 r1, w ∉ S →
          WalkAvoid (LambdaTTF D s r3 r1) S w (.mid iStar) := by
        intro w hwS
        cases w with
        | v0 =>
          have h0 : 0 < D - 3 := by omega
          rcases hsurv_up ⟨0, h0⟩ with ⟨k0, hk0S⟩
          exact .step hwS (by simp [LambdaTTF, lambdaAdjBool]) (hchain_up (D - 3) ⟨0, h0⟩ k0 (by dsimp only; omega) hk0S)
        | up j k => exact hchain_up (D - 3 - j.val) j k (by omega) hwS
        | mid i =>
          by_cases h : i = iStar
          · subst h; exact .refl hwS
          · exact .step hwS (by simp [LambdaTTF, lambdaAdjBool, h]) (.refl hmidStar)
        | bot3 i t =>
          by_cases h : i.val = iStar.val
          · exact .step hwS (by simp [LambdaTTF, lambdaAdjBool, h]) (.refl hmidStar)
          · have hadj1 : (LambdaTTF D s r3 r1).adj (.bot3 i t) (groupMember iStar) := by
              unfold groupMember LambdaTTF; dsimp only
              by_cases hs' : iStar.val < r3
              · simp only [hs', ↓reduceDIte, lambdaAdjBool, decide_eq_true_eq]
                intro heq; exact h (by have := congrArg Fin.val heq; dsimp only at this; exact this)
              · simp [hs', lambdaAdjBool]
            exact .step hwS hadj1 (.step hbotStar ((groupMember_adj_mid iStar iStar).mpr rfl) (.refl hmidStar))
        | bot1 i =>
          by_cases h : r3 + i.val = iStar.val
          · exact .step hwS (by simp [LambdaTTF, lambdaAdjBool, h]) (.refl hmidStar)
          · have hadj1 : (LambdaTTF D s r3 r1).adj (.bot1 i) (groupMember iStar) := by
              unfold groupMember LambdaTTF; dsimp only
              by_cases hs' : iStar.val < r3
              · simp [hs', lambdaAdjBool]
              · simp only [hs', ↓reduceDIte, lambdaAdjBool, decide_eq_true_eq]
                intro heq; apply h; have := congrArg Fin.val heq; dsimp only at this; omega
            exact .step hwS hadj1 (.step hbotStar ((groupMember_adj_mid iStar iStar).mpr rfl) (.refl hmidStar))
        | vx =>
          have hadj1 : (LambdaTTF D s r3 r1).adj .vx (groupMember iStar) := by
            unfold groupMember LambdaTTF; dsimp only; split <;> simp [lambdaAdjBool]
          exact .step hwS hadj1 (.step hbotStar ((groupMember_adj_mid iStar iStar).mpr rfl) (.refl hmidStar))
      intro u v huS hvS
      exact walkAvoid_trans (hto_anchor u huS) (walkAvoid_symm (hto_anchor v hvS))
  · -- Upper bound: `¬ IsKConnected G (K + 1)` by deleting a minimum-size layer!
    intro hconnK1
    rcases foldl_min_eq_some (List.finRange (D - 3)) s (r3 + r1) with hKeq | ⟨jMin, _, hKeq⟩
    · -- `K = r3 + r1`: delete `L_{D-2}`!
      let cut : List (LambdaVert D s r3 r1) := (List.finRange (r3 + r1)).map .mid
      have hlen : cut.length < K + 1 := by
        simp only [cut, List.length_map, List.length_finRange]; change r3 + r1 < lambdaKappa D s r3 r1 + 1
        unfold lambdaKappa; omega
      have hv0 : LambdaVert.v0 ∉ cut := by
        intro hm; rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
      have hvx : LambdaVert.vx ∉ cut := by
        intro hm; rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
      have hw := hconnK1.2 cut hlen .v0 .vx hv0 hvx
      rcases walkAvoid_hits_layer hD hw (D - 2) (by simp [lambdaLayer]) (by simp [lambdaLayer]) with ⟨z, hzCut, hzL⟩
      cases z with
      | mid i => exact hzCut (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      | v0 | up _ _ | bot3 _ _ | bot1 _ | vx => simp [lambdaLayer] at hzL; omega
    · -- `K = s jMin`: delete `L_{jMin + 1}`!
      let cut : List (LambdaVert D s r3 r1) := (List.finRange (s jMin)).map (.up jMin)
      have hlen : cut.length < K + 1 := by
        simp only [cut, List.length_map, List.length_finRange]; change s jMin < lambdaKappa D s r3 r1 + 1
        unfold lambdaKappa; omega
      have hv0 : LambdaVert.v0 ∉ cut := by
        intro hm; rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
      have hvx : LambdaVert.vx ∉ cut := by
        intro hm; rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
      have hw := hconnK1.2 cut hlen .v0 .vx hv0 hvx
      rcases walkAvoid_hits_layer hD hw (jMin.val + 1) (by simp [lambdaLayer]) (by simp [lambdaLayer]; omega) with ⟨z, hzCut, hzL⟩
      cases z with
      | up j k =>
        simp [lambdaLayer] at hzL
        have hjeq : j = jMin := Fin.ext hzL
        subst hjeq
        exact hzCut (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      | v0 => simp [lambdaLayer] at hzL
      | mid _ | bot3 _ _ | bot1 _ | vx => simp [lambdaLayer] at hzL; omega

/-! ## 3. Complete-Bipartite Dispatch and Rooted Pebbling Upper Bounds -/

/-- General complete-bipartite pair-dispatch lemma:
    if `S` and `T` are disjoint duplicate-free vertex lists with every `u ∈ S` adjacent to every `v ∈ T`,
    and a target board `A` is supported on `T` with `total T A ≤ total S (fun u => B u / 2)`,
    then `restrictBoard S B` reaches a board `≥ A` (actually `A` itself!). -/
theorem reach_bipartite_dispatch {V : Type} [DecidableEq V] (G : Graph V)
    (S T : List V) (hS : S.Nodup) (hT : T.Nodup)
    (hdisj : ∀ u ∈ S, u ∉ T) (hcb : ∀ u ∈ S, ∀ v ∈ T, G.adj u v)
    (B A : Board V) (hAsupp : ∀ v, 0 < A v → v ∈ T)
    (hcap : total T A ≤ total S (fun u => B u / 2)) :
    ∃ E : Board V, Reach G (restrictBoard S B) E ∧ leBoard A E := by
  have haux : ∀ (m : Nat) (B A : Board V),
      (∀ v, 0 < A v → v ∈ T) → total T A = m → m ≤ total S (fun u => B u / 2) →
      ∃ E : Board V, Reach G (restrictBoard S B) E ∧ leBoard A E := by
    intro m; induction m with
    | zero =>
      intro B A hAsupp hAm _
      refine ⟨restrictBoard S B, .refl _, fun v => ?_⟩
      by_cases hv : 0 < A v
      · have hle := le_total_mem T A (hAsupp v hv); omega
      · omega
    | succ m ih =>
      intro B A hAsupp hAm hcap
      -- Pick `v₀ ∈ T` with `A v₀ ≥ 1` and `u₀ ∈ S` with `B u₀ ≥ 2`.
      have hexV : ∃ v₀ ∈ T, 1 ≤ A v₀ := by
        apply Classical.byContradiction; intro hno
        have hz : total T A = 0 := total_zero_of_all_zero (fun v hv => by
          by_cases h1 : 1 ≤ A v; exact absurd ⟨v, hv, h1⟩ hno; omega)
        omega
      have hexU : ∃ u₀ ∈ S, 2 ≤ B u₀ := by
        apply Classical.byContradiction; intro hno
        have hz : total S (fun u => B u / 2) = 0 := total_zero_of_all_zero (fun u hu => by
          by_cases h2 : 2 ≤ B u; exact absurd ⟨u, hu, h2⟩ hno; omega)
        omega
      rcases hexV with ⟨v₀, hv₀T, hAv₀⟩
      rcases hexU with ⟨u₀, hu₀S, hBu₀⟩
      have huv_ne : u₀ ≠ v₀ := fun h => hdisj u₀ hu₀S (h ▸ hv₀T)
      -- Split off `single u₀ 2` from `restrictBoard S B` and `single v₀ 1` from `A`.
      let B' : Board V := fun x => if x = u₀ then B u₀ - 2 else B x
      let A' : Board V := fun x => if x = v₀ then A v₀ - 1 else A x
      have hA'supp : ∀ v, 0 < A' v → v ∈ T := fun v hv => by
        dsimp only [A'] at hv; split at hv
        · rename_i heq; exact heq ▸ hv₀T
        · exact hAsupp v hv
      have hA'tot : total T A' = m := by
        have hdecomp : total T A = total T A' + total T (fun x => if x = v₀ then 1 else 0) := by
          rw [← total_add]; apply total_congr; intro x _
          dsimp only [A']; by_cases h : x = v₀ <;> simp [h]; omega
        rw [total_ite_eq hT hv₀T 1] at hdecomp; omega
      have hB'cap : m ≤ total S (fun u => B' u / 2) := by
        have hdecomp : total S (fun u => B u / 2) =
            total S (fun u => B' u / 2) + total S (fun u => if u = u₀ then 1 else 0) := by
          rw [← total_add]; apply total_congr; intro u _
          dsimp only [B']; by_cases h : u = u₀ <;> simp [h]; omega
        rw [total_ite_eq hS hu₀S 1] at hdecomp; omega
      rcases ih B' A' hA'supp hA'tot hB'cap with ⟨E', hr', hA'E'⟩
      have hsplit : leBoard (addBoard (restrictBoard S B') (single u₀ 2)) (restrictBoard S B) := fun x => by
        unfold addBoard restrictBoard single; dsimp only [B']
        by_cases h : x = u₀
        · subst h; simp only [hu₀S, ↓reduceIte]; omega
        · simp only [h, ↓reduceIte, Nat.add_zero]; split <;> omega
      have hr1 := reach_add_right G (single u₀ 2) hr'
      have hr2 := reach_add_left G E' (reach_edge_push G (hcb u₀ hu₀S v₀ hv₀T) 1)
      rcases reach_mono G hsplit (reach_trans hr1 hr2) with ⟨E, hrE, hE⟩
      refine ⟨E, hrE, fun x => ?_⟩
      have h1 := hE x; have h2 := hA'E' x
      unfold addBoard single at h1; dsimp only [A'] at h2
      by_cases h : x = v₀ <;> simp only [h, ↓reduceIte] at h1 h2 ⊢ <;> omega
  exact haux (total T A) B A hAsupp rfl hcap

/-- Construct an arriving board `A` supported on `L` (nonempty, nodup) that turns `B|_L` into
    `d` new pairs (`total L (fun x => (B x + A x)/2) ≥ total L (fun x => B x / 2) + d`) using
    exact mass `d + (d - o)` where `o = total L (fun x => B x % 2)`. -/
private theorem exists_pair_booster {V : Type} [DecidableEq V]
    (L : List V) (hL : L.Nodup) (hne : L ≠ []) (B : Board V) (d : Nat) :
    ∃ A : Board V,
      (∀ v, 0 < A v → v ∈ L) ∧
      total L A = d + (d - total L (fun x => B x % 2)) ∧
      total L (fun x => B x / 2) + d ≤ total L (fun x => (B x + A x) / 2) := by
  -- Peel `q := min d o` distinct odd vertices of `L` (putting `1` on each), plus `2*(d - q)` on `L.head`.
  have hpeel : ∀ (l : List V), l.Nodup → ∀ (q : Nat), q ≤ total l (fun x => B x % 2) →
      ∃ A₁ : Board V,
        (∀ v, 0 < A₁ v → v ∈ l) ∧
        total l A₁ = q ∧
        total l (fun x => B x / 2) + q ≤ total l (fun x => (B x + A₁ x) / 2) := by
    intro l; induction l with
    | nil =>
      intro _ q hq; simp [total] at hq; subst hq
      exact ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), rfl, by simp [total]⟩
    | cons x t ih =>
      intro hnd q hq
      rw [List.nodup_cons] at hnd
      rw [total_cons] at hq
      by_cases hodd : B x % 2 = 1 ∧ 1 ≤ q
      · rcases ih hnd.2 (q - 1) (by omega) with ⟨A₁, hsupp, htot, hpair⟩
        let A₂ : Board V := fun v => if v = x then 1 else A₁ v
        have hA₂t : ∀ y ∈ t, A₂ y = A₁ y := fun y hy => by
          dsimp only [A₂]; have hne' : y ≠ x := fun h => hnd.1 (h ▸ hy); simp [hne']
        refine ⟨A₂, ?_, ?_, ?_⟩
        · intro v hv; dsimp only [A₂] at hv
          by_cases h : v = x
          · exact h ▸ List.mem_cons_self ..
          · simp only [h, ↓reduceIte] at hv; exact List.mem_cons_of_mem x (hsupp v hv)
        · rw [total_cons, total_congr (fun y hy => hA₂t y hy)]
          dsimp only [A₂]; simp only [↓reduceIte]; omega
        · rw [total_cons, total_cons]
          have hcon : total t (fun y => (B y + A₂ y) / 2) = total t (fun y => (B y + A₁ y) / 2) :=
            total_congr (fun y hy => by rw [hA₂t y hy])
          rw [hcon]; dsimp only [A₂]; simp only [↓reduceIte]; omega
      · have hq' : q ≤ total t (fun y => B y % 2) := by
          by_cases h1 : B x % 2 = 1
          · have : q = 0 := by omega
            omega
          · omega
        rcases ih hnd.2 q hq' with ⟨A₁, hsupp, htot, hpair⟩
        have hA₁x : A₁ x = 0 := by
          by_cases h : 0 < A₁ x; exact absurd (hsupp x h) hnd.1; omega
        refine ⟨A₁, fun v hv => List.mem_cons_of_mem x (hsupp v hv), ?_, ?_⟩
        · rw [total_cons, hA₁x]; omega
        · rw [total_cons, total_cons, hA₁x]; omega
  cases L with
  | nil => exact absurd rfl hne
  | cons x₀ t =>
    let o := total (x₀ :: t) (fun x => B x % 2)
    let q := min d o
    rcases hpeel (x₀ :: t) hL q (Nat.min_le_right d o) with ⟨A₁, hsupp1, htot1, hpair1⟩
    let A : Board V := fun v => A₁ v + (if v = x₀ then 2 * (d - q) else 0)
    refine ⟨A, ?_, ?_, ?_⟩
    · intro v hv; dsimp only [A] at hv
      by_cases h : v = x₀
      · exact h ▸ List.mem_cons_self ..
      · simp only [h, ↓reduceIte, Nat.add_zero] at hv; exact hsupp1 v hv
    · dsimp only [A]
      rw [total_add, total_ite_eq hL (List.mem_cons_self ..) (2 * (d - q)), htot1]
      dsimp only [q, o]; omega
    · rw [List.nodup_cons] at hL
      rw [total_cons, total_cons] at hpair1 ⊢
      have hcon : total t (fun y => (B y + A y) / 2) = total t (fun y => (B y + A₁ y) / 2) := by
        apply total_congr; intro y hy
        dsimp only [A]; have hne' : y ≠ x₀ := fun h => hL.1 (h ▸ hy); simp [hne']
      rw [hcon]; dsimp only [A]; simp only [↓reduceIte]; omega

/-! ### Upper-Layer Telescoping -/

/-- Upper layer `t` vertices (`t = 0` is `[v0]`; `1 ≤ t ≤ D - 3` is `L_t`). -/
def upperLayerVerts {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (t : Nat) (ht : t ≤ D - 3) : List (LambdaVert D s r3 r1) :=
  match t with
  | 0 => [.v0]
  | k + 1 => (List.finRange (s ⟨k, by omega⟩)).map (.up ⟨k, by omega⟩)

/-- Union of upper layers `L_0 ∪ … ∪ L_t`. -/
def upperLayersUpTo {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} :
    (t : Nat) → t ≤ D - 3 → List (LambdaVert D s r3 r1)
  | 0, _ => [.v0]
  | k + 1, hk => upperLayersUpTo k (by omega) ++ upperLayerVerts (k + 1) hk

private theorem upperLayerVerts_nodup {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (t : Nat) (ht : t ≤ D - 3) : (upperLayerVerts (D := D) (s := s) (r3 := r3) (r1 := r1) t ht).Nodup := by
  cases t with
  | zero => exact nodup_singleton _
  | succ k => exact nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange _)

private theorem mem_upperLayerVerts_layer {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    {t : Nat} {ht : t ≤ D - 3} {v : LambdaVert D s r3 r1}
    (hv : v ∈ upperLayerVerts t ht) : lambdaLayer v = t := by
  cases t with
  | zero => simp [upperLayerVerts] at hv; subst hv; rfl
  | succ k =>
    rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl

private theorem mem_upperLayersUpTo_layer {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    {v : LambdaVert D s r3 r1} :
    ∀ {t : Nat} {ht : t ≤ D - 3}, v ∈ upperLayersUpTo t ht → lambdaLayer v ≤ t := by
  intro t; induction t with
  | zero => intro _ hv; simp [upperLayersUpTo] at hv; subst hv; exact Nat.le_refl 0
  | succ k ih =>
    intro hk hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact Nat.le_trans (ih h1) (Nat.le_succ k)
    · rw [mem_upperLayerVerts_layer h2]; exact Nat.le_refl _

/-- Layer pair count `p_j`, odd count `o_j`, and mass `M_j` on `L_{j+1}`. -/
def upPairs {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) (j : Fin (D - 3)) : Nat :=
  total (List.finRange (s j)) (fun k => B (.up j k) / 2)

def upOdds {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) (j : Fin (D - 3)) : Nat :=
  total (List.finRange (s j)) (fun k => B (.up j k) % 2)

def upMass {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) (j : Fin (D - 3)) : Nat :=
  total (List.finRange (s j)) (fun k => B (.up j k))

theorem upMass_eq {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) (j : Fin (D - 3)) :
    upMass B j = 2 * upPairs B j + upOdds B j := by
  unfold upMass upPairs upOdds
  rw [← total_scale_left, ← total_add]
  exact total_congr (fun k _ => by omega)

theorem upOdds_le_s {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) (j : Fin (D - 3)) :
    upOdds B j ≤ s j := by
  unfold upOdds
  have h := total_le_on (List.finRange (s j)) (fun k => B (.up j k) % 2) (fun _ => 1) (fun _ _ => by omega)
  rw [total_const_list, List.length_finRange] at h; omega

/-- Recursive upper-layer demand `R_t` (`R_0 = 1`, `R_{k+1} = max (R_k - p_k) (2 R_k - M_k)`). -/
def upperReq {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) : (t : Nat) → t ≤ D - 3 → Nat
  | 0, _ => 1
  | k + 1, hk =>
    let rPrev := upperReq B k (by omega)
    let j : Fin (D - 3) := ⟨k, by omega⟩
    max (rPrev - upPairs B j) (2 * rPrev - upMass B j)

/-- Condition `(*)` on upper-layer widths: `∑_{j ∈ B} s_j ≥ 2^(|B| + 1) - 2` for every nonempty `B`. -/
def StarWidthCond (D : Nat) (s : Fin (D - 3) → Nat) : Prop :=
  ∀ mask : Fin (D - 3) → Bool,
    0 < total (List.finRange (D - 3)) (fun j => if mask j then 1 else 0) →
    2 ^ (total (List.finRange (D - 3)) (fun j => if mask j then 1 else 0) + 1) - 2 ≤
      total (List.finRange (D - 3)) (fun j => if mask j then s j else 0)

/-- **Operational Upper-Layer Delivery:**
    If `B` avoids `v_0`, then for every `t ≤ D - 3`, `1 ≤ R_t ≤ 2^t`, `p_j < R_j` for all `j < t`,
    and there exists an arriving board `A_t` supported on `L_t` of total mass `R_t` such that
    `restrictBoard (L_0 ∪ … ∪ L_t) B + A_t` delivers `1` to `v_0`. -/
theorem lemma_2_1_delivery {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (_hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j)
    (B : Board (LambdaVert D s r3 r1)) (havoid : ¬ Delivers (LambdaTTF D s r3 r1) B .v0 1) :
    ∀ (t : Nat) (ht : t ≤ D - 3),
      1 ≤ upperReq B t ht ∧ upperReq B t ht ≤ 2 ^ t ∧
      (∀ (k : Nat) (hk : k < t), upPairs B ⟨k, by omega⟩ < upperReq B k (by omega)) ∧
      ∃ A : Board (LambdaVert D s r3 r1),
        (∀ v, 0 < A v → v ∈ upperLayerVerts t ht) ∧
        total (upperLayerVerts t ht) A = upperReq B t ht ∧
        Delivers (LambdaTTF D s r3 r1) (addBoard (restrictBoard (upperLayersUpTo t ht) B) A) .v0 1 := by
  intro t; induction t with
  | zero =>
    intro ht
    refine ⟨Nat.le_refl 1, Nat.le_refl 1, fun _ hk => absurd hk (Nat.not_lt_zero _),
      single .v0 1, ?_, ?_, ?_⟩
    · intro v hv; unfold single at hv; split at hv
      · subst_vars; exact List.mem_cons_self ..
      · omega
    · simp [upperLayerVerts, total, single, upperReq]
    · refine ⟨addBoard (restrictBoard (upperLayersUpTo 0 ht) B) (single .v0 1), .refl _, ?_⟩
      simp [addBoard, single]
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hRk_pos, hRk_pow, hprev_lt, Ak, hAk_supp, hAk_tot, hAk_del⟩
    let j : Fin (D - 3) := ⟨k, by omega⟩
    let S := upperLayerVerts (D := D) (s := s) (r3 := r3) (r1 := r1) (k + 1) hk
    let T := upperLayerVerts (D := D) (s := s) (r3 := r3) (r1 := r1) k (by omega)
    have hST_disj : ∀ u ∈ S, u ∉ T := fun u huS huT => by
      have h1 := mem_upperLayerVerts_layer huS
      have h2 := mem_upperLayerVerts_layer huT; omega
    have hST_cb : ∀ u ∈ S, ∀ v ∈ T, (LambdaTTF D s r3 r1).adj u v := by
      intro u huS v hvT
      rcases List.mem_map.mp huS with ⟨ku, _, rfl⟩
      cases k with
      | zero =>
        simp only [T, upperLayerVerts, List.mem_singleton] at hvT; subst hvT
        simp [LambdaTTF, lambdaAdjBool]
      | succ k' =>
        rcases List.mem_map.mp hvT with ⟨kv, _, rfl⟩
        simp [LambdaTTF, lambdaAdjBool]
    have hS_pairs : ∀ C : Board (LambdaVert D s r3 r1),
        total S (fun u => C u / 2) = upPairs C j := fun C => by
      simp only [S, upperLayerVerts, total_map, upPairs, j]
    have hS_odds : total S (fun u => B u % 2) = upOdds B j := by
      simp only [S, upperLayerVerts, total_map, upOdds, j]
    -- First show `upPairs B j < upperReq B k _`, otherwise `B` itself reaches `v_0`!
    have hp_lt : upPairs B j < upperReq B k (by omega) := by
      apply Classical.byContradiction; intro hge
      have hcap : total T Ak ≤ total S (fun u => B u / 2) := by rw [hAk_tot, hS_pairs]; omega
      rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) S T
        (upperLayerVerts_nodup (k + 1) hk) (upperLayerVerts_nodup k (by omega))
        hST_disj hST_cb B Ak hAk_supp hcap with ⟨E1, hr1, hAkE1⟩
      have hdisj_up : ∀ v ∈ upperLayersUpTo (D := D) (s := s) (r3 := r3) (r1 := r1) k (by omega), v ∉ S :=
        fun v hv1 hv2 => by
          have h1 := mem_upperLayersUpTo_layer hv1
          have h2 := mem_upperLayerVerts_layer hv2; omega
      have hle_B : leBoard (addBoard (restrictBoard (upperLayersUpTo k (by omega)) B) (restrictBoard S B)) B := fun v => by
        unfold addBoard restrictBoard
        by_cases h1 : v ∈ upperLayersUpTo k (by omega)
        · have h2 : v ∉ S := hdisj_up v h1; simp [h1, h2]
        · by_cases h2 : v ∈ S <;> simp [h1, h2]
      rcases reach_mono (LambdaTTF D s r3 r1) hle_B (reach_add_left _ _ hr1) with ⟨E2, hr2, hE2⟩
      have hle_Ak : leBoard (addBoard (restrictBoard (upperLayersUpTo k (by omega)) B) Ak) E2 := fun v => by
        have := hE2 v; have := hAkE1 v; unfold addBoard at *; omega
      rcases delivers_mono (LambdaTTF D s r3 r1) hle_Ak hAk_del with ⟨Ef, hrf, hEf⟩
      exact havoid ⟨Ef, reach_trans hr2 hrf, hEf⟩
    -- Compute `d = R_k - p_j ≥ 1` and `R_{k+1} = d + (d - o_j)`.
    let d := upperReq B k (by omega) - upPairs B j
    have hRsucc_eq : upperReq B (k + 1) hk = d + (d - upOdds B j) := by
      change max (upperReq B k (by omega) - upPairs B j) (2 * upperReq B k (by omega) - upMass B j) = _
      have hm := upMass_eq B j; dsimp only [d]; rw [Nat.max_def]; split <;> omega
    have hS_ne : S ≠ [] := by
      have hlen : S.length = s j := by simp [S, upperLayerVerts, j]
      have hge := hs j; intro hnil; rw [hnil] at hlen; simp at hlen; omega
    rcases exists_pair_booster S (upperLayerVerts_nodup (k + 1) hk) hS_ne B d with
      ⟨A_new, hAn_supp, hAn_tot, hAn_pair⟩
    have hAn_tot' : total S A_new = upperReq B (k + 1) hk := by
      rw [hAn_tot, hS_odds, hRsucc_eq]
    refine ⟨by omega, ?_, ?_, A_new, hAn_supp, hAn_tot', ?_⟩
    · rw [hRsucc_eq, Nat.pow_succ]; omega
    · intro k' hk'
      by_cases heq : k' = k
      · subst heq; exact hp_lt
      · exact hprev_lt k' (by omega)
    · -- Dispatch `R_k` pairs from `restrictBoard S (B + A_new)` onto `T` to form `Ak`!
      have hcap : total T Ak ≤ total S (fun u => (addBoard B A_new) u / 2) := by
        rw [hAk_tot]; dsimp only [addBoard]
        have := hAn_pair; rw [hS_pairs] at this; dsimp only [d] at this; omega
      rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) S T
        (upperLayerVerts_nodup (k + 1) hk) (upperLayerVerts_nodup k (by omega))
        hST_disj hST_cb (addBoard B A_new) Ak hAk_supp hcap with ⟨E1, hr1, hAkE1⟩
      have hdisj_up : ∀ v ∈ upperLayersUpTo (D := D) (s := s) (r3 := r3) (r1 := r1) k (by omega), v ∉ S :=
        fun v hv1 hv2 => by
          have h1 := mem_upperLayersUpTo_layer hv1
          have h2 := mem_upperLayerVerts_layer hv2; omega
      have hle_comb : leBoard
          (addBoard (restrictBoard (upperLayersUpTo k (by omega)) B) (restrictBoard S (addBoard B A_new)))
          (addBoard (restrictBoard (upperLayersUpTo (k + 1) hk) B) A_new) := fun v => by
        unfold addBoard restrictBoard
        change (if v ∈ upperLayersUpTo k (by omega) then B v else 0) +
               (if v ∈ upperLayerVerts (k + 1) hk then B v + A_new v else 0) ≤
               (if v ∈ upperLayersUpTo k (by omega) ++ upperLayerVerts (k + 1) hk then B v else 0) + A_new v
        by_cases h1 : v ∈ upperLayersUpTo k (by omega)
        · have h2 : v ∉ upperLayerVerts (k + 1) hk := hdisj_up v h1
          have hmem : v ∈ upperLayersUpTo k (by omega) ++ upperLayerVerts (k + 1) hk :=
            List.mem_append.mpr (Or.inl h1)
          simp only [h1, h2, hmem, ↓reduceIte, Nat.add_zero]; omega
        · by_cases h2 : v ∈ upperLayerVerts (k + 1) hk
          · have hmem : v ∈ upperLayersUpTo k (by omega) ++ upperLayerVerts (k + 1) hk :=
              List.mem_append.mpr (Or.inr h2)
            simp only [h1, h2, hmem, ↓reduceIte, Nat.zero_add]; omega
          · have hnm : v ∉ upperLayersUpTo k (by omega) ++ upperLayerVerts (k + 1) hk := fun h =>
              (List.mem_append.mp h).elim h1 h2
            simp only [h1, h2, hnm, ↓reduceIte, Nat.add_zero]; omega
      rcases reach_mono (LambdaTTF D s r3 r1) hle_comb (reach_add_left _ _ hr1) with ⟨E2, hr2, hE2⟩
      have hle_Ak : leBoard (addBoard (restrictBoard (upperLayersUpTo k (by omega)) B) Ak) E2 := fun v => by
        have := hE2 v; have := hAkE1 v; unfold addBoard at *; omega
      rcases delivers_mono (LambdaTTF D s r3 r1) hle_Ak hAk_del with ⟨Ef, hrf, hEf⟩
      exact ⟨Ef, reach_trans hr2 hrf, hEf⟩

/-- **Telescoping Inequality:**
    Under `StarWidthCond D s`, if `B` avoids `v_0` then
    `∑_{j=0}^{D-4} M_j + 2 R_{D-3} ≤ 2 + ∑_{j=0}^{D-4} s_j`. -/
theorem lemma_2_1_telescoping {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (hstar : StarWidthCond D s)
    (B : Board (LambdaVert D s r3 r1))
    (hp_lt : ∀ (k : Nat) (hk : k < D - 3), upPairs B ⟨k, hk⟩ < upperReq B k (by omega)) :
    total (List.finRange (D - 3)) (upMass B) + 2 * upperReq B (D - 3) (Nat.le_refl _) ≤
      2 + sumUp D s := by
  let isB : Fin (D - 3) → Bool := fun j =>
    decide (upOdds B j < upperReq B j.val (by omega) - upPairs B j)
  -- Prefix induction on `t ≤ D - 3`!
  have hprefix : ∀ (t : Nat) (ht : t ≤ D - 3),
      let pref := (List.finRange t).map (fun x : Fin t => (⟨x.val, by omega⟩ : Fin (D - 3)))
      let b := total pref (fun j => if isB j then 1 else 0)
      upperReq B t ht ≤ 2 ^ b ∧
      total pref (upMass B) + 2 * upperReq B t ht + total pref (fun j => if isB j then s j else 0) ≤
        2 + total pref s + (2 ^ (b + 1) - 2) := by
    intro t; induction t with
    | zero =>
      intro ht; simp [upperReq]
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨ihR, ihSum⟩
      let j : Fin (D - 3) := ⟨k, by omega⟩
      have hsplit_pref :
          (List.finRange (k + 1)).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin (D - 3))) =
          (List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3))) ++ [j] := by
        rw [List.finRange_succ_last, List.map_append, List.map_map]; rfl
      have htot_step : ∀ f : Fin (D - 3) → Nat,
          total ((List.finRange (k + 1)).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin (D - 3)))) f =
          total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) f + f j := fun f => by
        rw [hsplit_pref, total_append, total_cons, total_nil, Nat.add_zero]
      dsimp only at ihR ihSum ⊢
      rw [htot_step (fun j => if isB j then 1 else 0),
          htot_step (upMass B), htot_step (fun j => if isB j then s j else 0), htot_step s]
      have hM := upMass_eq B j
      have ho := upOdds_le_s B j
      have hp := hp_lt k (by omega)
      have hRk_eq : upperReq B (k + 1) hk = max (upperReq B k (by omega) - upPairs B j) (2 * upperReq B k (by omega) - upMass B j) := rfl
      by_cases hBj : isB j = true
      · have hgt : upOdds B j < upperReq B k (by omega) - upPairs B j := by
          simpa [isB, j] using hBj
        simp only [hBj, ↓reduceIte]
        have hRval : upperReq B (k + 1) hk = 2 * upperReq B k (by omega) - upMass B j := by
          rw [hRk_eq]; omega
        have hpow1 : 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1) =
            2 * 2 ^ total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) := by
          rw [Nat.pow_succ]; omega
        have hpow2 : 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1 + 1) =
            2 * 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1) := by
          rw [Nat.pow_succ]; omega
        have hpow_ge : 2 ≤ 2 ^ (total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) + 1) := by
          have : 1 ≤ 2 ^ total ((List.finRange k).map (fun x : Fin k => (⟨x.val, by omega⟩ : Fin (D - 3)))) (fun j => if isB j then 1 else 0) :=
            Nat.one_le_pow _ _ (by omega)
          omega
        constructor <;> omega
      · have hle : upperReq B k (by omega) - upPairs B j ≤ upOdds B j := by
          have : ¬ (upOdds B j < upperReq B k (by omega) - upPairs B j) := by simpa [isB, j] using hBj
          omega
        have hfalse : isB j = false := by cases hc : isB j; rfl; exact absurd hc hBj
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hp' : upPairs B j < upperReq B k (by omega) := hp
        have hRval : upperReq B (k + 1) hk = upperReq B k (by omega) - upPairs B j := by
          change max (upperReq B k (by omega) - upPairs B j) (2 * upperReq B k (by omega) - upMass B j) = _
          rw [Nat.max_def]; split <;> omega
        rw [hRval]
        constructor <;> omega
  have hfull := (hprefix (D - 3) (Nat.le_refl _)).2
  have hmap_id : (List.finRange (D - 3)).map (fun x : Fin (D - 3) => (⟨x.val, x.isLt⟩ : Fin (D - 3))) =
      List.finRange (D - 3) := by
    have : (fun x : Fin (D - 3) => (⟨x.val, x.isLt⟩ : Fin (D - 3))) = id := by funext x; rfl
    rw [this, List.map_id]
  rw [hmap_id] at hfull
  unfold sumUp
  by_cases hb0 : total (List.finRange (D - 3)) (fun j => if isB j then 1 else 0) = 0
  · rw [hb0] at hfull; simp only [Nat.zero_add, Nat.pow_one, Nat.sub_self, Nat.add_zero] at hfull; omega
  · have hst := hstar isB (by omega); omega

/-! ### Analytic Bottom Lemma -/

def groupNeed (o2 o3 : Nat) : Nat :=
  (2 - o2) + ((2 - o2) - o3)

/-- **Paired size-3 and size-1 groups:** `2 min(w_i, w_{i'}) ≤ 2 + E_{i,i'}`. -/
theorem lemma_2_2_paired (o2a o3a o2b o3b : Nat)
    (ha2 : o2a ≤ 1) (ha3 : o3a ≤ 3) (hb2 : o2b ≤ 1) (hb3 : o3b ≤ 1) :
    2 * min (groupNeed o2a o3a) (groupNeed o2b o3b) ≤
      2 + (6 - (o2a + o3a + o2b + o3b)) := by
  unfold groupNeed; omega

/-- **Unpaired size-3 group:** `2 w_i ≤ 4 + E_i^{(3)}`. -/
theorem lemma_2_2_unpaired (o2 o3 : Nat) (h2 : o2 ≤ 1) (h3 : o3 ≤ 3) :
    2 * groupNeed o2 o3 ≤ 4 + (4 - (o2 + o3)) := by
  unfold groupNeed; omega

/-! ### Bottom-Half Group Definitions & Activation Lemma -/

/-- Vertex list of group `C_i ⊆ L_{D-1}` (`i : Fin (r3 + r1)`). -/
def groupVerts {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) : List (LambdaVert D s r3 r1) :=
  if h : i.val < r3 then (List.finRange 3).map (.bot3 ⟨i.val, h⟩)
  else [.bot1 ⟨i.val - r3, by omega⟩]

private theorem groupVerts_nodup {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) : (groupVerts (D := D) (s := s) (r3 := r3) (r1 := r1) i).Nodup := by
  unfold groupVerts; split
  · exact nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange 3)
  · exact nodup_singleton _

private theorem groupVerts_ne_nil {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) : groupVerts (D := D) (s := s) (r3 := r3) (r1 := r1) i ≠ [] := by
  unfold groupVerts; split
  · intro h; have := congrArg List.length h; simp at this
  · simp

private theorem groupVerts_adj_mid {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) {v : LambdaVert D s r3 r1} (hv : v ∈ groupVerts i) :
    (LambdaTTF D s r3 r1).adj v (.mid i) := by
  unfold groupVerts at hv; split at hv
  · rcases List.mem_map.mp hv with ⟨t, _, rfl⟩
    simp [LambdaTTF, lambdaAdjBool]
  · simp only [List.mem_singleton] at hv; subst hv
    simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega

private theorem groupVerts_adj_disj {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    {i j : Fin (r3 + r1)} (hne : i ≠ j) {u v : LambdaVert D s r3 r1}
    (hu : u ∈ groupVerts i) (hv : v ∈ groupVerts j) :
    (LambdaTTF D s r3 r1).adj u v := by
  unfold groupVerts at hu hv
  split at hu <;> split at hv
  · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
    simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; exact hne (Fin.ext this)
  · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
    simp only [List.mem_singleton] at hv; subst hv
    simp [LambdaTTF, lambdaAdjBool]
  · simp only [List.mem_singleton] at hu; subst hu
    rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
    simp [LambdaTTF, lambdaAdjBool]
  · simp only [List.mem_singleton] at hu hv; subst hu; subst hv
    simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
    intro heq; have := congrArg Fin.val heq; dsimp only at this; exact hne (Fin.ext (by omega))

private theorem groupVerts_disj {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    {i j : Fin (r3 + r1)} (hne : i ≠ j) {v : LambdaVert D s r3 r1}
    (hi : v ∈ groupVerts i) (hj : v ∈ groupVerts j) : False :=
  (LambdaTTF D s r3 r1).irrefl v (groupVerts_adj_disj hne hi hj)

private theorem vx_adj_groupVerts {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (i : Fin (r3 + r1)) {v : LambdaVert D s r3 r1} (hv : v ∈ groupVerts i) :
    (LambdaTTF D s r3 r1).adj .vx v := by
  unfold groupVerts at hv; split at hv
  · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp [LambdaTTF, lambdaAdjBool]
  · simp only [List.mem_singleton] at hv; subst hv; simp [LambdaTTF, lambdaAdjBool]

def grpPairs {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) (i : Fin (r3 + r1)) : Nat :=
  total (groupVerts i) (fun v => B v / 2)

def grpOdds {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) (i : Fin (r3 + r1)) : Nat :=
  total (groupVerts i) (fun v => B v % 2)

def midPairs {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) : Nat :=
  total (List.finRange (r3 + r1)) (fun i => B (.mid i) / 2)

def botPool {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) : Nat :=
  B .vx / 2 + total (List.finRange (r3 + r1)) (grpPairs B)

/-- Exact sum of `f` across `L_{D-1}` equals sum over all groups `i : Fin (r3 + r1)`. -/
theorem total_bot_eq_sum_groups {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (f : LambdaVert D s r3 r1 → Nat) :
    total (List.finRange r3) (fun i => total (List.finRange 3) (fun t => f (.bot3 i t))) +
    total (List.finRange r1) (fun i => f (.bot1 i)) =
    total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) f) := by
  rw [total_finRange_add r3 r1 (fun i => total (groupVerts i) f)]
  congr 1
  · apply total_congr; intro i _
    unfold groupVerts; simp only [i.isLt, ↓reduceDIte, total_map]
  · apply total_congr; intro i _
    unfold groupVerts
    have hge : ¬ (r3 + i.val < r3) := by omega
    simp only [hge, ↓reduceDIte, total_cons, total_nil, Nat.add_zero]
    have hsub : r3 + i.val - r3 = i.val := by omega
    simp [hsub]

/-- Split `k` pairs off a list `L` on board `B`, leaving a remainder board `B_rem ≤ B` with
    `total L (B_rem / 2) = total L (B / 2) - k` and a reserved board `B_res` (`B_res + B_rem ≤ B`)
    with `total L (B_res / 2) = k`. -/
private theorem split_k_pairs_list {V : Type} [DecidableEq V]
    (L : List V) (hL : L.Nodup) (B : Board V) :
    ∀ k : Nat, k ≤ total L (fun x => B x / 2) →
      ∃ B1 B2 : Board V,
        (∀ x, B1 x + B2 x ≤ B x) ∧
        (∀ x, 0 < B1 x → x ∈ L) ∧ (∀ x, 0 < B2 x → x ∈ L) ∧
        total L (fun x => B1 x / 2) = k ∧
        total L (fun x => B2 x / 2) = total L (fun x => B x / 2) - k := by
  induction L with
  | nil =>
    intro k hk; simp [total] at hk; subst hk
    exact ⟨fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), rfl, rfl⟩
  | cons a t ih =>
    intro k hk
    rw [List.nodup_cons] at hL; rw [total_cons] at hk
    let take := min k (B a / 2)
    rcases ih hL.2 (k - take) (by omega) with ⟨B1t, B2t, hle, hs1, hs2, ht1, ht2⟩
    let B1 : Board V := fun x => if x = a then 2 * take else B1t x
    let B2 : Board V := fun x => if x = a then B a - 2 * take else B2t x
    have hB1t : ∀ y ∈ t, B1 y = B1t y := fun y hy => by
      dsimp only [B1]; have hne : y ≠ a := fun h => hL.1 (h ▸ hy); simp [hne]
    have hB2t : ∀ y ∈ t, B2 y = B2t y := fun y hy => by
      dsimp only [B2]; have hne : y ≠ a := fun h => hL.1 (h ▸ hy); simp [hne]
    refine ⟨B1, B2, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; dsimp only [B1, B2]; by_cases h : x = a
      · subst h; simp only [↓reduceIte]; dsimp only [take]; omega
      · simp only [h, ↓reduceIte]; exact hle x
    · intro x hx; dsimp only [B1] at hx; by_cases h : x = a
      · exact h ▸ List.mem_cons_self ..
      · simp only [h, ↓reduceIte] at hx; exact List.mem_cons_of_mem a (hs1 x hx)
    · intro x hx; dsimp only [B2] at hx; by_cases h : x = a
      · exact h ▸ List.mem_cons_self ..
      · simp only [h, ↓reduceIte] at hx; exact List.mem_cons_of_mem a (hs2 x hx)
    · rw [total_cons, total_congr (fun y hy => by rw [hB1t y hy]), ht1]
      dsimp only [B1, take]; simp only [↓reduceIte]; omega
    · rw [total_cons, total_cons, total_congr (fun y hy => by rw [hB2t y hy]), ht2]
      dsimp only [B2, take]; simp only [↓reduceIte]; omega

/-- **Bottom-Half Group Activation Lemma:**
    In `Λ_D^{ttf}`, given a duplicate-free list `I` of groups `i : Fin (r3 + r1)` such that
    `botPool B ≥ ∑_{i ∈ I} Δ_i` where `Δ_i = r_i + (r_i - p_{3,i} - o_{3,i})` (`r_i = 2 - (B (mid i) % 2)`),
    `B` restricted to `L_{D-2} ∪ L_{D-1} ∪ {vx}` reaches a board `E` supported on `L_{D-2}`
    with `midPairs E ≥ midPairs B + I.length`. -/
theorem lambda_bottom_activate {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (B : Board (LambdaVert D s r3 r1)) (I : List (Fin (r3 + r1))) (hI : I.Nodup)
    (hcap : total I (fun i =>
      let r := 2 - B (.mid i) % 2
      r + (r - grpPairs B i - grpOdds B i)) ≤ botPool B) :
    let botVerts := (List.finRange (r3 + r1)).map .mid
      ++ (List.finRange (r3 + r1)).flatMap groupVerts ++ [.vx]
    ∃ E : Board (LambdaVert D s r3 r1),
      Reach (LambdaTTF D s r3 r1) (restrictBoard botVerts B) E ∧
      midPairs B + I.length ≤ midPairs E := by
  intro botVerts
  -- Partition `I` into `I_minus` (`grpPairs B i < r_i`) and `I_plus` (`r_i ≤ grpPairs B i`).
  let rOf : Fin (r3 + r1) → Nat := fun i => 2 - B (.mid i) % 2
  let Iminus := I.filter (fun i => decide (grpPairs B i < rOf i))
  let Iplus := I.filter (fun i => decide (rOf i ≤ grpPairs B i))
  let Iout := (List.finRange (r3 + r1)).filter (fun i => decide (i ∉ I))
  have hIm_nd : Iminus.Nodup := nodup_filter _ hI
  have hIp_nd : Iplus.Nodup := nodup_filter _ hI
  have hIo_nd : Iout.Nodup := nodup_filter _ (List.nodup_finRange _)
  -- For each `i ∈ Iminus`, build arriving booster `A_i` on `groupVerts i` delivering `d_i = r_i - p_{3,i}` pairs.
  have hboost_each : ∀ i : Fin (r3 + r1), ∃ Ai : Board (LambdaVert D s r3 r1),
      (∀ v, 0 < Ai v → v ∈ groupVerts i) ∧
      total (groupVerts i) Ai = (rOf i - grpPairs B i) + ((rOf i - grpPairs B i) - grpOdds B i) ∧
      grpPairs B i + (rOf i - grpPairs B i) ≤ total (groupVerts i) (fun v => (B v + Ai v) / 2) :=
    fun i => exists_pair_booster (groupVerts i) (groupVerts_nodup i) (groupVerts_ne_nil i) B (rOf i - grpPairs B i)
  let A_grp : Fin (r3 + r1) → Board (LambdaVert D s r3 r1) := fun i => Classical.choose (hboost_each i)
  have hAg_supp : ∀ i v, 0 < A_grp i v → v ∈ groupVerts i := fun i => (Classical.choose_spec (hboost_each i)).1
  have hAg_tot : ∀ i, total (groupVerts i) (A_grp i) = (rOf i - grpPairs B i) + ((rOf i - grpPairs B i) - grpOdds B i) :=
    fun i => (Classical.choose_spec (hboost_each i)).2.1
  have hAg_pair : ∀ i, grpPairs B i + (rOf i - grpPairs B i) ≤ total (groupVerts i) (fun v => (B v + A_grp i v) / 2) :=
    fun i => (Classical.choose_spec (hboost_each i)).2.2
  -- For each `i ∈ Iplus`, split `r_i` pairs for `mid i` and `p_{3,i} - r_i` spare pairs for the supplier pool.
  have hsplit_plus : ∀ i : Fin (r3 + r1),
      ∃ p : Board (LambdaVert D s r3 r1) × Board (LambdaVert D s r3 r1),
        (∀ x, p.1 x + p.2 x ≤ B x) ∧
        (∀ x, 0 < p.1 x → x ∈ groupVerts i) ∧ (∀ x, 0 < p.2 x → x ∈ groupVerts i) ∧
        total (groupVerts i) (fun x => p.1 x / 2) = min (rOf i) (grpPairs B i) ∧
        total (groupVerts i) (fun x => p.2 x / 2) = grpPairs B i - min (rOf i) (grpPairs B i) := fun i => by
    rcases split_k_pairs_list (groupVerts i) (groupVerts_nodup i) B
      (min (rOf i) (grpPairs B i)) (Nat.min_le_right _ _) with ⟨B1, B2, h1, h2, h3, h4, h5⟩
    exact ⟨⟨B1, B2⟩, h1, h2, h3, h4, h5⟩
  let Buse : Fin (r3 + r1) → Board (LambdaVert D s r3 r1) := fun i => (Classical.choose (hsplit_plus i)).1
  let Bsp : Fin (r3 + r1) → Board (LambdaVert D s r3 r1) := fun i => (Classical.choose (hsplit_plus i)).2
  have hBsp_le : ∀ i x, Buse i x + Bsp i x ≤ B x := fun i => (Classical.choose_spec (hsplit_plus i)).1
  have hBu_supp : ∀ i x, 0 < Buse i x → x ∈ groupVerts i := fun i => (Classical.choose_spec (hsplit_plus i)).2.1
  have hBs_supp : ∀ i x, 0 < Bsp i x → x ∈ groupVerts i := fun i => (Classical.choose_spec (hsplit_plus i)).2.2.1
  have hBu_pairs : ∀ i, total (groupVerts i) (fun x => Buse i x / 2) = min (rOf i) (grpPairs B i) :=
    fun i => (Classical.choose_spec (hsplit_plus i)).2.2.2.1
  have hBs_pairs : ∀ i, total (groupVerts i) (fun x => Bsp i x / 2) = grpPairs B i - min (rOf i) (grpPairs B i) :=
    fun i => (Classical.choose_spec (hsplit_plus i)).2.2.2.2
  -- Combined supplier vertex list `S_sup = vx :: (Iout ++ Iplus).flatMap groupVerts` and demander list `T_dem = Iminus.flatMap groupVerts`.
  let S_groups := Iout ++ Iplus
  have hSg_nd : S_groups.Nodup := nodup_append_disj hIo_nd hIp_nd (fun i hi1 hi2 => by
    have h1 : i ∉ I := by simpa [Iout] using hi1
    have h2 : i ∈ I := (List.mem_filter.mp hi2).1
    exact h1 h2)
  have hSg_disj_Im : ∀ i ∈ S_groups, i ∉ Iminus := fun i hi1 hi2 => by
    have hm := List.mem_filter.mp hi2
    rcases List.mem_append.mp hi1 with ho | hp
    · have h1 : i ∉ I := by simpa [Iout] using ho
      exact h1 hm.1
    · have h2 := List.mem_filter.mp hp
      simp only [decide_eq_true_eq] at hm h2; omega
  let S_sup : List (LambdaVert D s r3 r1) := .vx :: S_groups.flatMap groupVerts
  let T_dem : List (LambdaVert D s r3 r1) := Iminus.flatMap groupVerts
  have hSsup_nd : S_sup.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · intro hmem; rcases List.mem_flatMap.mp hmem with ⟨i, _, hv⟩
      unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, hc⟩; cases hc
      · simp at hv
    · exact nodup_flatMap_disj hSg_nd (fun i _ => groupVerts_nodup i)
        (fun i _ j _ hne v hi hj => groupVerts_disj hne hi hj)
  have hTdem_nd : T_dem.Nodup := nodup_flatMap_disj hIm_nd (fun i _ => groupVerts_nodup i)
    (fun i _ j _ hne v hi hj => groupVerts_disj hne hi hj)
  have hST_disj : ∀ u ∈ S_sup, u ∉ T_dem := fun u huS huT => by
    rcases List.mem_flatMap.mp huT with ⟨j, hj, huj⟩
    rcases List.mem_cons.mp huS with rfl | huG
    · unfold groupVerts at huj; split at huj
      · rcases List.mem_map.mp huj with ⟨_, _, hc⟩; cases hc
      · simp at huj
    · rcases List.mem_flatMap.mp huG with ⟨i, hi, hui⟩
      have hne : i ≠ j := fun h => hSg_disj_Im i hi (h ▸ hj)
      exact groupVerts_disj hne hui huj
  have hST_cb : ∀ u ∈ S_sup, ∀ v ∈ T_dem, (LambdaTTF D s r3 r1).adj u v := fun u huS v hvT => by
    rcases List.mem_flatMap.mp hvT with ⟨j, hj, hvj⟩
    rcases List.mem_cons.mp huS with rfl | huG
    · exact vx_adj_groupVerts j hvj
    · rcases List.mem_flatMap.mp huG with ⟨i, hi, hui⟩
      have hne : i ≠ j := fun h => hSg_disj_Im i hi (h ▸ hj)
      exact groupVerts_adj_disj hne hui hvj
  -- Supplier board `B_sup` (uses `B` on `vx` and `Iout`, `Bsp i` on `Iplus`) and demander board `A_dem` (`∑_{i ∈ Iminus} A_grp i`).
  let B_sup : Board (LambdaVert D s r3 r1) := fun v =>
    if v = .vx then B .vx
    else total Iout (fun i => if v ∈ groupVerts i then B v else 0) +
         total Iplus (fun i => Bsp i v)
  let A_dem : Board (LambdaVert D s r3 r1) := fun v =>
    total Iminus (fun i => A_grp i v)
  -- Helper: on `groupVerts j` for `j ∈ Iminus`, `A_dem v = A_grp j v`.
  have hAdem_on : ∀ j ∈ Iminus, ∀ v ∈ groupVerts j, A_dem v = A_grp j v := fun j hj v hv => by
    dsimp only [A_dem]
    have hcongr : total Iminus (fun i => A_grp i v) = total Iminus (fun i => if i = j then A_grp j v else 0) := by
      apply total_congr; intro i _
      by_cases h : i = j
      · subst h; simp
      · simp only [h, ↓reduceIte]
        by_cases hpos : 0 < A_grp i v
        · exact absurd (hAg_supp i v hpos) (fun hi => groupVerts_disj h hi hv)
        · omega
    rw [hcongr, total_ite_eq hIm_nd hj]
  have hAdem_supp : ∀ v, 0 < A_dem v → v ∈ T_dem := fun v hv => by
    dsimp only [A_dem] at hv
    have hex : ∃ i ∈ Iminus, 0 < A_grp i v := by
      apply Classical.byContradiction; intro hno
      have hz : total Iminus (fun i => A_grp i v) = 0 :=
        total_zero_of_all_zero (fun i hi => by
          by_cases hp : 0 < A_grp i v; exact absurd ⟨i, hi, hp⟩ hno; omega)
      omega
    rcases hex with ⟨i, hi, hpos⟩
    exact List.mem_flatMap.mpr ⟨i, hi, hAg_supp i v hpos⟩
  have hAdem_tot : total T_dem A_dem =
      total Iminus (fun i => (rOf i - grpPairs B i) + ((rOf i - grpPairs B i) - grpOdds B i)) := by
    simp only [T_dem, total_flatMap]
    apply total_congr; intro j hj
    rw [total_congr (fun v hv => hAdem_on j hj v hv), hAg_tot j]
  -- Evaluate `total S_sup (B_sup / 2)` = `B vx / 2 + ∑_{Iout} p_{3,i} + ∑_{Iplus} (p_{3,i} - r_i)`.
  have hBsup_vx : B_sup .vx = B .vx := by simp [B_sup]
  have hBsup_out : ∀ j ∈ Iout, ∀ v ∈ groupVerts j, B_sup v = B v := fun j hj v hv => by
    have hvne : v ≠ .vx := by
      intro h; subst h; unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, hc⟩; cases hc
      · simp at hv
    dsimp only [B_sup]; simp only [hvne, ↓reduceIte]
    have h1 : total Iout (fun i => if v ∈ groupVerts i then B v else 0) = B v := by
      have hc : total Iout (fun i => if v ∈ groupVerts i then B v else 0) =
          total Iout (fun i => if i = j then B v else 0) := by
        apply total_congr; intro i _
        by_cases h : i = j
        · subst h; simp [hv]
        · have hni : v ∉ groupVerts i := fun hi => groupVerts_disj h hi hv
          simp [h, hni]
      rw [hc, total_ite_eq hIo_nd hj]
    have h2 : total Iplus (fun i => Bsp i v) = 0 := total_zero_of_all_zero (fun i hi => by
      have hne : i ≠ j := fun h => by
        have h1' : j ∉ I := by simpa [Iout] using hj
        have h2' : i ∈ I := (List.mem_filter.mp hi).1
        exact h1' (h ▸ h2')
      by_cases hp : 0 < Bsp i v; exact absurd (hBs_supp i v hp) (fun hi' => groupVerts_disj hne hi' hv); omega)
    omega
  have hBsup_plus : ∀ j ∈ Iplus, ∀ v ∈ groupVerts j, B_sup v = Bsp j v := fun j hj v hv => by
    have hvne : v ≠ .vx := by
      intro h; subst h; unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, hc⟩; cases hc
      · simp at hv
    dsimp only [B_sup]; simp only [hvne, ↓reduceIte]
    have h1 : total Iout (fun i => if v ∈ groupVerts i then B v else 0) = 0 :=
      total_zero_of_all_zero (fun i hi => by
        have hne : i ≠ j := fun h => by
          have h1' : i ∉ I := by simpa [Iout] using hi
          have h2' : j ∈ I := (List.mem_filter.mp hj).1
          exact h1' (h ▸ h2')
        have hni : v ∉ groupVerts i := fun hi' => groupVerts_disj hne hi' hv
        simp [hni])
    have h2 : total Iplus (fun i => Bsp i v) = Bsp j v := by
      have hc : total Iplus (fun i => Bsp i v) = total Iplus (fun i => if i = j then Bsp j v else 0) := by
        apply total_congr; intro i _
        by_cases h : i = j
        · subst h; simp
        · simp only [h, ↓reduceIte]
          by_cases hp : 0 < Bsp i v; exact absurd (hBs_supp i v hp) (fun hi' => groupVerts_disj h hi' hv); omega
      rw [hc, total_ite_eq hIp_nd hj]
    omega
  have hBsup_pairs : total S_sup (fun v => B_sup v / 2) =
      B .vx / 2 + total Iout (grpPairs B) + total Iplus (fun i => grpPairs B i - rOf i) := by
    simp only [S_sup, total_cons, hBsup_vx, S_groups, List.flatMap_append, total_append, total_flatMap]
    have h1 : total Iout (fun j => total (groupVerts j) (fun v => B_sup v / 2)) = total Iout (grpPairs B) :=
      total_congr (fun j hj => total_congr (fun v hv => by rw [hBsup_out j hj v hv]))
    have h2 : total Iplus (fun j => total (groupVerts j) (fun v => B_sup v / 2)) =
        total Iplus (fun i => grpPairs B i - rOf i) := by
      apply total_congr; intro j hj
      rw [total_congr (fun v hv => by rw [hBsup_plus j hj v hv]), hBs_pairs j]
      have hge : rOf j ≤ grpPairs B j := by
        have := (List.mem_filter.mp hj).2; simpa using this
      rw [Nat.min_eq_left hge]
    rw [h1, h2]; omega
  -- Prove supply ≥ demand from `hcap`!
  have hpartition_all : ∀ f : Fin (r3 + r1) → Nat,
      total (List.finRange (r3 + r1)) f = total Iout f + total Iminus f + total Iplus f := by
    intro f
    have h1 : total (List.finRange (r3 + r1)) f =
        total ((List.finRange (r3 + r1)).filter (fun i => decide (i ∈ I))) f + total Iout f := by
      have haux : ∀ l : List (Fin (r3 + r1)),
          total l f = total (l.filter (fun i => decide (i ∈ I))) f + total (l.filter (fun i => decide (i ∉ I))) f := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          by_cases h : a ∈ I <;> simp [h, total_cons, ih] <;> omega
      exact haux (List.finRange (r3 + r1))
    have hperm : total ((List.finRange (r3 + r1)).filter (fun i => decide (i ∈ I))) f = total I f := by
      -- Both lists are nodup with identical elements!
      have hnd1 : ((List.finRange (r3 + r1)).filter (fun i => decide (i ∈ I))).Nodup :=
        nodup_filter _ (List.nodup_finRange _)
      have hmem_iff : ∀ x, x ∈ (List.finRange (r3 + r1)).filter (fun i => decide (i ∈ I)) ↔ x ∈ I := fun x => by
        simp [List.mem_filter]
      exact total_nodup_perm_eq _ _ hnd1 hI hmem_iff f
    have hsplitI : total I f = total Iminus f + total Iplus f := by
      have haux : ∀ l : List (Fin (r3 + r1)),
          total l f = total (l.filter (fun i => decide (grpPairs B i < rOf i))) f +
                      total (l.filter (fun i => decide (rOf i ≤ grpPairs B i))) f := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          by_cases h : grpPairs B a < rOf a
          · have h2 : ¬ (rOf a ≤ grpPairs B a) := by omega
            simp [h, h2, total_cons]; omega
          · have h2 : rOf a ≤ grpPairs B a := by omega
            simp [h, h2, total_cons]; omega
      exact haux I
    omega
  have hcap_split : total T_dem A_dem ≤ total S_sup (fun v => B_sup v / 2) := by
    rw [hAdem_tot, hBsup_pairs]
    have hpool := hpartition_all (grpPairs B)
    have hI_split : total I (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) =
        total Iminus (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) +
        total Iplus (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) := by
      have haux : ∀ l : List (Fin (r3 + r1)),
          total l (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) =
          total (l.filter (fun i => decide (grpPairs B i < rOf i))) (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) +
          total (l.filter (fun i => decide (rOf i ≤ grpPairs B i))) (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          by_cases h : grpPairs B a < rOf a
          · have h2 : ¬ (rOf a ≤ grpPairs B a) := by omega
            simp [h, h2, total_cons]; omega
          · have h2 : rOf a ≤ grpPairs B a := by omega
            simp [h, h2, total_cons]; omega
      exact haux I
    have hIm_eq : total Iminus (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) =
        total Iminus (grpPairs B) +
        total Iminus (fun i => (rOf i - grpPairs B i) + ((rOf i - grpPairs B i) - grpOdds B i)) := by
      rw [← total_add]; apply total_congr; intro i hi
      have hlt : grpPairs B i < rOf i := by have := (List.mem_filter.mp hi).2; simpa using this
      omega
    have hIp_eq : total Iplus (grpPairs B) =
        total Iplus rOf + total Iplus (fun i => grpPairs B i - rOf i) := by
      rw [← total_add]; apply total_congr; intro i hi
      have hge : rOf i ≤ grpPairs B i := by have := (List.mem_filter.mp hi).2; simpa using this
      omega
    have hIp_le : total Iplus rOf ≤ total Iplus (fun i => rOf i + (rOf i - grpPairs B i - grpOdds B i)) :=
      total_le_on Iplus _ _ (fun _ _ => by omega)
    unfold botPool at hcap; dsimp only [rOf] at *; omega
  -- Execute Step 1: dispatch `A_dem` from `restrictBoard S_sup B_sup` to `T_dem`!
  rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) S_sup T_dem hSsup_nd hTdem_nd
    hST_disj hST_cb B_sup A_dem hAdem_supp hcap_split with ⟨E1, hr1, hAdemE1⟩
  -- Execute Step 2: every `i ∈ I` pushes `rOf i` pebbles from `groupVerts i` to `mid i`!
  -- First build the combined post-dispatch board `B_mid + (B on Iminus + A_dem) + (Buse on Iplus)`.
  let B_rest : Board (LambdaVert D s r3 r1) := fun v =>
    (if ∃ i : Fin (r3 + r1), v = .mid i then B v else 0) +
    total Iminus (fun i => if v ∈ groupVerts i then B v else 0) +
    total Iplus (fun i => Buse i v)
  have hsplit_init : leBoard (addBoard B_rest (restrictBoard S_sup B_sup)) (restrictBoard botVerts B) := fun v => by
    unfold addBoard restrictBoard
    by_cases hvB : v ∈ botVerts
    · simp only [hvB, ↓reduceIte]
      cases v with
      | v0 | up _ _ =>
        -- Not in `botVerts` anyway, contradiction!
        exfalso; unfold botVerts at hvB
        rcases List.mem_append.mp hvB with h1 | h2
        · rcases List.mem_append.mp h1 with hm | hg
          · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
          · rcases List.mem_flatMap.mp hg with ⟨i, _, hi⟩
            unfold groupVerts at hi; split at hi
            · rcases List.mem_map.mp hi with ⟨_, _, hc⟩; cases hc
            · simp at hi
        · simp at h2
      | vx =>
        have hvxS : LambdaVert.vx ∈ S_sup := List.mem_cons_self ..
        have h1 : ¬ ∃ i : Fin (r3 + r1), (LambdaVert.vx : LambdaVert D s r3 r1) = .mid i := by rintro ⟨_, hc⟩; cases hc
        have h2 : total Iminus (fun i => if (LambdaVert.vx : LambdaVert D s r3 r1) ∈ groupVerts i then B .vx else 0) = 0 :=
          total_zero_of_all_zero (fun i _ => by
            have hnv : (LambdaVert.vx : LambdaVert D s r3 r1) ∉ groupVerts i := by
              intro hm; unfold groupVerts at hm; split at hm
              · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
              · simp at hm
            simp [hnv])
        have h3 : total Iplus (fun i => Buse i .vx) = 0 := total_zero_of_all_zero (fun i _ => by
          by_cases hp : 0 < Buse i .vx
          · have hm := hBu_supp i .vx hp; unfold groupVerts at hm; split at hm
            · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
            · simp at hm
          · omega)
        dsimp only [B_rest]; simp only [h1, ↓reduceIte, h2, h3, hvxS, hBsup_vx]; omega
      | mid i =>
        have hmi : ∃ j : Fin (r3 + r1), (LambdaVert.mid i : LambdaVert D s r3 r1) = .mid j := ⟨i, rfl⟩
        have hnotS : (LambdaVert.mid i : LambdaVert D s r3 r1) ∉ S_sup := by
          intro hm; rcases List.mem_cons.mp hm with hc | hfl
          · cases hc
          · rcases List.mem_flatMap.mp hfl with ⟨j, _, hj⟩
            unfold groupVerts at hj; split at hj
            · rcases List.mem_map.mp hj with ⟨_, _, hc⟩; cases hc
            · simp at hj
        have h2 : total Iminus (fun j => if (LambdaVert.mid i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.mid i) else 0) = 0 :=
          total_zero_of_all_zero (fun j _ => by
            have hnv : (LambdaVert.mid i : LambdaVert D s r3 r1) ∉ groupVerts j := by
              intro hm; unfold groupVerts at hm; split at hm
              · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
              · simp at hm
            simp [hnv])
        have h3 : total Iplus (fun j => Buse j (.mid i)) = 0 := total_zero_of_all_zero (fun j _ => by
          by_cases hp : 0 < Buse j (.mid i)
          · have hm := hBu_supp j (.mid i) hp; unfold groupVerts at hm; split at hm
            · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
            · simp at hm
          · omega)
        dsimp only [B_rest]; simp only [hmi, ↓reduceIte, h2, h3, hnotS]; omega
      | bot3 i t =>
        let g : Fin (r3 + r1) := ⟨i.val, by omega⟩
        have hvg : (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts g := by
          unfold groupVerts; simp only [g, i.isLt, ↓reduceDIte]
          exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
        have hnm : ¬ ∃ j : Fin (r3 + r1), (LambdaVert.bot3 i t : LambdaVert D s r3 r1) = .mid j := by rintro ⟨_, hc⟩; cases hc
        by_cases hgI : g ∈ I
        · by_cases hgM : grpPairs B g < rOf g
          · have hmemM : g ∈ Iminus := List.mem_filter.mpr ⟨hgI, by simpa using hgM⟩
            have hnotS : LambdaVert.bot3 i t ∉ S_sup := fun h => hST_disj _ h (List.mem_flatMap.mpr ⟨g, hmemM, hvg⟩)
            have h2 : total Iminus (fun j => if (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot3 i t) else 0) = B (.bot3 i t) := by
              have hc : total Iminus (fun j => if (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot3 i t) else 0) =
                  total Iminus (fun j => if j = g then B (.bot3 i t) else 0) := by
                apply total_congr; intro j _
                by_cases h : j = g
                · subst h; simp [hvg]
                · have hni : (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj => groupVerts_disj h hj hvg
                  simp [h, hni]
              rw [hc, total_ite_eq hIm_nd hmemM]
            have h3 : total Iplus (fun j => Buse j (.bot3 i t)) = 0 := total_zero_of_all_zero (fun j hj => by
              have hne : j ≠ g := fun h => by
                have := (List.mem_filter.mp hj).2; simp only [decide_eq_true_eq] at this; subst h; omega
              by_cases hp : 0 < Buse j (.bot3 i t); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj hne hj' hvg); omega)
            dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hnotS]; omega
          · have hmemP : g ∈ Iplus := List.mem_filter.mpr ⟨hgI, by simp only [decide_eq_true_eq]; omega⟩
            have hinS : LambdaVert.bot3 i t ∈ S_sup := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, List.mem_append.mpr (Or.inr hmemP), hvg⟩)
            have h2 : total Iminus (fun j => if (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot3 i t) else 0) = 0 :=
              total_zero_of_all_zero (fun j hj => by
                have hne : j ≠ g := fun h => by
                  have := (List.mem_filter.mp hj).2; simp only [decide_eq_true_eq] at this; subst h; omega
                have hni : (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj' => groupVerts_disj hne hj' hvg
                simp [hni])
            have h3 : total Iplus (fun j => Buse j (.bot3 i t)) = Buse g (.bot3 i t) := by
              have hc : total Iplus (fun j => Buse j (.bot3 i t)) = total Iplus (fun j => if j = g then Buse g (.bot3 i t) else 0) := by
                apply total_congr; intro j _
                by_cases h : j = g
                · subst h; simp
                · simp only [h, ↓reduceIte]
                  by_cases hp : 0 < Buse j (.bot3 i t); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj h hj' hvg); omega
              rw [hc, total_ite_eq hIp_nd hmemP]
            have h4 := hBsup_plus g hmemP _ hvg
            have h5 := hBsp_le g (.bot3 i t)
            dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hinS, h4]; omega
        · have hmemO : g ∈ Iout := List.mem_filter.mpr ⟨List.mem_finRange g, by simpa using hgI⟩
          have hinS : LambdaVert.bot3 i t ∈ S_sup := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, List.mem_append.mpr (Or.inl hmemO), hvg⟩)
          have h2 : total Iminus (fun j => if (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot3 i t) else 0) = 0 :=
            total_zero_of_all_zero (fun j hj => by
              have hne : j ≠ g := fun h => hgI (h ▸ (List.mem_filter.mp hj).1)
              have hni : (LambdaVert.bot3 i t : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj' => groupVerts_disj hne hj' hvg
              simp [hni])
          have h3 : total Iplus (fun j => Buse j (.bot3 i t)) = 0 := total_zero_of_all_zero (fun j hj => by
            have hne : j ≠ g := fun h => hgI (h ▸ (List.mem_filter.mp hj).1)
            by_cases hp : 0 < Buse j (.bot3 i t); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj hne hj' hvg); omega)
          have h4 := hBsup_out g hmemO _ hvg
          dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hinS, h4]; omega
      | bot1 i =>
        let g : Fin (r3 + r1) := ⟨r3 + i.val, by omega⟩
        have hvg : (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts g := by
          unfold groupVerts
          have hge : ¬ (g.val < r3) := by dsimp only [g]; omega
          simp only [hge, ↓reduceDIte, List.mem_singleton]
          have hsub : g.val - r3 = i.val := by dsimp only [g]; omega
          simp [hsub]
        have hnm : ¬ ∃ j : Fin (r3 + r1), (LambdaVert.bot1 i : LambdaVert D s r3 r1) = .mid j := by rintro ⟨_, hc⟩; cases hc
        by_cases hgI : g ∈ I
        · by_cases hgM : grpPairs B g < rOf g
          · have hmemM : g ∈ Iminus := List.mem_filter.mpr ⟨hgI, by simpa using hgM⟩
            have hnotS : LambdaVert.bot1 i ∉ S_sup := fun h => hST_disj _ h (List.mem_flatMap.mpr ⟨g, hmemM, hvg⟩)
            have h2 : total Iminus (fun j => if (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot1 i) else 0) = B (.bot1 i) := by
              have hc : total Iminus (fun j => if (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot1 i) else 0) =
                  total Iminus (fun j => if j = g then B (.bot1 i) else 0) := by
                apply total_congr; intro j _
                by_cases h : j = g
                · subst h; simp [hvg]
                · have hni : (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj => groupVerts_disj h hj hvg
                  simp [h, hni]
              rw [hc, total_ite_eq hIm_nd hmemM]
            have h3 : total Iplus (fun j => Buse j (.bot1 i)) = 0 := total_zero_of_all_zero (fun j hj => by
              have hne : j ≠ g := fun h => by
                have := (List.mem_filter.mp hj).2; simp only [decide_eq_true_eq] at this; subst h; omega
              by_cases hp : 0 < Buse j (.bot1 i); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj hne hj' hvg); omega)
            dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hnotS]; omega
          · have hmemP : g ∈ Iplus := List.mem_filter.mpr ⟨hgI, by simp only [decide_eq_true_eq]; omega⟩
            have hinS : LambdaVert.bot1 i ∈ S_sup := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, List.mem_append.mpr (Or.inr hmemP), hvg⟩)
            have h2 : total Iminus (fun j => if (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot1 i) else 0) = 0 :=
              total_zero_of_all_zero (fun j hj => by
                have hne : j ≠ g := fun h => by
                  have := (List.mem_filter.mp hj).2; simp only [decide_eq_true_eq] at this; subst h; omega
                have hni : (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj' => groupVerts_disj hne hj' hvg
                simp [hni])
            have h3 : total Iplus (fun j => Buse j (.bot1 i)) = Buse g (.bot1 i) := by
              have hc : total Iplus (fun j => Buse j (.bot1 i)) = total Iplus (fun j => if j = g then Buse g (.bot1 i) else 0) := by
                apply total_congr; intro j _
                by_cases h : j = g
                · subst h; simp
                · simp only [h, ↓reduceIte]
                  by_cases hp : 0 < Buse j (.bot1 i); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj h hj' hvg); omega
              rw [hc, total_ite_eq hIp_nd hmemP]
            have h4 := hBsup_plus g hmemP _ hvg
            have h5 := hBsp_le g (.bot1 i)
            dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hinS, h4]; omega
        · have hmemO : g ∈ Iout := List.mem_filter.mpr ⟨List.mem_finRange g, by simpa using hgI⟩
          have hinS : LambdaVert.bot1 i ∈ S_sup := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, List.mem_append.mpr (Or.inl hmemO), hvg⟩)
          have h2 : total Iminus (fun j => if (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∈ groupVerts j then B (.bot1 i) else 0) = 0 :=
            total_zero_of_all_zero (fun j hj => by
              have hne : j ≠ g := fun h => hgI (h ▸ (List.mem_filter.mp hj).1)
              have hni : (LambdaVert.bot1 i : LambdaVert D s r3 r1) ∉ groupVerts j := fun hj' => groupVerts_disj hne hj' hvg
              simp [hni])
          have h3 : total Iplus (fun j => Buse j (.bot1 i)) = 0 := total_zero_of_all_zero (fun j hj => by
            have hne : j ≠ g := fun h => hgI (h ▸ (List.mem_filter.mp hj).1)
            by_cases hp : 0 < Buse j (.bot1 i); exact absurd (hBu_supp j _ hp) (fun hj' => groupVerts_disj hne hj' hvg); omega)
          have h4 := hBsup_out g hmemO _ hvg
          dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hinS, h4]; omega
    · -- `v ∉ botVerts`: so `v` is `v0` or `up j k`, hence `B_rest v = 0` and `v ∉ S_sup`!
      simp only [hvB, ↓reduceIte]
      have hnotS : v ∉ S_sup := fun h => hvB (by
        unfold botVerts
        rcases List.mem_cons.mp h with rfl | hfl
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
        · rcases List.mem_flatMap.mp hfl with ⟨i, _, hi⟩
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hi⟩)))))
      have hnm : ¬ ∃ j : Fin (r3 + r1), v = .mid j := by
        rintro ⟨j, rfl⟩
        exact hvB (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))
      have hng : ∀ j : Fin (r3 + r1), v ∉ groupVerts j := fun j hj =>
        hvB (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hj⟩)))))
      have h2 : total Iminus (fun j => if v ∈ groupVerts j then B v else 0) = 0 :=
        total_zero_of_all_zero (fun j _ => by simp [hng j])
      have h3 : total Iplus (fun j => Buse j v) = 0 := total_zero_of_all_zero (fun j _ => by
        by_cases hp : 0 < Buse j v; exact absurd (hBu_supp j v hp) (hng j); omega)
      dsimp only [B_rest]; simp only [hnm, ↓reduceIte, h2, h3, hnotS]; omega
  rcases reach_mono (LambdaTTF D s r3 r1) hsplit_init (reach_add_left _ B_rest hr1) with ⟨E2, hr2, hE2⟩
  -- Now fire `rOf i` pebbles from `groupVerts i` to `mid i` sequentially for every `i ∈ I`!
  -- Each group `i ∈ I` has disjoint `groupVerts i` containing ≥ `rOf i` pairs in `addBoard B_rest A_dem ≤ E2`.
  have hfire_all : ∀ (J : List (Fin (r3 + r1))), J.Nodup → (∀ i ∈ J, i ∈ I) →
      ∀ (C : Board (LambdaVert D s r3 r1)),
        (∀ i : Fin (r3 + r1), B (.mid i) ≤ C (.mid i)) →
        (∀ i ∈ J, rOf i ≤ total (groupVerts i) (fun v => C v / 2)) →
        ∃ Ef : Board (LambdaVert D s r3 r1),
          Reach (LambdaTTF D s r3 r1) C Ef ∧
          (∀ i : Fin (r3 + r1), B (.mid i) + (if i ∈ J then rOf i else 0) ≤ Ef (.mid i)) := by
    intro J; induction J with
    | nil =>
      intro _ _ C hCmid _
      exact ⟨C, .refl _, fun i => by simpa using hCmid i⟩
    | cons a t ih =>
      intro hnd hsub C hCmid hCgrp
      rw [List.nodup_cons] at hnd
      have ha_cap : total [(LambdaVert.mid a : LambdaVert D s r3 r1)] (single (.mid a) (rOf a)) ≤
          total (groupVerts a) (fun v => C v / 2) := by
        simp only [total_cons, total_nil, Nat.add_zero, single, ↓reduceIte]
        exact hCgrp a (List.mem_cons_self ..)
      have ha_disj : ∀ u ∈ groupVerts a, u ∉ [(LambdaVert.mid a : LambdaVert D s r3 r1)] := fun u hu hm => by
        simp only [List.mem_singleton] at hm; subst hm
        unfold groupVerts at hu; split at hu
        · rcases List.mem_map.mp hu with ⟨_, _, hc⟩; cases hc
        · simp at hu
      have ha_cb : ∀ u ∈ groupVerts a, ∀ v ∈ [(LambdaVert.mid a : LambdaVert D s r3 r1)], (LambdaTTF D s r3 r1).adj u v := fun u hu v hv => by
        simp only [List.mem_singleton] at hv; subst hv; exact groupVerts_adj_mid a hu
      rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) (groupVerts a) [.mid a]
        (groupVerts_nodup a) (nodup_singleton _) ha_disj ha_cb C (single (.mid a) (rOf a))
        (fun v hv => by
          unfold single at hv
          by_cases h : v = .mid a
          · subst h; exact List.mem_cons_self ..
          · simp [h] at hv)
        ha_cap with ⟨Ea, hra, hEa⟩
      let C_keep : Board (LambdaVert D s r3 r1) := fun v => if v ∈ groupVerts a then 0 else C v
      have hsplit_C : leBoard (addBoard C_keep (restrictBoard (groupVerts a) C)) C := fun v => by
        unfold addBoard restrictBoard; dsimp only [C_keep]; by_cases h : v ∈ groupVerts a <;> simp [h]
      rcases reach_mono (LambdaTTF D s r3 r1) hsplit_C (reach_add_left _ C_keep hra) with ⟨C', hrC', hC'⟩
      have hC'_mid : ∀ i : Fin (r3 + r1), B (.mid i) ≤ C' (.mid i) := fun i => by
        have h1 := hC' (.mid i); unfold addBoard at h1; dsimp only [C_keep] at h1
        have hnm : (LambdaVert.mid i : LambdaVert D s r3 r1) ∉ groupVerts a := by
          intro hm; unfold groupVerts at hm; split at hm
          · rcases List.mem_map.mp hm with ⟨_, _, hc⟩; cases hc
          · simp at hm
        simp only [hnm, ↓reduceIte] at h1; have := hCmid i; omega
      have hC'_a : B (.mid a) + rOf a ≤ C' (.mid a) := by
        have h1 := hC' (.mid a); have h2 := hEa (.mid a)
        unfold addBoard at h1; unfold single at h2; dsimp only [C_keep] at h1
        have hnm : (LambdaVert.mid a : LambdaVert D s r3 r1) ∉ groupVerts a := ha_disj (.mid a) |> fun h hm => h hm (List.mem_cons_self ..)
        simp only [hnm, ↓reduceIte] at h1 h2; have := hCmid a; omega
      have hC'_grp : ∀ i ∈ t, rOf i ≤ total (groupVerts i) (fun v => C' v / 2) := fun i hi => by
        have hne : i ≠ a := fun h => hnd.1 (h ▸ hi)
        have hle : total (groupVerts i) (fun v => C v / 2) ≤ total (groupVerts i) (fun v => C' v / 2) := by
          apply total_le_total; intro v hv
          have h1 := hC' v; unfold addBoard at h1; dsimp only [C_keep] at h1
          have hna : v ∉ groupVerts a := fun ha => groupVerts_disj hne hv ha
          simp only [hna, ↓reduceIte] at h1; omega
        exact Nat.le_trans (hCgrp i (List.mem_cons_of_mem a hi)) hle
      -- Preserve `rOf a` pebbles at `mid a` while running the induction on `t`!
      let C_body : Board (LambdaVert D s r3 r1) := fun v => if v = .mid a then C' (.mid a) - rOf a else C' v
      have hsplit_a : leBoard (addBoard C_body (single (.mid a) (rOf a))) C' := fun v => by
        unfold addBoard single; dsimp only [C_body]
        by_cases h : v = .mid a
        · subst h; simp only [↓reduceIte]; omega
        · simp [h]
      have hCb_mid : ∀ i : Fin (r3 + r1), B (.mid i) ≤ C_body (.mid i) := fun i => by
        dsimp only [C_body]; by_cases h : i = a
        · subst h; simp only [↓reduceIte]; omega
        · have hne : (LambdaVert.mid i : LambdaVert D s r3 r1) ≠ LambdaVert.mid a := fun hc => h (by injection hc)
          simp only [hne, ↓reduceIte]; exact hC'_mid i
      have hCb_grp : ∀ i ∈ t, rOf i ≤ total (groupVerts i) (fun v => C_body v / 2) := fun i hi => by
        have heq : total (groupVerts i) (fun v => C_body v / 2) = total (groupVerts i) (fun v => C' v / 2) := by
          apply total_congr; intro v hv
          dsimp only [C_body]
          have hne : v ≠ .mid a := fun h => by
            subst h; unfold groupVerts at hv; split at hv
            · rcases List.mem_map.mp hv with ⟨_, _, hc⟩; cases hc
            · simp at hv
          simp [hne]
        rw [heq]; exact hC'_grp i hi
      rcases ih hnd.2 (fun i hi => hsub i (List.mem_cons_of_mem a hi)) C_body hCb_mid hCb_grp with ⟨Ef0, hr0, hEf0⟩
      rcases reach_mono (LambdaTTF D s r3 r1) hsplit_a (reach_add_right _ (single (.mid a) (rOf a)) hr0) with ⟨Ef, hrf, hEf⟩
      refine ⟨Ef, reach_trans hrC' hrf, fun i => ?_⟩
      have h1 := hEf (.mid i); have h2 := hEf0 i
      unfold addBoard single at h1
      by_cases h : i = a
      · subst h; simp only [List.mem_cons_self, ↓reduceIte, hnd.1] at h1 h2 ⊢; omega
      · have hne : (LambdaVert.mid i : LambdaVert D s r3 r1) ≠ LambdaVert.mid a := fun hc => h (by injection hc)
        simp only [List.mem_cons, h, false_or, hne, ↓reduceIte, Nat.add_zero] at h1 h2 ⊢; omega
  -- Verify `E2` satisfies the hypotheses of `hfire_all I`!
  have hE2_mid : ∀ i : Fin (r3 + r1), B (.mid i) ≤ E2 (.mid i) := fun i => by
    have h1 := hE2 (.mid i); unfold addBoard at h1; dsimp only [B_rest] at h1
    have hmi : ∃ j : Fin (r3 + r1), (LambdaVert.mid i : LambdaVert D s r3 r1) = .mid j := ⟨i, rfl⟩
    have hite : (if ∃ j : Fin (r3 + r1), (LambdaVert.mid i : LambdaVert D s r3 r1) = .mid j then B (.mid i) else 0) = B (.mid i) := by
      simp
    rw [hite] at h1; omega
  have hE2_grp : ∀ i ∈ I, rOf i ≤ total (groupVerts i) (fun v => E2 v / 2) := fun i hi => by
    by_cases hM : grpPairs B i < rOf i
    · have hiM : i ∈ Iminus := List.mem_filter.mpr ⟨hi, by simpa using hM⟩
      have hle : total (groupVerts i) (fun v => (B v + A_grp i v) / 2) ≤ total (groupVerts i) (fun v => E2 v / 2) := by
        apply total_le_total; intro v hv
        have h1 := hE2 v; have h2 := hAdemE1 v; have h3 := hAdem_on i hiM v hv
        unfold addBoard at h1; dsimp only [B_rest] at h1
        have hBm : B v ≤ total Iminus (fun j => if v ∈ groupVerts j then B v else 0) := by
          have := le_total_mem Iminus (fun j => if v ∈ groupVerts j then B v else 0) hiM
          simp only [hv, ↓reduceIte] at this; exact this
        omega
      have hp := hAg_pair i; omega
    · have hiP : i ∈ Iplus := List.mem_filter.mpr ⟨hi, by simp only [decide_eq_true_eq]; omega⟩
      have hle : total (groupVerts i) (fun v => Buse i v / 2) ≤ total (groupVerts i) (fun v => E2 v / 2) := by
        apply total_le_total; intro v hv
        have h1 := hE2 v; unfold addBoard at h1; dsimp only [B_rest] at h1
        have hBu := le_total_mem Iplus (fun j => Buse j v) hiP
        omega
      have hp := hBu_pairs i; rw [Nat.min_eq_left (by omega)] at hp; omega
  rcases hfire_all I hI (fun _ h => h) E2 hE2_mid hE2_grp with ⟨Ef, hrf, hEf⟩
  refine ⟨Ef, reach_trans hr2 hrf, ?_⟩
  unfold midPairs
  have hstep : total (List.finRange (r3 + r1)) (fun i => B (.mid i) / 2 + (if i ∈ I then 1 else 0)) ≤
      total (List.finRange (r3 + r1)) (fun i => Ef (.mid i) / 2) := by
    apply total_le_total; intro i _
    have h1 := hEf i
    by_cases h : i ∈ I
    · simp only [h, ↓reduceIte] at h1 ⊢; dsimp only [rOf] at h1; omega
    · simp only [h, ↓reduceIte] at h1 ⊢; omega
  rw [total_add] at hstep
  have hlenI : total (List.finRange (r3 + r1)) (fun i => if i ∈ I then 1 else 0) = I.length := by
    have haux : ∀ (L : List (Fin (r3 + r1))), L.Nodup →
        total (List.finRange (r3 + r1)) (fun i => if i ∈ L then 1 else 0) = L.length := by
      intro L; induction L with
      | nil => intro _; exact total_zero_of_all_zero (fun _ _ => by simp)
      | cons a t ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        have hc : total (List.finRange (r3 + r1)) (fun i => if i ∈ a :: t then 1 else 0) =
            total (List.finRange (r3 + r1)) (fun i => (if i = a then 1 else 0) + (if i ∈ t then 1 else 0)) := by
          apply total_congr; intro i _
          by_cases h1 : i = a
          · subst h1; simp [hnd.1]
          · by_cases h2 : i ∈ t <;> simp [h1, h2]
        rw [hc, total_add, total_ite_eq (List.nodup_finRange _) (List.mem_finRange a) 1, ih hnd.2]
        simp only [List.length_cons]; omega
    exact haux I hI
  omega

/-- Bridge from bottom-half activation to winning at `v_0`! -/
theorem lambda_win_of_bottom_activate {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j)
    (B : Board (LambdaVert D s r3 r1)) (havoid : ¬ Delivers (LambdaTTF D s r3 r1) B .v0 1)
    (I : List (Fin (r3 + r1))) (hI : I.Nodup)
    (hIlen : upperReq B (D - 3) (Nat.le_refl _) ≤ midPairs B + I.length) :
    botPool B < total I (fun i =>
      let r := 2 - B (.mid i) % 2
      r + (r - grpPairs B i - grpOdds B i)) := by
  apply Classical.byContradiction; intro hge
  have hcap : total I (fun i =>
      let r := 2 - B (.mid i) % 2
      r + (r - grpPairs B i - grpOdds B i)) ≤ botPool B := by omega
  rcases lemma_2_1_delivery hD hs B havoid (D - 3) (Nat.le_refl _) with ⟨_, _, _, A_top, hAt_supp, hAt_tot, hAt_del⟩
  rcases lambda_bottom_activate B I hI hcap with ⟨E_bot, hr_bot, hEbot_pairs⟩
  let botVerts : List (LambdaVert D s r3 r1) :=
    (List.finRange (r3 + r1)).map .mid ++ (List.finRange (r3 + r1)).flatMap groupVerts ++ [.vx]
  let upVerts := upperLayersUpTo (D := D) (s := s) (r3 := r3) (r1 := r1) (D - 3) (Nat.le_refl _)
  have hdisj_ub : ∀ v ∈ upVerts, v ∉ botVerts := fun v hv1 hv2 => by
    have h1 := mem_upperLayersUpTo_layer hv1
    unfold botVerts at hv2
    rcases List.mem_append.mp hv2 with h2 | h3
    · rcases List.mem_append.mp h2 with hm | hg
      · rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; simp [lambdaLayer] at h1; omega
      · rcases List.mem_flatMap.mp hg with ⟨i, _, hi⟩
        unfold groupVerts at hi; split at hi
        · rcases List.mem_map.mp hi with ⟨_, _, rfl⟩; simp [lambdaLayer] at h1; omega
        · simp only [List.mem_singleton] at hi; subst hi; simp [lambdaLayer] at h1; omega
    · simp only [List.mem_singleton] at h3; subst h3; simp [lambdaLayer] at h1; omega
  have hle_B : leBoard (addBoard (restrictBoard upVerts B) (restrictBoard botVerts B)) B := fun v => by
    unfold addBoard restrictBoard
    by_cases h1 : v ∈ upVerts
    · have h2 : v ∉ botVerts := hdisj_ub v h1; simp [h1, h2]
    · by_cases h2 : v ∈ botVerts <;> simp [h1, h2]
  -- Dispatch `A_top` from `midVerts` (`E_bot`) into `upperLayerVerts (D - 3)`!
  let M_verts : List (LambdaVert D s r3 r1) := (List.finRange (r3 + r1)).map .mid
  let T_top := upperLayerVerts (D := D) (s := s) (r3 := r3) (r1 := r1) (D - 3) (Nat.le_refl _)
  have hM_nd : M_verts.Nodup := nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange _)
  have hMT_disj : ∀ u ∈ M_verts, u ∉ T_top := fun u huM huT => by
    rcases List.mem_map.mp huM with ⟨_, _, rfl⟩
    have := mem_upperLayerVerts_layer huT; simp [lambdaLayer] at this; omega
  have hMT_cb : ∀ u ∈ M_verts, ∀ v ∈ T_top, (LambdaTTF D s r3 r1).adj u v := fun u huM v hvT => by
    rcases List.mem_map.mp huM with ⟨_, _, rfl⟩
    have hD3 : D - 3 = (D - 4) + 1 := by omega
    have hlay := mem_upperLayerVerts_layer hvT
    cases v with
    | up j k =>
      simp only [lambdaLayer] at hlay
      simp only [LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; omega
    | v0 | mid _ | bot3 _ _ | bot1 _ | vx => simp [lambdaLayer] at hlay; omega
  have hcap_top : total T_top A_top ≤ total M_verts (fun u => E_bot u / 2) := by
    rw [hAt_tot]; simp only [M_verts, total_map]
    exact Nat.le_trans hIlen hEbot_pairs
  rcases reach_bipartite_dispatch (LambdaTTF D s r3 r1) M_verts T_top hM_nd (upperLayerVerts_nodup (D - 3) (Nat.le_refl _))
    hMT_disj hMT_cb E_bot A_top hAt_supp hcap_top with ⟨E_top, hr_top, hAt_le⟩
  rcases reach_mono (LambdaTTF D s r3 r1) (restrictBoard_le M_verts E_bot) hr_top with ⟨E_mid, hr_mid0, hE_mid⟩
  have hr_mid := reach_trans hr_bot hr_mid0
  have hAt_E_mid : leBoard A_top E_mid := fun v => Nat.le_trans (hAt_le v) (hE_mid v)
  rcases reach_mono (LambdaTTF D s r3 r1) hle_B (reach_add_left _ (restrictBoard upVerts B) hr_mid) with ⟨E2, hr2, hE2⟩
  have hle_fin : leBoard (addBoard (restrictBoard upVerts B) A_top) E2 := fun v => by
    have := hE2 v; have := hAt_E_mid v; unfold addBoard at *; omega
  rcases delivers_mono (LambdaTTF D s r3 r1) hle_fin hAt_del with ⟨Ef, hrf, hEf⟩
  exact havoid ⟨Ef, reach_trans hr2 hrf, hEf⟩

/-- **Master Rooted Pebbling Upper Bound for `Λ_D^{ttf}(s; m, m - t)`:**
    For `D ≥ 4`, `m = 2^(D-3)`, `0 ≤ t ≤ m - 1`, and `StarWidthCond D s`,
    every board of mass `N_0 = 2 + ∑ s_j + 6 m` reaches `v_0`. -/
theorem thm_lambda_upper_bound (D t : Nat) (s : Fin (D - 3) → Nat)
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hstar : StarWidthCond D s)
    (ht : t ≤ 2 ^ (D - 3) - 1) :
    let m := 2 ^ (D - 3)
    ∀ B : Board (LambdaVert D s m (m - t)),
      2 + sumUp D s + 6 * m ≤ mass (LambdaTTF D s m (m - t)) B →
      Solves (LambdaTTF D s m (m - t)) B .v0 := by
  intro m B hBm
  have hm_ge2 : 2 ≤ m := by
    have : 1 ≤ D - 3 := by omega
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) this
    simpa [m] using this
  apply Classical.byContradiction; intro havoid
  rcases lemma_2_1_delivery hD hs B havoid (D - 3) (Nat.le_refl _) with ⟨hN_pos, hN_le, hp_lt, _, _, _, _⟩
  let N := upperReq B (D - 3) (Nat.le_refl _)
  have htele := lemma_2_1_telescoping hstar B hp_lt
  have hBv0 : B .v0 = 0 := by
    by_cases h : B .v0 = 0; exact h
    exact absurd ⟨B, .refl B, by omega⟩ havoid
  -- Show `midPairs B < N` (otherwise `I = []` activates directly!).
  have hp2_lt : midPairs B < N := by
    by_cases h : midPairs B < N; exact h
    have hfail := lambda_win_of_bottom_activate hD hs B havoid [] .nil (by omega)
    simp [total] at hfail
  let N' := N - midPairs B
  have hN'_pos : 1 ≤ N' := by omega
  have hN'_le : N' ≤ m := by omega
  -- Construct the `m` buckets `j : Fin m`:
  -- for `j < m - t`, pick the cheaper of size-3 group `j` and size-1 group `m + j`;
  -- for `m - t ≤ j < m`, pick unpaired size-3 group `j`.
  let grpW : Fin (m + (m - t)) → Nat := fun i => groupNeed (B (.mid i) % 2) (grpOdds B i)
  let pickOf : Fin m → Fin (m + (m - t)) := fun j =>
    if h : j.val < m - t then
      let i3 : Fin (m + (m - t)) := ⟨j.val, by omega⟩
      let i1 : Fin (m + (m - t)) := ⟨m + j.val, by omega⟩
      if grpW i3 ≤ grpW i1 then i3 else i1
    else ⟨j.val, by omega⟩
  have hpick_inj : ∀ j1 j2 : Fin m, pickOf j1 = pickOf j2 → j1 = j2 := by
    intro j1 j2 heq
    have hv := congrArg Fin.val heq
    dsimp only [pickOf] at hv
    by_cases h1 : j1.val < m - t <;> by_cases h2 : j2.val < m - t <;>
      simp only [h1, h2, ↓reduceDIte] at hv
    · split at hv <;> split at hv <;> exact Fin.ext (by dsimp only at hv; omega)
    · split at hv <;> exact Fin.ext (by dsimp only at hv; omega)
    · split at hv <;> exact Fin.ext (by dsimp only at hv; omega)
    · exact Fin.ext (by omega)
  let I : List (Fin (m + (m - t))) := (List.finRange N').map (fun x : Fin N' => pickOf ⟨x.val, by omega⟩)
  have hI_nd : I.Nodup := nodup_map_inj (fun x y h => by
    have hfin := hpick_inj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ h
    have hval := congrArg Fin.val hfin; dsimp only at hval
    exact Fin.ext hval) (List.nodup_finRange N')
  have hI_len : I.length = N' := by simp [I]
  have hbot_lt := lambda_win_of_bottom_activate hD hs B havoid I hI_nd (by omega)
  -- Bound `∑_{i ∈ I} Δ_i ≤ ∑_{i ∈ I} grpW i ≤ ∑_{j < m} grpW (pickOf j) - (m - N')`.
  have hDelta_le_W : total I (fun i => (2 - B (.mid i) % 2) + ((2 - B (.mid i) % 2) - grpPairs B i - grpOdds B i)) ≤
      total I grpW := total_le_on I _ _ (fun i _ => by change (2 - B (.mid i) % 2) + _ ≤ groupNeed _ _; unfold groupNeed; omega)
  have hW_ge1 : ∀ j : Fin m, 1 ≤ grpW (pickOf j) := fun j => by
    change 1 ≤ groupNeed _ _; unfold groupNeed; omega
  have hI_le_all : total I grpW + (m - N') ≤ total (List.finRange m) (fun j => grpW (pickOf j)) := by
    have hfull := total_finRange_split N' (m - N') (by omega) (fun j : Fin m => grpW (pickOf j))
    have htail_ge : m - N' ≤ total (List.finRange (m - N')) (fun x => grpW (pickOf ⟨N' + x.val, by omega⟩)) := by
      have h1 := total_le_on (List.finRange (m - N')) (fun _ => 1)
        (fun x => grpW (pickOf ⟨N' + x.val, by omega⟩)) (fun x _ => hW_ge1 _)
      rw [total_const_list, List.length_finRange] at h1; omega
    have hI_eq : total I grpW = total (List.finRange N') (fun x => grpW (pickOf ⟨x.val, by omega⟩)) := by
      simp only [I, total_map]
    omega
  -- Apply the bottom lemma on every bucket `j : Fin m`!
  let O_bot := total (List.finRange (m + (m - t))) (fun i => B (.mid i) % 2 + grpOdds B i)
  have hbuck_sum : 2 * total (List.finRange m) (fun j => grpW (pickOf j)) + O_bot ≤ 8 * m := by
    have hgrpOdds_le3 : ∀ (i : Fin (m + (m - t))), i.val < m → grpOdds B i ≤ 3 := fun i hi => by
      unfold grpOdds groupVerts; simp only [hi, ↓reduceDIte, total_map]
      have h := total_le_on (List.finRange 3) (fun t => B (.bot3 ⟨i.val, hi⟩ t) % 2) (fun _ => 1) (fun _ _ => by omega)
      rw [total_const_list, List.length_finRange] at h; omega
    have hgrpOdds_le1 : ∀ (i : Fin (m + (m - t))), ¬ (i.val < m) → grpOdds B i ≤ 1 := fun i hi => by
      unfold grpOdds groupVerts; simp only [hi, ↓reduceDIte, total_cons, total_nil, Nat.add_zero]; omega
    -- Rewrite `O_bot` over `Fin (m - t)` paired + `Fin t` unpaired!
    have hO_split : O_bot =
        total (List.finRange (m - t)) (fun x =>
          (B (.mid ⟨x.val, by omega⟩) % 2 + grpOdds B ⟨x.val, by omega⟩) +
          (B (.mid ⟨m + x.val, by omega⟩) % 2 + grpOdds B ⟨m + x.val, by omega⟩)) +
        total (List.finRange t) (fun x =>
          B (.mid ⟨(m - t) + x.val, by omega⟩) % 2 + grpOdds B ⟨(m - t) + x.val, by omega⟩) := by
      unfold O_bot
      rw [total_finRange_add m (m - t) (fun i => B (.mid i) % 2 + grpOdds B i)]
      have hfirst := total_finRange_split (m - t) t (by omega : m = (m - t) + t)
        (fun x : Fin m => B (.mid ⟨x.val, by omega⟩) % 2 + grpOdds B ⟨x.val, by omega⟩)
      have hcon1 : total (List.finRange (m - t)) (fun x : Fin (m - t) =>
          B (.mid ⟨(⟨x.val, by omega⟩ : Fin m).val, by omega⟩) % 2 + grpOdds B ⟨(⟨x.val, by omega⟩ : Fin m).val, by omega⟩) =
          total (List.finRange (m - t)) (fun x : Fin (m - t) => B (.mid ⟨x.val, by omega⟩) % 2 + grpOdds B ⟨x.val, by omega⟩) :=
        total_congr (fun _ _ => rfl)
      have hcon2 : total (List.finRange t) (fun x : Fin t =>
          B (.mid ⟨(⟨(m - t) + x.val, by omega⟩ : Fin m).val, by omega⟩) % 2 + grpOdds B ⟨(⟨(m - t) + x.val, by omega⟩ : Fin m).val, by omega⟩) =
          total (List.finRange t) (fun x : Fin t => B (.mid ⟨(m - t) + x.val, by omega⟩) % 2 + grpOdds B ⟨(m - t) + x.val, by omega⟩) :=
        total_congr (fun _ _ => rfl)
      rw [hcon1, hcon2] at hfirst
      have hadd := total_add (List.finRange (m - t))
        (fun x : Fin (m - t) => B (.mid ⟨x.val, by omega⟩) % 2 + grpOdds B ⟨x.val, by omega⟩)
        (fun x : Fin (m - t) => B (.mid ⟨m + x.val, by omega⟩) % 2 + grpOdds B ⟨m + x.val, by omega⟩)
      rw [hfirst, hadd]; omega
    have hW_split : total (List.finRange m) (fun j => grpW (pickOf j)) =
        total (List.finRange (m - t)) (fun x => grpW (pickOf ⟨x.val, by omega⟩)) +
        total (List.finRange t) (fun x => grpW (pickOf ⟨(m - t) + x.val, by omega⟩)) :=
      total_finRange_split (m - t) t (by omega : m = (m - t) + t) (fun j : Fin m => grpW (pickOf j))
    have hpaired : 2 * total (List.finRange (m - t)) (fun x => grpW (pickOf ⟨x.val, by omega⟩)) +
        total (List.finRange (m - t)) (fun x =>
          (B (.mid ⟨x.val, by omega⟩) % 2 + grpOdds B ⟨x.val, by omega⟩) +
          (B (.mid ⟨m + x.val, by omega⟩) % 2 + grpOdds B ⟨m + x.val, by omega⟩)) ≤ 8 * (m - t) := by
      rw [← total_scale_left, ← total_add]
      have hle := total_le_on (List.finRange (m - t)) _ (fun _ => 8) (fun x _ => by
        change 2 * grpW (pickOf ⟨x.val, by omega⟩) +
          ((B (.mid ⟨x.val, by omega⟩) % 2 + grpOdds B ⟨x.val, by omega⟩) +
           (B (.mid ⟨m + x.val, by omega⟩) % 2 + grpOdds B ⟨m + x.val, by omega⟩)) ≤ 8
        dsimp only [pickOf, grpW]
        simp only [x.isLt, ↓reduceDIte]
        have h3 := hgrpOdds_le3 ⟨x.val, by omega⟩ (by dsimp only; omega)
        have h1 := hgrpOdds_le1 ⟨m + x.val, by omega⟩ (by dsimp only; omega)
        have hl := lemma_2_2_paired (B (.mid ⟨x.val, by omega⟩) % 2) (grpOdds B ⟨x.val, by omega⟩)
          (B (.mid ⟨m + x.val, by omega⟩) % 2) (grpOdds B ⟨m + x.val, by omega⟩)
          (by omega) h3 (by omega) h1
        split <;> omega)
      rw [total_const_list, List.length_finRange] at hle; omega
    have hunpaired : 2 * total (List.finRange t) (fun x => grpW (pickOf ⟨(m - t) + x.val, by omega⟩)) +
        total (List.finRange t) (fun x =>
          B (.mid ⟨(m - t) + x.val, by omega⟩) % 2 + grpOdds B ⟨(m - t) + x.val, by omega⟩) ≤ 8 * t := by
      rw [← total_scale_left, ← total_add]
      have hle := total_le_on (List.finRange t) _ (fun _ => 8) (fun x _ => by
        change 2 * grpW (pickOf ⟨(m - t) + x.val, by omega⟩) +
          (B (.mid ⟨(m - t) + x.val, by omega⟩) % 2 + grpOdds B ⟨(m - t) + x.val, by omega⟩) ≤ 8
        dsimp only [pickOf, grpW]
        have hge : ¬ ((m - t) + x.val < m - t) := by omega
        simp only [hge, ↓reduceDIte]
        have h3 := hgrpOdds_le3 ⟨(m - t) + x.val, by omega⟩ (by dsimp only; omega)
        have hl := lemma_2_2_unpaired (B (.mid ⟨(m - t) + x.val, by omega⟩) % 2)
          (grpOdds B ⟨(m - t) + x.val, by omega⟩) (by omega) h3
        omega)
      rw [total_const_list, List.length_finRange] at hle; omega
    rw [hO_split, hW_split]; omega
  -- Decompose total `mass G B` = `M_upper + 2 * midPairs B + 2 * botPool B + O_bot + (B vx % 2)`!
  have hmass_decomp : mass (LambdaTTF D s m (m - t)) B =
      total (List.finRange (D - 3)) (upMass B) +
      2 * midPairs B + 2 * botPool B + O_bot + B .vx % 2 := by
    unfold mass; rw [lambda_total_eq, hBv0, Nat.zero_add]
    have hbot := total_bot_eq_sum_groups B
    have hmid_eq : total (List.finRange (m + (m - t))) (fun i => B (.mid i)) =
        2 * midPairs B + total (List.finRange (m + (m - t))) (fun i => B (.mid i) % 2) := by
      unfold midPairs; rw [← total_scale_left, ← total_add]
      exact total_congr (fun i _ => by omega)
    have hgrp_eq : total (List.finRange (m + (m - t))) (fun i => total (groupVerts i) B) =
        2 * total (List.finRange (m + (m - t))) (grpPairs B) +
        total (List.finRange (m + (m - t))) (grpOdds B) := by
      rw [← total_scale_left, ← total_add]
      apply total_congr; intro i _
      unfold grpPairs grpOdds; rw [← total_scale_left, ← total_add]
      exact total_congr (fun v _ => by omega)
    have hO_eq : O_bot = total (List.finRange (m + (m - t))) (fun i => B (.mid i) % 2) +
        total (List.finRange (m + (m - t))) (grpOdds B) := total_add _ _ _
    unfold botPool upMass; omega
  -- Combine: `2 * botPool B + O_bot ≤ 2 * (total I grpW - 1) + O_bot ≤ 8m - 2*(m - N') - 2 = 6m + 2N' - 2`!
  dsimp only [N', N] at *; omega

/-- **Canonical Class-0 Root:**
    Under `StarWidthCond D s`, `π(Λ_D^{ttf}(s), v_0) = |V(Λ_D^{ttf}(s))|` (Class-0 root!). -/
theorem thm_lambda_canon_class0 (D : Nat) (s : Fin (D - 3) → Nat)
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hstar : StarWidthCond D s) :
    HasExactRootedPrice (LambdaCanon D s) .v0 1 (LambdaCanon D s).order := by
  let m := 2 ^ (D - 3)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  have hord : (LambdaCanon D s).order = 2 + sumUp D s + 6 * m := by
    unfold LambdaCanon; rw [lambda_order]; omega
  refine ⟨fun B hBm => ?_, fun _ => ?_⟩
  · exact thm_lambda_upper_bound D 0 s hD hs hstar (by omega) B (by rw [← hord]; exact hBm)
  · -- Lower bound: `all_ones_except v_0` avoids `v_0` at mass `order - 1`!
    let B0 : Board (LambdaVert D s m m) := fun v => if v = .v0 then 0 else 1
    refine ⟨B0, ?_, ?_⟩
    · have hm := mass_all_ones_except (LambdaCanon D s) .v0
      change mass (LambdaCanon D s) B0 = (LambdaCanon D s).order - 1
      exact hm
    · rintro ⟨E, hr, hE⟩
      have hstay : ∀ A C : Board (LambdaVert D s m m),
          Reach (LambdaCanon D s) A C → (∀ v, A v ≤ 1) → C = A := by
        intro A C hr'; induction hr' with
        | refl => intro _; rfl
        | tail _ hstep ih =>
          intro hle; rcases hstep with ⟨u, _, _, hge, _, _, _⟩
          have heq := ih hle; subst heq; have := hle u; omega
      have heq := hstay B0 E hr (fun v => by dsimp only [B0]; split <;> omega)
      subst heq; simp [B0] at hE

/-- `stdWidths D` (`s_j = 2^(j+1)`) satisfies `StarWidthCond D`. -/
theorem stdWidths_starCond (D : Nat) : StarWidthCond D (stdWidths D) := by
  have haux : ∀ (n : Nat) (mask : Fin n → Bool),
      let c := total (List.finRange n) (fun j => if mask j then 1 else 0)
      2 ^ (c + 1) ≤ total (List.finRange n) (fun j => if mask j then 2 ^ (j.val + 1) else 0) + 2 := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro mask
      rw [List.finRange_succ_last, total_append, total_map, total_cons, total_nil, Nat.add_zero]
      rw [total_append, total_map, total_cons, total_nil, Nat.add_zero]
      have hih := ih (fun j => mask j.castSucc)
      simp only [Fin.val_castSucc, Fin.val_last] at hih ⊢
      have hc_le : total (List.finRange n) (fun j : Fin n => if mask j.castSucc then 1 else 0) ≤ n := by
        have h1 := total_le_on (List.finRange n) (fun j : Fin n => if mask j.castSucc then 1 else 0)
          (fun _ => 1) (fun _ _ => by split <;> omega)
        rw [total_const_list, List.length_finRange] at h1; omega
      by_cases hlast : mask (Fin.last n) = true
      · simp only [hlast, ↓reduceIte]
        have hpow_le : 2 ^ (total (List.finRange n) (fun j : Fin n => if mask j.castSucc then 1 else 0) + 1) ≤ 2 ^ (n + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ]; omega
      · simp only [hlast, Nat.add_zero]; exact hih
  intro mask _
  have h := haux (D - 3) mask
  unfold stdWidths; omega

/-- Uniform width `s_j = κ` satisfies `StarWidthCond D` whenever `(D - 3) * κ ≥ 2^(D - 2) - 2`. -/
theorem uniform_width_starCond (D κ : Nat) (hD : 4 ≤ D)
    (hκ : 2 ^ (D - 2) - 2 ≤ (D - 3) * κ) :
    StarWidthCond D (fun _ => κ) := by
  have hmono : ∀ a b : Nat, 1 ≤ a → a ≤ b → b * (2 ^ (a + 1) - 2) ≤ a * (2 ^ (b + 1) - 2) := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact Nat.le_refl _
      · have ih' := ih (by omega)
        have hstep : (b + 1) * (2 ^ (b + 1) - 2) ≤ b * (2 ^ (b + 2) - 2) := by
          have hb1 : 1 ≤ b := by omega
          have hp2 : 2 ≤ 2 ^ (b + 1) := by
            have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ b + 1)
            simpa using this
          have hpow : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
          have hmul : 2 ^ (b + 1) ≤ b * 2 ^ (b + 1) := Nat.le_mul_of_pos_left _ hb1
          rw [Nat.mul_sub, Nat.mul_sub, hpow]
          have : (b + 1) * 2 ^ (b + 1) = b * 2 ^ (b + 1) + 2 ^ (b + 1) := by rw [Nat.succ_mul]
          have : (b + 1) * 2 = b * 2 + 2 := by omega
          have : b * (2 * 2 ^ (b + 1)) = 2 * (b * 2 ^ (b + 1)) := by
            rw [Nat.mul_left_comm]
          have : b * 2 ≤ b * 2 ^ (b + 1) := Nat.mul_le_mul_left b hp2
          omega
        -- Combine `b * X ≤ a * Y` and `(b + 1) * Y ≤ b * Z` by multiplying by `b ≥ 1`!
        have hbpos : 0 < b := by omega
        have h1 : b * ((b + 1) * (2 ^ (a + 1) - 2)) = (b + 1) * (b * (2 ^ (a + 1) - 2)) := by
          rw [Nat.mul_left_comm]
        have h2 : (b + 1) * (b * (2 ^ (a + 1) - 2)) ≤ (b + 1) * (a * (2 ^ (b + 1) - 2)) :=
          Nat.mul_le_mul_left _ ih'
        have h3 : (b + 1) * (a * (2 ^ (b + 1) - 2)) = a * ((b + 1) * (2 ^ (b + 1) - 2)) := by
          rw [Nat.mul_left_comm]
        have h4 : a * ((b + 1) * (2 ^ (b + 1) - 2)) ≤ a * (b * (2 ^ (b + 2) - 2)) :=
          Nat.mul_le_mul_left _ hstep
        have h5 : a * (b * (2 ^ (b + 2) - 2)) = b * (a * (2 ^ (b + 2) - 2)) := by
          rw [Nat.mul_left_comm]
        have hcomb : b * ((b + 1) * (2 ^ (a + 1) - 2)) ≤ b * (a * (2 ^ (b + 2) - 2)) :=
          calc b * ((b + 1) * (2 ^ (a + 1) - 2))
              = (b + 1) * (b * (2 ^ (a + 1) - 2)) := h1
            _ ≤ (b + 1) * (a * (2 ^ (b + 1) - 2)) := h2
            _ = a * ((b + 1) * (2 ^ (b + 1) - 2)) := h3
            _ ≤ a * (b * (2 ^ (b + 2) - 2)) := h4
            _ = b * (a * (2 ^ (b + 2) - 2)) := h5
        exact Nat.le_of_mul_le_mul_left hcomb hbpos
  intro mask hc
  let c := total (List.finRange (D - 3)) (fun j => if mask j then 1 else 0)
  have hc_le : c ≤ D - 3 := by
    have h1 := total_le_on (List.finRange (D - 3)) (fun j => if mask j then 1 else 0)
      (fun _ => 1) (fun _ _ => by split <;> omega)
    rw [total_const_list, List.length_finRange] at h1; omega
  have hsum_eq : total (List.finRange (D - 3)) (fun j => if mask j then κ else 0) = c * κ := by
    have h1 : total (List.finRange (D - 3)) (fun j => if mask j then κ else 0) =
        total (List.finRange (D - 3)) (fun j => (if mask j then 1 else 0) * κ) :=
      total_congr (fun j _ => by split <;> simp)
    rw [h1, total_scale_right]
  rw [hsum_eq]
  have hm := hmono c (D - 3) hc hc_le
  have hD' : (D - 3) + 1 = D - 2 := by omega
  rw [hD'] at hm
  have h1 : (D - 3) * (2 ^ (c + 1) - 2) ≤ c * ((D - 3) * κ) :=
    Nat.le_trans hm (Nat.mul_le_mul_left c hκ)
  have h2 : c * ((D - 3) * κ) = (D - 3) * (c * κ) := by rw [Nat.mul_left_comm]
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

/-- **Truncated Non-Class-0 Family `Λ_D^{(t)}`:**
    For `D ≥ 4` and `0 ≤ t ≤ 2^(D-3) - 1`, `|V(Λ_D^{(t)})| = 2^D - 2t` and
    `π(Λ_D^{(t)}, v_0) = 2^D` (exact root excess `Δ_{v_0} = 2t`). -/
theorem thm_lambda_trunc_exact (D t : Nat) (hD : 4 ≤ D) (ht : t ≤ 2 ^ (D - 3) - 1) :
    (LambdaTrunc D t).order = 2 ^ D - 2 * t ∧
    HasExactRootedPrice (LambdaTrunc D t) .v0 1 (2 ^ D) := by
  have hm_pos : 1 ≤ 2 ^ (D - 3) := Nat.one_le_pow _ _ (by omega)
  have hord := lambdaTrunc_order D t hD (by omega)
  have hs : ∀ j : Fin (D - 3), 2 ≤ stdWidths D j := fun j => by
    unfold stdWidths
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ j.val + 1)
    simpa using this
  have hN0 : 2 + sumUp D (stdWidths D) + 6 * 2 ^ (D - 3) = 2 ^ D := by
    have hsum := sumUp_stdWidths D hD
    have h1 : 2 ^ (D - 2) = 2 * 2 ^ (D - 3) := by
      calc 2 ^ (D - 2) = 2 ^ ((D - 3) + 1) := congrArg (2 ^ ·) (by omega)
        _ = 2 * 2 ^ (D - 3) := by rw [Nat.pow_succ]; omega
    have h2 : 2 ^ D = 8 * 2 ^ (D - 3) := by
      calc 2 ^ D = 2 ^ ((D - 3) + 3) := congrArg (2 ^ ·) (by omega)
        _ = 8 * 2 ^ (D - 3) := by rw [Nat.pow_add]; omega
    omega
  refine ⟨hord, fun B hBm => ?_, fun _ => ?_⟩
  · exact thm_lambda_upper_bound D t (stdWidths D) hD hs (stdWidths_starCond D) ht B (by rw [hN0]; exact hBm)
  · -- Lower bound: `(2^D - 1) e_{vx}` avoids `v_0` by distance weighting `w(v) = 2^(D - layer v)`!
    let B0 : Board (LambdaVert D (stdWidths D) (2 ^ (D - 3)) (2 ^ (D - 3) - t)) :=
      single .vx (2 ^ D - 1)
    refine ⟨B0, ?_, ?_⟩
    · rw [mass_single]
    · rintro ⟨E, hr, hE⟩
      rcases reach_exists_flow (LambdaTrunc D t) hr with ⟨y, hadj, hbal⟩
      let w : LambdaVert D (stdWidths D) (2 ^ (D - 3)) (2 ^ (D - 3) - t) → Nat :=
        fun v => 2 ^ (D - lambdaLayer v)
      have hw : ∀ u v, (LambdaTrunc D t).adj u v → w v ≤ 2 * w u := fun u v huv => by
        have hdiff := (lambdaLayer_adj_diff hD huv).2
        have hlu : lambdaLayer u ≤ D := by cases u <;> simp [lambdaLayer] <;> omega
        dsimp only [w]
        have hexp : D - lambdaLayer v ≤ (D - lambdaLayer u) + 1 := by omega
        calc 2 ^ (D - lambdaLayer v)
            ≤ 2 ^ ((D - lambdaLayer u) + 1) := Nat.pow_le_pow_right (by omega) hexp
          _ = 2 * 2 ^ (D - lambdaLayer u) := by rw [Nat.pow_succ]; omega
      have hid := flow_weighted_identity (LambdaTrunc D t) hadj hbal w hw
      have hLHS : 2 ^ D ≤ total (LambdaTrunc D t).verts (fun v => w v * E v) := by
        have hv0 := le_total_mem (LambdaTrunc D t).verts (fun v => w v * E v) ((LambdaTrunc D t).complete .v0)
        have hwv0 : w .v0 = 2 ^ D := by simp [w, lambdaLayer]
        rw [hwv0] at hv0
        have : 2 ^ D * 1 ≤ 2 ^ D * E .v0 := Nat.mul_le_mul_left _ hE
        omega
      have hRHS : total (LambdaTrunc D t).verts (fun v => w v * B0 v) = 2 ^ D - 1 := by
        have hc : total (LambdaTrunc D t).verts (fun v => w v * B0 v) =
            total (LambdaTrunc D t).verts (fun v => if v = .vx then w .vx * (2 ^ D - 1) else 0) :=
          total_congr (fun v _ => by dsimp only [B0, single]; by_cases h : v = .vx <;> simp [h])
        rw [hc, total_ite_eq (LambdaTrunc D t).nodup ((LambdaTrunc D t).complete .vx)]
        simp [w, lambdaLayer]
      omega

/-! ## 4. Convex-Slope Flow Reduction & Exact Odd-2PP Failure Envelope -/

/-- Sum over `List α` valued in `Int`. -/
def totalInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + totalInt xs f

private theorem totalInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    totalInt (x :: xs) f = f x + totalInt xs f := rfl

private theorem totalInt_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    totalInt (l₁ ++ l₂) f = totalInt l₁ f + totalInt l₂ f := by
  induction l₁ with
  | nil => simp [totalInt]
  | cons a t ih => simp only [List.cons_append, totalInt_cons, ih]; omega

private theorem totalInt_add {α : Type} (l : List α) (f g : α → Int) :
    totalInt l (fun x => f x + g x) = totalInt l f + totalInt l g := by
  induction l with
  | nil => simp [totalInt]
  | cons a t ih => simp only [totalInt_cons, ih]; omega

private theorem totalInt_sub {α : Type} (l : List α) (f g : α → Int) :
    totalInt l (fun x => f x - g x) = totalInt l f - totalInt l g := by
  induction l with
  | nil => simp [totalInt]
  | cons a t ih => simp only [totalInt_cons, ih]; omega

private theorem totalInt_scale {α : Type} (l : List α) (c : Int) (f : α → Int) :
    totalInt l (fun x => c * f x) = c * totalInt l f := by
  induction l with
  | nil => simp [totalInt]
  | cons a t ih => simp only [totalInt_cons, ih, Int.mul_add]

private theorem totalInt_le {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : totalInt l f ≤ totalInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [totalInt_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem totalInt_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : totalInt l f = totalInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [totalInt_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem totalInt_ofNat {α : Type} (l : List α) (f : α → Nat) :
    totalInt l (fun x => (f x : Int)) = (total l f : Int) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [totalInt_cons, total_cons, ih]; omega

private theorem total_swap_lists {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    total l₁ (fun a => total l₂ (fun b => f a b)) =
    total l₂ (fun b => total l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [total_zero_of_all_zero]
  | cons x rs ih =>
    rw [total_cons, ih]
    have hcongr : total l₂ (fun b => f x b + total rs (fun a => f a b)) =
        total l₂ (fun b => f x b) + total l₂ (fun b => total rs (fun a => f a b)) := total_add _ _ _
    rw [← hcongr]; exact total_congr (fun b _ => by rw [total_cons])

/-- Peel a nonnegative Nat budget `sub ≤ total l V` off a function `V : Fin n → Nat`,
    producing `V' ≤ V` with `total l V' = total l V - sub`. -/
private theorem peel_nat_budget {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (V : α → Nat) (sub : Nat), sub ≤ total l V →
      ∃ V' : α → Nat, (∀ x ∈ l, V' x ≤ V x) ∧ total l V' + sub = total l V := by
  intro l; induction l with
  | nil =>
    intro _ V sub hsub
    have hsub0 : sub = 0 := by change sub ≤ 0 at hsub; omega
    subst hsub0
    exact ⟨V, (fun _ h => nomatch h), rfl⟩
  | cons a t ih =>
    intro hnd V sub hsub
    rw [List.nodup_cons] at hnd; rw [total_cons] at hsub
    let take := min sub (V a)
    have htake : take ≤ sub ∧ take ≤ V a := ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
    rcases ih hnd.2 V (sub - take) (by omega) with ⟨V't, hle, hsum⟩
    let V' : α → Nat := fun x => if x = a then V a - take else V't x
    refine ⟨V', ?_, ?_⟩
    · intro x hx; dsimp only [V']
      rcases List.mem_cons.mp hx with rfl | ht
      · simp only [↓reduceIte]; omega
      · have hne : x ≠ a := fun h => hnd.1 (h ▸ ht)
        simp only [hne, ↓reduceIte]; exact hle x ht
    · rw [total_cons, total_cons]
      have hcon : total t V' = total t V't := total_congr (fun x hx => by
        dsimp only [V']; have hne : x ≠ a := fun h => hnd.1 (h ▸ hx); simp [hne])
      rw [hcon]; dsimp only [V']; simp only [↓reduceIte]; omega

/-- **Convex-Slope Flow Reduction:**
    Let `C` be supported on `L_{D-1} ∪ {vx}` in `Λ_D^{ttf}` (`D ≥ 4`), and let `f_i : Nat → Int`
    for each group `i : Fin (r3 + r1)` satisfy:
    (1) for every valid flow `y` from `C`, group incoming `E_i` and outgoing `A_i` satisfy `(E_i : Int) ≥ f_i A_i`;
    (2) slope in `[1, 2]`: `∀ a δ, (δ : Int) ≤ f_i (a + δ) - f_i a ∧ f_i (a + δ) - f_i a ≤ 2 * (δ : Int)`.
    If `Delivers G C v_0 k` (`k ≥ 1`), then there exists `V' : Fin (r3 + r1) → Nat` with
    `k * 2^(D - 3) ≤ total (List.finRange (r3 + r1)) V'` and
    `totalInt (List.finRange (r3 + r1)) (fun i => f_i (2 * V' i)) ≤ (C .vx / 2 : Int)`. -/
theorem lemma_2_3_convex_slope_flow {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} (hD : 4 ≤ D)
    (C : Board (LambdaVert D s r3 r1))
    (hsupp : ∀ v : LambdaVert D s r3 r1, lambdaLayer v ≤ D - 2 → C v = 0)
    (f : Fin (r3 + r1) → Nat → Int)
    (hslope : ∀ i (a δ : Nat), (δ : Int) ≤ f i (a + δ) - f i a ∧ f i (a + δ) - f i a ≤ 2 * (δ : Int))
    (hgroup_lb : ∀ (y : LambdaVert D s r3 r1 → LambdaVert D s r3 r1 → Nat) (E : Board (LambdaVert D s r3 r1)),
      (∀ u v, 0 < y u v → (LambdaTTF D s r3 r1).adj u v) →
      (∀ v, E v + 2 * total (LambdaTTF D s r3 r1).verts (fun w => y v w) =
            C v + total (LambdaTTF D s r3 r1).verts (fun u => y u v)) →
      ∀ i : Fin (r3 + r1),
        f i (total (groupVerts i) (fun u => total (LambdaTTF D s r3 r1).verts (fun w => y u w))) ≤
        (total (groupVerts i) (fun u => total (LambdaTTF D s r3 r1).verts (fun w => y w u)) : Int))
    {k : Nat} (hdel : Delivers (LambdaTTF D s r3 r1) C .v0 k) :
    ∃ V' : Fin (r3 + r1) → Nat,
      k * 2 ^ (D - 3) ≤ total (List.finRange (r3 + r1)) V' ∧
      totalInt (List.finRange (r3 + r1)) (fun i => f i (2 * V' i)) ≤ ((C .vx / 2 : Nat) : Int) := by
  let G := LambdaTTF D s r3 r1
  rcases hdel with ⟨E, hr, hEv0⟩
  rcases reach_exists_flow G hr with ⟨y, hadj, hbal⟩
  -- Define boundary flows for each group `i : Fin (r3 + r1)`:
  let U : Fin (r3 + r1) → Nat := fun i => total (groupVerts i) (fun u => y u (.mid i))
  let D_fl : Fin (r3 + r1) → Nat := fun i => total (groupVerts i) (fun u => y (.mid i) u)
  let X_fl : Fin (r3 + r1) → Nat := fun i => total (groupVerts i) (fun u => y .vx u)
  let R_fl : Fin (r3 + r1) → Nat := fun i => total (groupVerts i) (fun u => y u .vx)
  let H_out : Fin (r3 + r1) → Nat := fun i =>
    total (List.finRange (r3 + r1)) (fun j => total (groupVerts i) (fun u => total (groupVerts j) (fun v => y u v)))
  let H_in : Fin (r3 + r1) → Nat := fun i =>
    total (List.finRange (r3 + r1)) (fun j => total (groupVerts j) (fun u => total (groupVerts i) (fun v => y u v)))
  let topVerts := (List.finRange (D - 3)).flatMap (fun j => (List.finRange (s j)).map (LambdaVert.up (D := D) (s := s) (r3 := r3) (r1 := r1) j))
  let V_fl : Fin (r3 + r1) → Nat := fun i => total topVerts (fun w => y (.mid i) w)
  let W_fl : Fin (r3 + r1) → Nat := fun i => total topVerts (fun w => y w (.mid i))
  let J_out : Fin (r3 + r1) → Nat := fun i => total (List.finRange (r3 + r1)) (fun j => y (.mid i) (.mid j))
  let J_in : Fin (r3 + r1) → Nat := fun i => total (List.finRange (r3 + r1)) (fun j => y (.mid j) (.mid i))
  -- Exact flow decompositions at `groupVerts i`, `mid i`, and `vx`:
  have hy_zero_of_nadj : ∀ u v, ¬ G.adj u v → y u v = 0 := fun u v hna => by
    by_cases h : 0 < y u v; exact absurd (hadj u v h) hna; omega
  have hAi_eq : ∀ i, total (groupVerts i) (fun u => total G.verts (fun w => y u w)) = U i + H_out i + R_fl i := fun i => by
    have hpt : ∀ u ∈ groupVerts i, total G.verts (fun w => y u w) =
        y u (.mid i) + total (List.finRange (r3 + r1)) (fun j => total (groupVerts j) (fun v => y u v)) + y u .vx := by
      intro u hu
      rw [lambda_total_eq]
      have h0 : y u .v0 = 0 := hy_zero_of_nadj u .v0 (by
        unfold groupVerts at hu; split at hu
        · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp [G, LambdaTTF, lambdaAdjBool]
        · simp only [List.mem_singleton] at hu; subst hu; simp [G, LambdaTTF, lambdaAdjBool])
      have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => y u (.up j k))) = 0 :=
        total_zero_of_all_zero (fun j _ => total_zero_of_all_zero (fun k _ => hy_zero_of_nadj u (.up j k) (by
          unfold groupVerts at hu; split at hu
          · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp [G, LambdaTTF, lambdaAdjBool]
          · simp only [List.mem_singleton] at hu; subst hu; simp [G, LambdaTTF, lambdaAdjBool])))
      have hmid : total (List.finRange (r3 + r1)) (fun j => y u (.mid j)) = y u (.mid i) := by
        have hc : total (List.finRange (r3 + r1)) (fun j => y u (.mid j)) =
            total (List.finRange (r3 + r1)) (fun j => if j = i then y u (.mid i) else 0) := by
          apply total_congr; intro j _
          by_cases h : j = i
          · subst h; simp
          · simp only [h, ↓reduceIte]
            exact hy_zero_of_nadj u (.mid j) (by
              unfold groupVerts at hu; split at hu
              · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
                intro heq; exact h (Fin.ext heq)
              · simp only [List.mem_singleton] at hu; subst hu
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
                intro heq; exact h (Fin.ext (by omega)))
        rw [hc, total_ite_eq (List.nodup_finRange _) (List.mem_finRange i)]
      have hbot := total_bot_eq_sum_groups (fun v => y u v)
      omega
    rw [total_congr hpt, total_add, total_add]
    dsimp only [U, H_out, R_fl]
    rw [total_swap_lists (groupVerts i) (List.finRange (r3 + r1))]
  have hEi_eq : ∀ i, total (groupVerts i) (fun u => total G.verts (fun w => y w u)) = X_fl i + H_in i + D_fl i := fun i => by
    have hpt : ∀ u ∈ groupVerts i, total G.verts (fun w => y w u) =
        y (.mid i) u + total (List.finRange (r3 + r1)) (fun j => total (groupVerts j) (fun v => y v u)) + y .vx u := by
      intro u hu
      rw [lambda_total_eq]
      have h0 : y .v0 u = 0 := hy_zero_of_nadj .v0 u (by
        unfold groupVerts at hu; split at hu
        · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp [G, LambdaTTF, lambdaAdjBool]
        · simp only [List.mem_singleton] at hu; subst hu; simp [G, LambdaTTF, lambdaAdjBool])
      have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => y (.up j k) u)) = 0 :=
        total_zero_of_all_zero (fun j _ => total_zero_of_all_zero (fun k _ => hy_zero_of_nadj (.up j k) u (by
          unfold groupVerts at hu; split at hu
          · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp [G, LambdaTTF, lambdaAdjBool]
          · simp only [List.mem_singleton] at hu; subst hu; simp [G, LambdaTTF, lambdaAdjBool])))
      have hmid : total (List.finRange (r3 + r1)) (fun j => y (.mid j) u) = y (.mid i) u := by
        have hc : total (List.finRange (r3 + r1)) (fun j => y (.mid j) u) =
            total (List.finRange (r3 + r1)) (fun j => if j = i then y (.mid i) u else 0) := by
          apply total_congr; intro j _
          by_cases h : j = i
          · subst h; simp
          · simp only [h, ↓reduceIte]
            exact hy_zero_of_nadj (.mid j) u (by
              unfold groupVerts at hu; split at hu
              · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
                intro heq; exact h (Fin.ext heq)
              · simp only [List.mem_singleton] at hu; subst hu
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
                intro heq; exact h (Fin.ext (by omega)))
        rw [hc, total_ite_eq (List.nodup_finRange _) (List.mem_finRange i)]
      have hbot := total_bot_eq_sum_groups (fun v => y v u)
      omega
    rw [total_congr hpt, total_add, total_add]
    dsimp only [X_fl, H_in, D_fl]
    have hsw1 : total (groupVerts i) (fun u => total (List.finRange (r3 + r1)) (fun j => total (groupVerts j) (fun v => y v u))) =
        total (List.finRange (r3 + r1)) (fun j => total (groupVerts i) (fun u => total (groupVerts j) (fun v => y v u))) :=
      total_swap_lists _ _ _
    have hsw2 : ∀ j, total (groupVerts i) (fun u => total (groupVerts j) (fun v => y v u)) =
        total (groupVerts j) (fun v => total (groupVerts i) (fun u => y v u)) := fun j => total_swap_lists _ _ _
    rw [hsw1, total_congr (fun j _ => hsw2 j)]
    change D_fl i + H_in i + X_fl i = X_fl i + H_in i + D_fl i; omega
  -- Symmetry sums `∑ H_in = ∑ H_out` and `∑ J_in = ∑ J_out`!
  have hH_eq : total (List.finRange (r3 + r1)) H_in = total (List.finRange (r3 + r1)) H_out := by
    dsimp only [H_in, H_out]; exact total_swap_lists _ _ _
  have hJ_eq : total (List.finRange (r3 + r1)) J_in = total (List.finRange (r3 + r1)) J_out := by
    dsimp only [J_in, J_out]; exact total_swap_lists _ _ _
  -- Balance at `vx`: `2 * ∑ X_fl ≤ C .vx + ∑ R_fl`!
  have hvx_bal : 2 * total (List.finRange (r3 + r1)) X_fl ≤ C .vx + total (List.finRange (r3 + r1)) R_fl := by
    have hb := hbal .vx
    have hout : total G.verts (fun w => y .vx w) = total (List.finRange (r3 + r1)) X_fl := by
      rw [lambda_total_eq]
      have h0 : y .vx .v0 = 0 := hy_zero_of_nadj .vx .v0 (by simp [G, LambdaTTF, lambdaAdjBool])
      have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => y .vx (.up j k))) = 0 :=
        total_zero_of_all_zero (fun j _ => total_zero_of_all_zero (fun k _ => hy_zero_of_nadj .vx _ (by simp [G, LambdaTTF, lambdaAdjBool])))
      have hmid : total (List.finRange (r3 + r1)) (fun i => y .vx (.mid i)) = 0 :=
        total_zero_of_all_zero (fun i _ => hy_zero_of_nadj .vx _ (by simp [G, LambdaTTF, lambdaAdjBool]))
      have hvx : y .vx .vx = 0 := hy_zero_of_nadj .vx .vx (by simp [G, LambdaTTF, lambdaAdjBool])
      have hbot := total_bot_eq_sum_groups (fun w => y .vx w)
      dsimp only [X_fl]; omega
    have hin : total G.verts (fun u => y u .vx) = total (List.finRange (r3 + r1)) R_fl := by
      rw [lambda_total_eq]
      have h0 : y .v0 .vx = 0 := hy_zero_of_nadj .v0 .vx (by simp [G, LambdaTTF, lambdaAdjBool])
      have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => y (.up j k) .vx)) = 0 :=
        total_zero_of_all_zero (fun j _ => total_zero_of_all_zero (fun k _ => hy_zero_of_nadj _ .vx (by simp [G, LambdaTTF, lambdaAdjBool])))
      have hmid : total (List.finRange (r3 + r1)) (fun i => y (.mid i) .vx) = 0 :=
        total_zero_of_all_zero (fun i _ => hy_zero_of_nadj _ .vx (by simp [G, LambdaTTF, lambdaAdjBool]))
      have hvx : y .vx .vx = 0 := hy_zero_of_nadj .vx .vx (by simp [G, LambdaTTF, lambdaAdjBool])
      have hbot := total_bot_eq_sum_groups (fun u => y u .vx)
      dsimp only [R_fl]; omega
    omega
  -- Balance at `mid i`: `2 * (V_fl i + J_out i + D_fl i) ≤ U i + J_in i + W_fl i`!
  have hmid_bal : ∀ i : Fin (r3 + r1), 2 * (V_fl i + J_out i + D_fl i) ≤ U i + J_in i + W_fl i := fun i => by
    have hb := hbal (.mid i)
    have hCi : C (.mid i) = 0 := hsupp (.mid i) (by simp [lambdaLayer])
    have hout : total G.verts (fun w => y (.mid i) w) = V_fl i + J_out i + D_fl i := by
      rw [lambda_total_eq]
      have h0 : y (.mid i) .v0 = 0 := hy_zero_of_nadj _ .v0 (by simp [G, LambdaTTF, lambdaAdjBool])
      have hvx : y (.mid i) .vx = 0 := hy_zero_of_nadj _ .vx (by simp [G, LambdaTTF, lambdaAdjBool])
      have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => y (.mid i) (.up j k))) = V_fl i := by
        simp only [V_fl, topVerts, total_flatMap, total_map]
      have hbot : total (List.finRange r3) (fun j => total (List.finRange 3) (fun t => y (.mid i) (.bot3 j t))) +
          total (List.finRange r1) (fun j => y (.mid i) (.bot1 j)) = D_fl i := by
        rw [total_bot_eq_sum_groups]
        have hc : total (List.finRange (r3 + r1)) (fun j => total (groupVerts j) (fun u => y (.mid i) u)) =
            total (List.finRange (r3 + r1)) (fun j => if j = i then D_fl i else 0) := by
          apply total_congr; intro j _
          by_cases h : j = i
          · subst h; simp [D_fl]
          · simp only [h, ↓reduceIte]
            exact total_zero_of_all_zero (fun u hu => hy_zero_of_nadj (.mid i) u (by
              unfold groupVerts at hu; split at hu
              · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
                intro heq; exact h (Fin.ext heq.symm)
              · simp only [List.mem_singleton] at hu; subst hu
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
                intro heq; exact h (Fin.ext (by omega))))
        rw [hc, total_ite_eq (List.nodup_finRange _) (List.mem_finRange i)]
      dsimp only [J_out]; omega
    have hin : total G.verts (fun u => y u (.mid i)) = W_fl i + J_in i + U i := by
      rw [lambda_total_eq]
      have h0 : y .v0 (.mid i) = 0 := hy_zero_of_nadj .v0 _ (by simp [G, LambdaTTF, lambdaAdjBool])
      have hvx : y .vx (.mid i) = 0 := hy_zero_of_nadj .vx _ (by simp [G, LambdaTTF, lambdaAdjBool])
      have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => y (.up j k) (.mid i))) = W_fl i := by
        simp only [W_fl, topVerts, total_flatMap, total_map]
      have hbot : total (List.finRange r3) (fun j => total (List.finRange 3) (fun t => y (.bot3 j t) (.mid i))) +
          total (List.finRange r1) (fun j => y (.bot1 j) (.mid i)) = U i := by
        have hbot := total_bot_eq_sum_groups (fun u => y u (.mid i))
        rw [hbot]
        have hc : total (List.finRange (r3 + r1)) (fun j => total (groupVerts j) (fun u => y u (.mid i))) =
            total (List.finRange (r3 + r1)) (fun j => if j = i then U i else 0) := by
          apply total_congr; intro j _
          by_cases h : j = i
          · subst h; simp [U]
          · simp only [h, ↓reduceIte]
            exact total_zero_of_all_zero (fun u hu => hy_zero_of_nadj u (.mid i) (by
              unfold groupVerts at hu; split at hu
              · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
                intro heq; exact h (Fin.ext heq.symm)
              · simp only [List.mem_singleton] at hu; subst hu
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]
                intro heq; exact h (Fin.ext (by omega))))
        rw [hc, total_ite_eq (List.nodup_finRange _) (List.mem_finRange i)]
      dsimp only [J_in]; omega
    omega
  -- Step 1 (Bottom cancellation): `∑ f_i (U_i) - ∑ D_i ≤ C .vx / 2`.
  have hstep1 : totalInt (List.finRange (r3 + r1)) (fun i => f i (U i)) -
      (total (List.finRange (r3 + r1)) D_fl : Int) ≤ ((C .vx / 2 : Nat) : Int) := by
    have hpt : ∀ i ∈ List.finRange (r3 + r1),
        f i (U i) + (H_out i : Int) + (R_fl i : Int) ≤ (X_fl i : Int) + (H_in i : Int) + (D_fl i : Int) := fun i _ => by
      have hlb := hgroup_lb y E hadj hbal i
      rw [hAi_eq i, hEi_eq i] at hlb
      have hs1 := (hslope i (U i) (H_out i + R_fl i)).1
      have hassoc : U i + (H_out i + R_fl i) = U i + H_out i + R_fl i := by omega
      rw [hassoc] at hs1; omega
    have hsum := totalInt_le (List.finRange (r3 + r1)) _ _ hpt
    rw [totalInt_add, totalInt_add, totalInt_add, totalInt_add] at hsum
    simp only [totalInt_ofNat] at hsum
    have hX_le : total (List.finRange (r3 + r1)) X_fl ≤ C .vx / 2 + total (List.finRange (r3 + r1)) R_fl := by omega
    omega
  -- Step 2 (Middle cancellation): `∑ f_i (2 V_i) - 2 ∑ W_i ≤ C .vx / 2`.
  have hstep2 : totalInt (List.finRange (r3 + r1)) (fun i => f i (2 * V_fl i)) -
      2 * (total (List.finRange (r3 + r1)) W_fl : Int) ≤ ((C .vx / 2 : Nat) : Int) := by
    have hpt : ∀ i ∈ List.finRange (r3 + r1),
        f i (2 * V_fl i) + 2 * (J_out i : Int) + 2 * (D_fl i : Int) - 2 * (J_in i : Int) - 2 * (W_fl i : Int) ≤
        f i (U i) := fun i _ => by
      have hm := hmid_bal i
      have h1 := (hslope i (U i) (J_in i + W_fl i)).2
      -- `f i (U + J_in + W) ≤ f i U + 2*(J_in + W)`.
      have h2 := (hslope i (2 * V_fl i) (2 * J_out i + 2 * D_fl i)).1
      -- `f i (2*V) + 2*J_out + 2*D ≤ f i (2*V + 2*J_out + 2*D)`.
      have h3 := (hslope i (2 * V_fl i + 2 * J_out i + 2 * D_fl i)
        ((U i + J_in i + W_fl i) - (2 * V_fl i + 2 * J_out i + 2 * D_fl i))).1
      have heq1 : 2 * V_fl i + (2 * J_out i + 2 * D_fl i) = 2 * V_fl i + 2 * J_out i + 2 * D_fl i := by omega
      have heq2 : 2 * V_fl i + 2 * J_out i + 2 * D_fl i + ((U i + J_in i + W_fl i) - (2 * V_fl i + 2 * J_out i + 2 * D_fl i)) =
          U i + (J_in i + W_fl i) := by omega
      rw [heq1] at h2; rw [heq2] at h3; omega
    have hsum := totalInt_le (List.finRange (r3 + r1)) _ _ hpt
    rw [totalInt_sub, totalInt_sub, totalInt_add, totalInt_add,
        totalInt_scale, totalInt_scale, totalInt_scale, totalInt_scale] at hsum
    simp only [totalInt_ofNat] at hsum
    omega
  -- Step 3 (Upper-layer weighting on `U_verts = .v0 :: topVerts`): `k * 2^(D - 3) + 2 * ∑ W_fl ≤ ∑ V_fl`!
  have hstep3 : k * 2 ^ (D - 3) + 2 * total (List.finRange (r3 + r1)) W_fl ≤
      total (List.finRange (r3 + r1)) V_fl := by
    let Uverts : List (LambdaVert D s r3 r1) := .v0 :: topVerts
    let wt : LambdaVert D s r3 r1 → Nat := fun v =>
      match v with
      | .v0 => 2 ^ (D - 3)
      | .up j _ => 2 ^ (D - 4 - j.val)
      | _ => 0
    -- For every `v ∈ Uverts`, `C v = 0`, and `wt v * E v + wt v * 2 * out(v) = wt v * in(v)`.
    have hU_bal : total Uverts (fun v => wt v * E v) +
        total Uverts (fun v => 2 * wt v * total G.verts (fun w => y v w)) =
        total Uverts (fun v => wt v * total G.verts (fun u => y u v)) := by
      rw [← total_add]
      apply total_congr; intro v hv
      have hCv : C v = 0 := hsupp v (by
        rcases List.mem_cons.mp hv with rfl | htop
        · simp [lambdaLayer]
        · rcases List.mem_flatMap.mp htop with ⟨j, _, hk⟩
          rcases List.mem_map.mp hk with ⟨_, _, rfl⟩
          simp [lambdaLayer]; omega)
      have hb := hbal v; rw [hCv, Nat.zero_add] at hb
      have hmul : wt v * (E v + 2 * total G.verts (fun w => y v w)) =
          wt v * total G.verts (fun u => y u v) := congrArg (wt v * ·) hb
      rw [Nat.mul_add] at hmul
      have hcomm : wt v * (2 * total G.verts (fun w => y v w)) = 2 * wt v * total G.verts (fun w => y v w) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (wt v) 2]
      omega
    -- Decompose `total G.verts` on `Uverts` (arcs either stay inside `Uverts` or cross `L_{D-3} ↔ L_{D-2}`).
    have hU_out : ∀ v ∈ Uverts, total G.verts (fun w => y v w) =
        total Uverts (fun w => y v w) + total (List.finRange (r3 + r1)) (fun i => y v (.mid i)) := fun v hv => by
      rw [lambda_total_eq]
      have hv_bot : ∀ w, (∃ i t, w = .bot3 i t) ∨ (∃ i, w = .bot1 i) ∨ w = .vx → y v w = 0 := fun w hw =>
        hy_zero_of_nadj v w (by
          rcases List.mem_cons.mp hv with rfl | htop
          · rcases hw with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [G, LambdaTTF, lambdaAdjBool]
          · rcases List.mem_flatMap.mp htop with ⟨_, _, hk⟩
            rcases List.mem_map.mp hk with ⟨_, _, rfl⟩
            rcases hw with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [G, LambdaTTF, lambdaAdjBool])
      have hb3 : total (List.finRange r3) (fun i => total (List.finRange 3) (fun t => y v (.bot3 i t))) = 0 :=
        total_zero_of_all_zero (fun i _ => total_zero_of_all_zero (fun t _ => hv_bot _ (Or.inl ⟨i, t, rfl⟩)))
      have hb1 : total (List.finRange r1) (fun i => y v (.bot1 i)) = 0 :=
        total_zero_of_all_zero (fun i _ => hv_bot _ (Or.inr (Or.inl ⟨i, rfl⟩)))
      have hvx : y v .vx = 0 := hv_bot .vx (Or.inr (Or.inr rfl))
      have htop_eq : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => y v (.up j k))) =
          total topVerts (fun w => y v w) := by simp only [topVerts, total_flatMap, total_map]
      simp only [Uverts, total_cons]; omega
    have hU_in : ∀ v ∈ Uverts, total G.verts (fun u => y u v) =
        total Uverts (fun u => y u v) + total (List.finRange (r3 + r1)) (fun i => y (.mid i) v) := fun v hv => by
      rw [lambda_total_eq]
      have hv_bot : ∀ u, (∃ i t, u = .bot3 i t) ∨ (∃ i, u = .bot1 i) ∨ u = .vx → y u v = 0 := fun u hu =>
        hy_zero_of_nadj u v (by
          rcases List.mem_cons.mp hv with rfl | htop
          · rcases hu with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [G, LambdaTTF, lambdaAdjBool]
          · rcases List.mem_flatMap.mp htop with ⟨_, _, hk⟩
            rcases List.mem_map.mp hk with ⟨_, _, rfl⟩
            rcases hu with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl <;> simp [G, LambdaTTF, lambdaAdjBool])
      have hb3 : total (List.finRange r3) (fun i => total (List.finRange 3) (fun t => y (.bot3 i t) v)) = 0 :=
        total_zero_of_all_zero (fun i _ => total_zero_of_all_zero (fun t _ => hv_bot _ (Or.inl ⟨i, t, rfl⟩)))
      have hb1 : total (List.finRange r1) (fun i => y (.bot1 i) v) = 0 :=
        total_zero_of_all_zero (fun i _ => hv_bot _ (Or.inr (Or.inl ⟨i, rfl⟩)))
      have hvx : y .vx v = 0 := hv_bot .vx (Or.inr (Or.inr rfl))
      have htop_eq : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => y (.up j k) v)) =
          total topVerts (fun u => y u v) := by simp only [topVerts, total_flatMap, total_map]
      simp only [Uverts, total_cons]; omega
    -- Internal arcs inside `Uverts` satisfy `wt w ≤ 2 * wt v` whenever `y v w > 0`!
    have hint_le : total Uverts (fun v => wt v * total Uverts (fun u => y u v)) ≤
        total Uverts (fun v => 2 * wt v * total Uverts (fun w => y v w)) := by
      have h1 : total Uverts (fun v => wt v * total Uverts (fun u => y u v)) =
          total Uverts (fun u => total Uverts (fun v => wt v * y u v)) := by
        rw [total_congr (fun v _ => (total_scale_left Uverts (wt v) (fun u => y u v)).symm)]
        exact total_swap_lists Uverts Uverts (fun v u => wt v * y u v)
      have h2 : total Uverts (fun u => 2 * wt u * total Uverts (fun v => y u v)) =
          total Uverts (fun u => total Uverts (fun v => 2 * wt u * y u v)) :=
        total_congr (fun u _ => (total_scale_left Uverts (2 * wt u) (fun v => y u v)).symm)
      rw [h1, h2]
      apply total_le_total; intro u hu
      apply total_le_total; intro v hv
      by_cases hy : y u v = 0
      · simp [hy]
      · have huv := hadj u v (by omega)
        have hwt_le : wt v ≤ 2 * wt u := by
          cases u with
          | v0 =>
            cases v with
            | v0 => simp [G, LambdaTTF, lambdaAdjBool] at huv
            | up j _ =>
              have hj0 : j.val = 0 := by simpa [G, LambdaTTF, lambdaAdjBool] using huv
              dsimp only [wt]; rw [hj0, Nat.sub_zero]
              have h1 : D - 3 = (D - 4) + 1 := by omega
              rw [h1, Nat.pow_succ]; omega
            | _ =>
              exfalso; rcases List.mem_cons.mp hv with hc | htop
              · cases hc
              · rcases List.mem_flatMap.mp htop with ⟨_, _, hk⟩
                rcases List.mem_map.mp hk with ⟨_, _, hc⟩; cases hc
          | up j1 _ =>
            cases v with
            | v0 =>
              have hj0 : j1.val = 0 := by simpa [G, LambdaTTF, lambdaAdjBool] using huv
              dsimp only [wt]; rw [hj0, Nat.sub_zero]
              have h1 : D - 3 = (D - 4) + 1 := by omega
              rw [h1, Nat.pow_succ]; omega
            | up j2 _ =>
              have hdiff : j1.val + 1 = j2.val ∨ j2.val + 1 = j1.val := by
                simpa [G, LambdaTTF, lambdaAdjBool] using huv
              dsimp only [wt]
              have hexp : D - 4 - j2.val ≤ (D - 4 - j1.val) + 1 := by omega
              calc 2 ^ (D - 4 - j2.val)
                  ≤ 2 ^ ((D - 4 - j1.val) + 1) := Nat.pow_le_pow_right (by omega) hexp
                _ = 2 * 2 ^ (D - 4 - j1.val) := by rw [Nat.pow_succ]; omega
            | _ =>
              exfalso; rcases List.mem_cons.mp hv with hc | htop
              · cases hc
              · rcases List.mem_flatMap.mp htop with ⟨_, _, hk⟩
                rcases List.mem_map.mp hk with ⟨_, _, hc⟩; cases hc
          | _ =>
            exfalso; rcases List.mem_cons.mp hu with hc | htop
            · cases hc
            · rcases List.mem_flatMap.mp htop with ⟨_, _, hk⟩
              rcases List.mem_map.mp hk with ⟨_, _, hc⟩; cases hc
        exact Nat.mul_le_mul_right (y u v) hwt_le
    -- Boundary arcs `Uverts → mid` and `mid → Uverts` ONLY exist when `wt v = 1` (`j = D - 4`)!
    have hbdry_out : total Uverts (fun v => 2 * wt v * total (List.finRange (r3 + r1)) (fun i => y v (.mid i))) =
        2 * total (List.finRange (r3 + r1)) W_fl := by
      have hpt : ∀ v ∈ Uverts, 2 * wt v * total (List.finRange (r3 + r1)) (fun i => y v (.mid i)) =
          2 * total (List.finRange (r3 + r1)) (fun i => y v (.mid i)) := fun v hv => by
        cases v with
        | v0 =>
          have hz : total (List.finRange (r3 + r1)) (fun i => y .v0 (.mid i)) = 0 :=
            total_zero_of_all_zero (fun i _ => hy_zero_of_nadj .v0 (.mid i) (by simp [G, LambdaTTF, lambdaAdjBool]))
          simp [hz]
        | up j k =>
          by_cases hlast : j.val + 1 = D - 3
          · have hwt1 : wt (.up j k) = 1 := by
              change 2 ^ (D - 4 - j.val) = 1
              have h0 : D - 4 - j.val = 0 := by omega
              rw [h0]
            rw [hwt1, Nat.mul_one]
          · have hz : total (List.finRange (r3 + r1)) (fun i => y (.up j k) (.mid i)) = 0 :=
              total_zero_of_all_zero (fun i _ => hy_zero_of_nadj _ (.mid i) (by
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; exact hlast))
            simp [hz]
        | _ =>
          exfalso; rcases List.mem_cons.mp hv with hc | htop
          · cases hc
          · rcases List.mem_flatMap.mp htop with ⟨_, _, hk⟩
            rcases List.mem_map.mp hk with ⟨_, _, hc⟩; cases hc
      rw [total_congr hpt, total_scale_left]
      congr 1
      simp only [Uverts, total_cons]
      have hz0 : total (List.finRange (r3 + r1)) (fun i => y .v0 (.mid i)) = 0 :=
        total_zero_of_all_zero (fun i _ => hy_zero_of_nadj .v0 (.mid i) (by simp [G, LambdaTTF, lambdaAdjBool]))
      rw [hz0, Nat.zero_add, total_swap_lists]
    have hbdry_in : total Uverts (fun v => wt v * total (List.finRange (r3 + r1)) (fun i => y (.mid i) v)) =
        total (List.finRange (r3 + r1)) V_fl := by
      have hpt : ∀ v ∈ Uverts, wt v * total (List.finRange (r3 + r1)) (fun i => y (.mid i) v) =
          total (List.finRange (r3 + r1)) (fun i => y (.mid i) v) := fun v hv => by
        cases v with
        | v0 =>
          have hz : total (List.finRange (r3 + r1)) (fun i => y (.mid i) .v0) = 0 :=
            total_zero_of_all_zero (fun i _ => hy_zero_of_nadj (.mid i) .v0 (by simp [G, LambdaTTF, lambdaAdjBool]))
          simp [hz]
        | up j k =>
          by_cases hlast : j.val + 1 = D - 3
          · have hwt1 : wt (.up j k) = 1 := by
              change 2 ^ (D - 4 - j.val) = 1
              have h0 : D - 4 - j.val = 0 := by omega
              rw [h0]
            rw [hwt1, Nat.one_mul]
          · have hz : total (List.finRange (r3 + r1)) (fun i => y (.mid i) (.up j k)) = 0 :=
              total_zero_of_all_zero (fun i _ => hy_zero_of_nadj (.mid i) _ (by
                simp only [G, LambdaTTF, lambdaAdjBool, decide_eq_true_eq]; exact hlast))
            simp [hz]
        | _ =>
          exfalso; rcases List.mem_cons.mp hv with hc | htop
          · cases hc
          · rcases List.mem_flatMap.mp htop with ⟨_, _, hk⟩
            rcases List.mem_map.mp hk with ⟨_, _, hc⟩; cases hc
      rw [total_congr hpt]
      simp only [Uverts, total_cons]
      have hz0 : total (List.finRange (r3 + r1)) (fun i => y (.mid i) .v0) = 0 :=
        total_zero_of_all_zero (fun i _ => hy_zero_of_nadj (.mid i) .v0 (by simp [G, LambdaTTF, lambdaAdjBool]))
      rw [hz0, Nat.zero_add, total_swap_lists]
    have hE_ge : k * 2 ^ (D - 3) ≤ total Uverts (fun v => wt v * E v) := by
      simp only [Uverts, total_cons, wt]
      have : 2 ^ (D - 3) * k ≤ 2 ^ (D - 3) * E .v0 := Nat.mul_le_mul_left _ hEv0
      rw [Nat.mul_comm] at this; omega
    have hsplit_out : total Uverts (fun v => 2 * wt v * total G.verts (fun w => y v w)) =
        total Uverts (fun v => 2 * wt v * total Uverts (fun w => y v w)) +
        total Uverts (fun v => 2 * wt v * total (List.finRange (r3 + r1)) (fun i => y v (.mid i))) := by
      rw [← total_add]; exact total_congr (fun v hv => by rw [hU_out v hv, Nat.mul_add])
    have hsplit_in : total Uverts (fun v => wt v * total G.verts (fun u => y u v)) =
        total Uverts (fun v => wt v * total Uverts (fun u => y u v)) +
        total Uverts (fun v => wt v * total (List.finRange (r3 + r1)) (fun i => y (.mid i) v)) := by
      rw [← total_add]; exact total_congr (fun v hv => by rw [hU_in v hv, Nat.mul_add])
    rw [hsplit_out, hsplit_in, hbdry_out, hbdry_in] at hU_bal
    omega
  -- Peel `2 * ∑ W_fl` off `V_fl` to get `V'` with `∑ V' ≥ k * 2^(D - 3)` and `∑ f_i(2 V'_i) ≤ C .vx / 2`!
  rcases peel_nat_budget (List.finRange (r3 + r1)) (List.nodup_finRange _) V_fl
    (2 * total (List.finRange (r3 + r1)) W_fl) (by omega) with ⟨V', hV'le, hV'sum⟩
  refine ⟨V', by omega, ?_⟩
  have hdiff : ∀ i ∈ List.finRange (r3 + r1),
      f i (2 * V' i) + 2 * ((V_fl i - V' i : Nat) : Int) ≤ f i (2 * V_fl i) := fun i hi => by
    have hle := hV'le i hi
    have hs := (hslope i (2 * V' i) (2 * (V_fl i - V' i))).1
    have heq : 2 * V' i + 2 * (V_fl i - V' i) = 2 * V_fl i := by omega
    rw [heq] at hs; omega
  have hsum_diff := totalInt_le (List.finRange (r3 + r1)) _ _ hdiff
  rw [totalInt_add, totalInt_scale] at hsum_diff
  simp only [totalInt_ofNat] at hsum_diff
  have htot_sub : total (List.finRange (r3 + r1)) (fun i => V_fl i - V' i) = 2 * total (List.finRange (r3 + r1)) W_fl := by
    have hadd : total (List.finRange (r3 + r1)) V' + total (List.finRange (r3 + r1)) (fun i => V_fl i - V' i) =
        total (List.finRange (r3 + r1)) V_fl := by
      rw [← total_add]; exact total_congr (fun i hi => by have := hV'le i hi; omega)
    omega
  omega

/-! ### Exact Odd-2PP Failure Envelope & High-Connectivity / Defect / Truncated Failures -/

/-- Test board `B_{q, S} = 1_{L_{D-1} \ S} + 2 * 1_S + (2q + 1) e_{vx}` for a subset `S : V → Bool`. -/
def lambdaBqS {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (q : Nat) (S : LambdaVert D s r3 r1 → Bool) : Board (LambdaVert D s r3 r1)
  | .bot3 i t => if S (.bot3 i t) then 2 else 1
  | .bot1 i => if S (.bot1 i) then 2 else 1
  | .vx => 2 * q + 1
  | _ => 0

def botSetSize {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (S : LambdaVert D s r3 r1 → Bool) : Nat :=
  total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (fun v => if S v then 1 else 0))

private theorem botSetSize_false {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} :
    botSetSize (D := D) (s := s) (r3 := r3) (r1 := r1) (fun _ => false) = 0 :=
  total_zero_of_all_zero (fun _ _ => total_zero_of_all_zero (fun _ _ => rfl))

/-- Convex slope function `φ_c(a) = max(a, 2a - c)` shifted by `e`. -/
private def phiShift (c e a : Nat) : Int :=
  max (a : Int) (2 * (a : Int) - (c : Int)) - (e : Int)

private theorem phiShift_slope (c e a δ : Nat) :
    (δ : Int) ≤ phiShift c e (a + δ) - phiShift c e a ∧
    phiShift c e (a + δ) - phiShift c e a ≤ 2 * (δ : Int) := by
  unfold phiShift; omega

/-- **Single-Delivery Threshold:** On `Λ_D^{ttf}(s; m, m - t)` (`m = 2^(D-3)`, `t ≤ m`),
    for every `S` and `2m ≤ q ≤ 5m - 1 - |S|`, `B_{q, S}` delivers `1` to `v_0` and fails `2`-delivery! -/
theorem thm_lambda_single_delivery_bound (D t : Nat) (s : Fin (D - 3) → Nat)
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (_ht : t ≤ 2 ^ (D - 3))
    (q : Nat) (S : LambdaVert D s (2 ^ (D - 3)) (2 ^ (D - 3) - t) → Bool)
    (hq_lo : 2 * 2 ^ (D - 3) ≤ q)
    (hq_hi : q + botSetSize S ≤ 5 * 2 ^ (D - 3) - 1) :
    let G := LambdaTTF D s (2 ^ (D - 3)) (2 ^ (D - 3) - t)
    Delivers G (lambdaBqS q S) .v0 1 ∧ ¬ Delivers G (lambdaBqS q S) .v0 2 := by
  let m := 2 ^ (D - 3)
  let G := LambdaTTF D s m (m - t)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  constructor
  · -- Upper delivery (`h_{v0}(B_{q, S}) ≥ 1`): activate the `m` size-3 groups using `2m ≤ q` pairs from `vx`!
    apply Classical.byContradiction; intro havoid
    let I : List (Fin (m + (m - t))) := (List.finRange m).map (fun i : Fin m => ⟨i.val, by omega⟩)
    have hI_nd : I.Nodup := nodup_map_inj (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this)) (List.nodup_finRange m)
    have hI_len : I.length = m := by simp [I]
    have hReq_le : upperReq (lambdaBqS q S) (D - 3) (Nat.le_refl _) ≤ m :=
      (lemma_2_1_delivery hD hs (lambdaBqS q S) havoid (D - 3) (Nat.le_refl _)).2.1
    have hlt := lambda_win_of_bottom_activate hD hs (lambdaBqS q S) havoid I hI_nd (by omega)
    have hI_cost : total I (fun i =>
        let r := 2 - lambdaBqS q S (.mid i) % 2
        r + (r - grpPairs (lambdaBqS q S) i - grpOdds (lambdaBqS q S) i)) ≤ 2 * m := by
      simp only [I, total_map]
      have hle := total_le_on (List.finRange m) _ (fun _ => 2) (fun i _ => by
        change (2 - lambdaBqS q S (.mid ⟨i.val, by omega⟩) % 2) +
          ((2 - lambdaBqS q S (.mid ⟨i.val, by omega⟩) % 2) -
            grpPairs (lambdaBqS q S) ⟨i.val, by omega⟩ - grpOdds (lambdaBqS q S) ⟨i.val, by omega⟩) ≤ 2
        have hmid : lambdaBqS q S (.mid ⟨i.val, by omega⟩) = 0 := rfl
        rw [hmid]
        have hpo : 3 ≤ 2 * grpPairs (lambdaBqS q S) ⟨i.val, by omega⟩ + grpOdds (lambdaBqS q S) ⟨i.val, by omega⟩ := by
          unfold grpPairs grpOdds groupVerts
          have hilt : i.val < 2 ^ (D - 3) := i.isLt
          dsimp only [m] at *
          simp only [hilt, ↓reduceDIte, total_map]
          rw [← total_scale_left, ← total_add]
          have h3 := total_le_on (List.finRange 3) (fun _ => 1)
            (fun x => 2 * (lambdaBqS q S (.bot3 i x) / 2) + lambdaBqS q S (.bot3 i x) % 2)
            (fun x _ => by dsimp only [lambdaBqS]; split <;> omega)
          rw [total_const_list, List.length_finRange] at h3
          simpa using h3
        omega)
      rw [total_const_list, List.length_finRange] at hle; omega
    have hpool_ge : q ≤ botPool (lambdaBqS q S) := by
      unfold botPool; dsimp only [lambdaBqS]; omega
    dsimp only [m] at *; omega
  · -- Lower obstruction (`¬ Delivers G (lambdaBqS q S) .v0 2`): apply convex-slope flow reduction!
    intro hdel2
    let eGrp : Fin (m + (m - t)) → Nat := fun i => total (groupVerts i) (fun v => if S v then 1 else 0)
    let cGrp : Fin (m + (m - t)) → Nat := fun i => if i.val < m then 3 else 1
    let f : Fin (m + (m - t)) → Nat → Int := fun i a => phiShift (cGrp i) (eGrp i) a
    have hsupp : ∀ v : LambdaVert D s m (m - t), lambdaLayer v ≤ D - 2 → lambdaBqS q S v = 0 := fun v hv => by
      cases v with
      | v0 | up _ _ | mid _ => rfl
      | bot3 _ _ | bot1 _ | vx => simp [lambdaLayer] at hv; omega
    have hgrp_lb : ∀ (y : LambdaVert D s m (m - t) → LambdaVert D s m (m - t) → Nat)
        (E : Board (LambdaVert D s m (m - t))),
        (∀ u v, 0 < y u v → G.adj u v) →
        (∀ v, E v + 2 * total G.verts (fun w => y v w) = lambdaBqS q S v + total G.verts (fun u => y u v)) →
        ∀ i : Fin (m + (m - t)),
          f i (total (groupVerts i) (fun u => total G.verts (fun w => y u w))) ≤
          (total (groupVerts i) (fun u => total G.verts (fun w => y w u)) : Int) := by
      intro y E _ hbal i
      have hCval : ∀ u ∈ groupVerts i, lambdaBqS q S u = 1 + (if S u then 1 else 0) := fun u hu => by
        unfold groupVerts at hu; split at hu
        · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; dsimp only [lambdaBqS]; split <;> omega
        · simp only [List.mem_singleton] at hu; subst hu; dsimp only [lambdaBqS]; split <;> omega
      have hlen_grp : (groupVerts (D := D) (s := s) (r3 := m) (r1 := m - t) i).length = cGrp i := by
        unfold groupVerts cGrp; split <;> simp
      have hlb1 : total (groupVerts i) (fun u => total G.verts (fun w => y u w)) ≤
          total (groupVerts i) (fun u => total G.verts (fun w => y w u)) + eGrp i := by
        dsimp only [eGrp]; rw [← total_add]
        apply total_le_total; intro u hu
        have hb := hbal u; have hc := hCval u hu; omega
      have hlb2 : 2 * total (groupVerts i) (fun u => total G.verts (fun w => y u w)) ≤
          total (groupVerts i) (fun u => total G.verts (fun w => y w u)) + cGrp i + eGrp i := by
        rw [← total_scale_left]
        have hc_sum : total (groupVerts i) (lambdaBqS q S) = cGrp i + eGrp i := by
          rw [total_congr hCval, total_add, total_const_list, hlen_grp]
          dsimp only [eGrp]; omega
        have hsum : total (groupVerts i) (fun u => 2 * total G.verts (fun w => y u w)) ≤
            total (groupVerts i) (fun u => lambdaBqS q S u + total G.verts (fun w => y w u)) :=
          total_le_on (groupVerts i) _ _ (fun u _ => by have hb := hbal u; omega)
        rw [total_add, hc_sum] at hsum; omega
      dsimp only [f, phiShift]; omega
    rcases lemma_2_3_convex_slope_flow hD (lambdaBqS q S) hsupp f
      (fun i a δ => phiShift_slope (cGrp i) (eGrp i) a δ) hgrp_lb hdel2 with ⟨V', hV'sum, hV'cost⟩
    -- Marginal-cost bound: `phiShift c e (2 v) ≥ 3 v - (if c = 3 then 1 else 0) - e`!
    -- More sharply: for `c = 3`, `max(2v, 4v - 3) ≥ 3v - 1`; for `c = 1`, `max(2v, 4v - 1) ≥ 3v`!
    have hpt_cost : ∀ i ∈ List.finRange (m + (m - t)),
        3 * (V' i : Int) - (if i.val < m then (1 : Int) else 0) - (eGrp i : Int) ≤ f i (2 * V' i) := fun i _ => by
      dsimp only [f, phiShift, cGrp]
      by_cases h : i.val < m <;> simp only [h, ↓reduceIte] <;> omega
    have hsum_lb := totalInt_le (List.finRange (m + (m - t))) _ _ hpt_cost
    rw [totalInt_sub, totalInt_sub, totalInt_scale] at hsum_lb
    simp only [totalInt_ofNat] at hsum_lb
    have hcnt3 : totalInt (List.finRange (m + (m - t))) (fun i : Fin (m + (m - t)) => if i.val < m then (1 : Int) else 0) = (m : Int) := by
      have hnat : total (List.finRange (m + (m - t))) (fun i : Fin (m + (m - t)) => if i.val < m then 1 else 0) = m := by
        rw [total_finRange_add m (m - t)]
        have h1 : total (List.finRange m) (fun x : Fin m => if x.val < m then 1 else 0) = m := by
          have hc1 : total (List.finRange m) (fun x : Fin m => if x.val < m then 1 else 0) =
              total (List.finRange m) (fun _ => 1) := total_congr (fun x _ => by simp [x.isLt])
          rw [hc1, total_const_list, List.length_finRange]; omega
        have h2 : total (List.finRange (m - t)) (fun x : Fin (m - t) => if m + x.val < m then 1 else 0) = 0 :=
          total_zero_of_all_zero (fun x _ => by simp [show ¬ (m + x.val < m) by omega])
        have hcon1 : total (List.finRange m) (fun x : Fin m => if (⟨x.val, by omega⟩ : Fin (m + (m - t))).val < m then 1 else 0) =
            total (List.finRange m) (fun x : Fin m => if x.val < m then 1 else 0) := rfl
        have hcon2 : total (List.finRange (m - t)) (fun x : Fin (m - t) => if (⟨m + x.val, by omega⟩ : Fin (m + (m - t))).val < m then 1 else 0) =
            total (List.finRange (m - t)) (fun x : Fin (m - t) => if m + x.val < m then 1 else 0) := rfl
        rw [hcon1, hcon2, h1, h2]; omega
      have hc : totalInt (List.finRange (m + (m - t))) (fun i : Fin (m + (m - t)) => if i.val < m then (1 : Int) else 0) =
          (total (List.finRange (m + (m - t))) (fun i : Fin (m + (m - t)) => if i.val < m then 1 else 0) : Int) := by
        rw [← totalInt_ofNat]; exact totalInt_congr (fun i _ => by split <;> rfl)
      rw [hc, hnat]
    have he_eq : total (List.finRange (m + (m - t))) eGrp = botSetSize S := rfl
    have hvx_div : (lambdaBqS q S .vx) / 2 = q := by dsimp only [lambdaBqS]; omega
    rw [hvx_div] at hV'cost
    dsimp only [m] at *; omega

/-- Mass and odd count of `lambdaBqS q S` on `Λ_D^{ttf}(s; r3, r1)`. -/
theorem lambdaBqS_mass_and_odd {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat}
    (q : Nat) (S : LambdaVert D s r3 r1 → Bool) :
    mass (LambdaTTF D s r3 r1) (lambdaBqS q S) = 3 * r3 + r1 + botSetSize S + (2 * q + 1) ∧
    oddCount (LambdaTTF D s r3 r1) (lambdaBqS q S) + botSetSize S = 3 * r3 + r1 + 1 := by
  have hlen_all : total (List.finRange (r3 + r1)) (fun i => (groupVerts (D := D) (s := s) (r3 := r3) (r1 := r1) i).length) =
      3 * r3 + r1 := by
    have h1 := total_bot_eq_sum_groups (D := D) (s := s) (r3 := r3) (r1 := r1) (fun _ => 1)
    have h2 : total (List.finRange (r3 + r1)) (fun i => total (groupVerts (D := D) (s := s) (r3 := r3) (r1 := r1) i) (fun _ => 1)) =
        total (List.finRange (r3 + r1)) (fun i => (groupVerts (D := D) (s := s) (r3 := r3) (r1 := r1) i).length) :=
      total_congr (fun i _ => by rw [total_const_list]; omega)
    rw [h2] at h1
    simp only [total_const_list, List.length_finRange] at h1; omega
  constructor
  · unfold mass; rw [lambda_total_eq]
    have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => lambdaBqS q S (.up j k))) = 0 :=
      total_zero_of_all_zero (fun j _ => total_zero_of_all_zero (fun _ _ => rfl))
    have hmid : total (List.finRange (r3 + r1)) (fun i => lambdaBqS q S (.mid i)) = 0 :=
      total_zero_of_all_zero (fun _ _ => rfl)
    have hbot := total_bot_eq_sum_groups (lambdaBqS q S)
    have hgrp : total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (lambdaBqS q S)) =
        3 * r3 + r1 + botSetSize S := by
      have hpt : ∀ i ∈ List.finRange (r3 + r1),
          total (groupVerts i) (lambdaBqS q S) =
          (groupVerts i).length + total (groupVerts i) (fun v => if S v then 1 else 0) := fun i _ => by
        rw [← Nat.mul_one (groupVerts i).length, ← total_const_list _ 1, ← total_add]
        apply total_congr; intro v hv
        unfold groupVerts at hv; split at hv
        · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; dsimp only [lambdaBqS]; split <;> omega
        · simp only [List.mem_singleton] at hv; subst hv; dsimp only [lambdaBqS]; split <;> omega
      rw [total_congr hpt, total_add, hlen_all]; rfl
    dsimp only [lambdaBqS] at *; omega
  · unfold oddCount; rw [filter_len_eq_total_prop, lambda_total_eq]
    have h0 : (if lambdaBqS q S .v0 % 2 = 1 then 1 else 0) = 0 := rfl
    have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j))
        (fun k => if lambdaBqS q S (.up j k) % 2 = 1 then 1 else 0)) = 0 :=
      total_zero_of_all_zero (fun j _ => total_zero_of_all_zero (fun _ _ => rfl))
    have hmid : total (List.finRange (r3 + r1)) (fun i => if lambdaBqS q S (.mid i) % 2 = 1 then 1 else 0) = 0 :=
      total_zero_of_all_zero (fun _ _ => rfl)
    have hvx : (if lambdaBqS q S .vx % 2 = 1 then 1 else 0) = 1 := by
      have : (2 * q + 1) % 2 = 1 := by omega
      change (if (2 * q + 1) % 2 = 1 then 1 else 0) = 1
      simp [this]
    have hbot := total_bot_eq_sum_groups (fun v : LambdaVert D s r3 r1 => if lambdaBqS q S v % 2 = 1 then 1 else 0)
    have hgrp : total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (fun v => if lambdaBqS q S v % 2 = 1 then 1 else 0)) +
        botSetSize S = 3 * r3 + r1 := by
      unfold botSetSize; rw [← total_add]
      have hpt : ∀ i ∈ List.finRange (r3 + r1),
          total (groupVerts i) (fun v => if lambdaBqS q S v % 2 = 1 then 1 else 0) +
          total (groupVerts i) (fun v => if S v then 1 else 0) = (groupVerts i).length := fun i _ => by
        rw [← total_add, ← Nat.mul_one (groupVerts i).length, ← total_const_list _ 1]
        apply total_congr; intro v hv
        unfold groupVerts at hv; split at hv
        · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; dsimp only [lambdaBqS]; split <;> decide
        · simp only [List.mem_singleton] at hv; subst hv; dsimp only [lambdaBqS]; split <;> decide
      rw [total_congr hpt, hlen_all]
    omega

/-- **Odd-2PP Failure Envelope & Odd-3PP Boundary:**
    1. **Unbounded `κ = Θ(2^D/D)` Class-0 TTF odd-2PP & 2PP failures:** for every `D ≥ 4` and
       every `κ ≥ 2` with `2^(D-2) - 2 ≤ (D - 3) * κ ≤ 3 * 2^(D-3) - 3` and `κ ≤ 2^(D-2)`,
       `LambdaCanon D (fun _ => κ)` is TTF, `κ`-connected, Class-0 at `v_0`, and fails rooted odd-2PP & 2PP.
    2. **Unbounded `δ_odd = n/4`:** on `LambdaStd D` (`n = 2^D`), `B_max` has
       `|B_max| + o(B_max) - 2 n = 2^(D - 2) = n / 4` (ratio `9/8`, staying below Odd-3PP `3 n`).
    3. **`> n/2` blocked vertices + `2^(D-2) - 1` pebbles needed at `x`:** on `LambdaStd D`,
       `B_min` (`q = 4m`) is an odd-2PP failure blocking EVERY vertex `u ∈ L_{D-1} ∪ {vx}`
       (`2^(D-1) + 1` vertices) and still failing 2-delivery after adding `2^(D-2) - 2` pebbles at `vx`.
    4. **Unbounded `e_+ = n/8 - 1`:** for any `S ⊆ L_{D-1}` of size `e_+ ≤ 2^(D-3) - 1`,
       `B_{5m - 1 - e_+, S}` is an odd-2PP failure on `LambdaStd D` with `evenPileCount = e_+`.
    5. **Unbounded non-Class-0 excess `Δ = 2t`:** on `LambdaTrunc D t` (`1 ≤ t ≤ 2^(D-3) - 1`),
       `π(v_0) - |V| = 2t` and `B_max` is a rooted odd-2PP failure with `δ_odd = 2^(D-2) - 2t ≥ 2`. -/
theorem thm_lambda_high_conn_odd2pp_failure (D κ : Nat) (hD : 4 ≤ D) (hκ2 : 2 ≤ κ)
    (hlo : 2 ^ (D - 2) - 2 ≤ (D - 3) * κ)
    (hhi : (D - 3) * κ ≤ 3 * 2 ^ (D - 3) - 3)
    (hmid : κ ≤ 2 ^ (D - 2)) :
    let G := LambdaCanon D (fun _ => κ)
    IsTrueTwinFree G ∧
    IsKConnected G κ ∧
    HasExactRootedPrice G .v0 1 G.order ∧
    IsOdd2PPFailure G .v0 G.order (lambdaBqS (5 * 2 ^ (D - 3) - 1) (fun _ => false)) := by
  let m := 2 ^ (D - 3)
  let G := LambdaCanon D (fun _ => κ)
  have hm_ge2 : 2 ≤ m := by
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ D - 3); simpa [m] using this
  have h2m : 2 ^ (D - 2) = 2 * m := by
    calc 2 ^ (D - 2) = 2 ^ ((D - 3) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * m := by rw [Nat.pow_succ]; dsimp only [m]; omega
  have hkap_eq : lambdaKappa D (fun _ => κ) m m = κ := by
    unfold lambdaKappa
    have haux : ∀ (l : List (Fin (D - 3))) (init : Nat), l ≠ [] → κ ≤ init →
        l.foldl (fun acc _ => min acc κ) init = κ := by
      intro l; induction l with
      | nil => intro _ h; exact absurd rfl h
      | cons a t ih =>
        intro init _ hle; simp only [List.foldl_cons, Nat.min_eq_right hle]
        cases t with
        | nil => rfl
        | cons b t' => exact ih κ (by simp) (Nat.le_refl κ)
    have hne : List.finRange (D - 3) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    exact haux (List.finRange (D - 3)) (m + m) hne (by omega)
  have hord : G.order = 2 + (D - 3) * κ + 6 * m := by
    unfold G LambdaCanon; rw [lambda_order]; unfold sumUp
    rw [total_const_list, List.length_finRange]; omega
  have hmo := lambdaBqS_mass_and_odd (D := D) (s := fun _ => κ) (r3 := m) (r1 := m) (5 * m - 1) (fun _ => false)
  have hh1 := (thm_lambda_single_delivery_bound D 0 (fun _ => κ) hD (fun _ => hκ2) (by omega)
    (5 * m - 1) (fun _ => false) (by omega) (by rw [botSetSize_false]; omega)).2
  refine ⟨lambda_true_twin_free D (fun _ => κ) m m hD (fun _ => hκ2) (by omega) (by omega),
    ?_, thm_lambda_canon_class0 D (fun _ => κ) hD (fun _ => hκ2) (uniform_width_starCond D κ hD hlo),
    ?_, ?_⟩
  · have := (lambda_kappa_eq_min D (fun _ => κ) m m hD (fun _ => hκ2) (by omega) (by omega)).1
    rwa [hkap_eq] at this
  · simpa [G, LambdaCanon, m] using hh1
  · rw [botSetSize_false] at hmo
    change 2 * G.order + 1 ≤ mass (LambdaTTF D (fun _ => κ) m m) (lambdaBqS (5 * m - 1) (fun _ => false)) +
      oddCount (LambdaTTF D (fun _ => κ) m m) (lambdaBqS (5 * m - 1) (fun _ => false))
    omega

theorem thm_lambda_linear_odd_defect (D : Nat) (hD : 4 ≤ D) :
    let m := 2 ^ (D - 3)
    let G := LambdaStd D
    let Bmax := lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (5 * m - 1) (fun _ => false)
    let Bmin := lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (4 * m) (fun _ => false)
    -- Part 1: linear odd defect + Odd-3PP boundary:
    (IsOdd2PPFailure G .v0 (2 ^ D) Bmax ∧
     mass G Bmax + oddCount G Bmax = 2 * (2 ^ D) + 2 ^ (D - 2) ∧
     mass G Bmax + oddCount G Bmax < 3 * (2 ^ D)) ∧
    -- Part 2: `B_min` blocks every vertex of `L_{D-1} ∪ {vx}` AND resists `2^(D-2) - 2` extra pebbles at `vx`!
    (IsOdd2PPFailure G .v0 (2 ^ D) Bmin ∧
     (∀ u : LambdaVert D (stdWidths D) m m, D - 1 ≤ lambdaLayer u → ¬ repairSet1 G .v0 Bmin u) ∧
     (∀ r ≤ 2 ^ (D - 2) - 2, ¬ Delivers G (addBoard Bmin (single .vx r)) .v0 2)) ∧
    -- Part 3: every `S ⊆ L_{D-1}` of size `e_+ ≤ m - 1` yields an odd-2PP failure with `evenPileCount = e_+`!
    (∀ S : LambdaVert D (stdWidths D) m m → Bool,
      botSetSize S ≤ m - 1 →
      let B := lambdaBqS (5 * m - 1 - botSetSize S) S
      IsOdd2PPFailure G .v0 (2 ^ D) B ∧ evenPileCount G B = botSetSize S) := by
  intro m G Bmax Bmin
  have hm_ge2 : 2 ≤ m := by
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ D - 3); simpa [m] using this
  have hs : ∀ j : Fin (D - 3), 2 ≤ stdWidths D j := fun j => by
    unfold stdWidths
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ j.val + 1)
    simpa using this
  have h2m : 2 ^ (D - 2) = 2 * m := by
    calc 2 ^ (D - 2) = 2 ^ ((D - 3) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * m := by rw [Nat.pow_succ]; dsimp only [m]; omega
  have h8m : 2 ^ D = 8 * m := by
    calc 2 ^ D = 2 ^ ((D - 3) + 3) := congrArg (2 ^ ·) (by omega)
      _ = 8 * m := by rw [Nat.pow_add]; dsimp only [m]; omega
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: linear odd defect + Odd-3PP boundary
    have hmo := lambdaBqS_mass_and_odd (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (5 * m - 1) (fun _ => false)
    have hh := (thm_lambda_single_delivery_bound D 0 (stdWidths D) hD hs (by omega) (5 * m - 1) (fun _ => false)
      (by omega) (by rw [botSetSize_false]; omega)).2
    rw [botSetSize_false] at hmo
    have hGeq : mass G Bmax = mass (LambdaTTF D (stdWidths D) m m) (lambdaBqS (5 * m - 1) (fun _ => false)) ∧
        oddCount G Bmax = oddCount (LambdaTTF D (stdWidths D) m m) (lambdaBqS (5 * m - 1) (fun _ => false)) := ⟨rfl, rfl⟩
    refine ⟨⟨by simpa [G, LambdaStd, LambdaCanon, Bmax, m] using hh, by omega⟩, by omega, by omega⟩
  · -- Part 2: `Bmin` blocks every vertex of `L_{D-1} ∪ {vx}` and `Bmin + r e_{vx}` fails for `r ≤ 2m - 2`!
    have hmo := lambdaBqS_mass_and_odd (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (4 * m) (fun _ => false)
    have hh := (thm_lambda_single_delivery_bound D 0 (stdWidths D) hD hs (by omega) (4 * m) (fun _ => false)
      (by omega) (by rw [botSetSize_false]; omega)).2
    rw [botSetSize_false] at hmo
    have hGeq : mass G Bmin = mass (LambdaTTF D (stdWidths D) m m) (lambdaBqS (4 * m) (fun _ => false)) ∧
        oddCount G Bmin = oddCount (LambdaTTF D (stdWidths D) m m) (lambdaBqS (4 * m) (fun _ => false)) := ⟨rfl, rfl⟩
    refine ⟨⟨by simpa [G, LambdaStd, LambdaCanon, Bmin, m] using hh, by omega⟩, ?_, ?_⟩
    · intro u hu hrep
      cases u with
      | v0 | up _ _ | mid _ => simp [lambdaLayer] at hu; omega
      | vx =>
        -- `Bmin + e_{vx} ≤ B_{4m + 1, ∅}`, and `4m + 1 ≤ 5m - 1` since `m ≥ 2`!
        have hle : leBoard (addBoard Bmin (single .vx 1))
            (lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (4 * m + 1) (fun _ => false)) := fun v => by
          cases v <;> simp [addBoard, Bmin, lambdaBqS, single] <;> omega
        have hh' : ¬ Delivers G (lambdaBqS (4 * m + 1) (fun _ => false)) .v0 2 :=
          (thm_lambda_single_delivery_bound D 0 (stdWidths D) hD hs (by omega) (4 * m + 1) (fun _ => false)
            (by omega) (by rw [botSetSize_false]; omega)).2
        exact hh' (delivers_mono G hle hrep)
      | bot3 i t =>
        let Su : LambdaVert D (stdWidths D) m m → Bool := fun v => decide (v = .bot3 i t)
        have hSu_sz : botSetSize Su = 1 := by
          unfold botSetSize
          have h1 := total_bot_eq_sum_groups (fun v : LambdaVert D (stdWidths D) m m => if Su v then 1 else 0)
          rw [← h1]
          have hbot1_z : total (List.finRange m) (fun j => if Su (.bot1 j) then 1 else 0) = 0 :=
            total_zero_of_all_zero (fun _ _ => by simp [Su])
          have hbot3_1 : total (List.finRange m) (fun j => total (List.finRange 3) (fun x => if Su (.bot3 j x) then 1 else 0)) = 1 := by
            have hc : total (List.finRange m) (fun j => total (List.finRange 3) (fun x => if Su (.bot3 j x) then 1 else 0)) =
                total (List.finRange m) (fun j => if j = i then 1 else 0) := by
              apply total_congr; intro j _
              by_cases h : j = i
              · subst h; simp only [↓reduceIte]
                have hc2 : total (List.finRange 3) (fun x => if Su (.bot3 j x) then 1 else 0) =
                    total (List.finRange 3) (fun x => if x = t then 1 else 0) :=
                  total_congr (fun x _ => by simp [Su])
                rw [hc2, total_ite_eq (List.nodup_finRange 3) (List.mem_finRange t) 1]
              · simp only [h, ↓reduceIte]
                exact total_zero_of_all_zero (fun x _ => by
                  have hne : LambdaVert.bot3 (D := D) (s := stdWidths D) (r3 := m) (r1 := m) j x ≠ .bot3 i t :=
                    fun heq => h (by injection heq)
                  simp [Su, hne])
            rw [hc, total_ite_eq (List.nodup_finRange m) (List.mem_finRange i) 1]
          omega
        have hle : leBoard (addBoard Bmin (single (.bot3 i t) 1)) (lambdaBqS (4 * m) Su) := fun v => by
          cases v with
          | bot3 j x =>
            dsimp only [addBoard, Bmin, lambdaBqS, single, Su]
            by_cases h : LambdaVert.bot3 (D := D) (s := stdWidths D) (r3 := m) (r1 := m) j x = .bot3 i t <;> simp [h]
          | _ => simp [addBoard, Bmin, lambdaBqS, single, Su]; try omega
        have hh' : ¬ Delivers G (lambdaBqS (4 * m) Su) .v0 2 :=
          (thm_lambda_single_delivery_bound D 0 (stdWidths D) hD hs (by omega) (4 * m) Su
            (by omega) (by rw [hSu_sz]; omega)).2
        exact hh' (delivers_mono G hle hrep)
      | bot1 i =>
        let Su : LambdaVert D (stdWidths D) m m → Bool := fun v => decide (v = .bot1 i)
        have hSu_sz : botSetSize Su = 1 := by
          unfold botSetSize
          have h1 := total_bot_eq_sum_groups (fun v : LambdaVert D (stdWidths D) m m => if Su v then 1 else 0)
          rw [← h1]
          have hbot3_z : total (List.finRange m) (fun j => total (List.finRange 3) (fun x => if Su (.bot3 j x) then 1 else 0)) = 0 :=
            total_zero_of_all_zero (fun _ _ => total_zero_of_all_zero (fun _ _ => by simp [Su]))
          have hbot1_1 : total (List.finRange m) (fun j => if Su (.bot1 j) then 1 else 0) = 1 := by
            have hc : total (List.finRange m) (fun j => if Su (.bot1 j) then 1 else 0) =
                total (List.finRange m) (fun j => if j = i then 1 else 0) :=
              total_congr (fun j _ => by simp [Su])
            rw [hc, total_ite_eq (List.nodup_finRange m) (List.mem_finRange i) 1]
          omega
        have hle : leBoard (addBoard Bmin (single (.bot1 i) 1)) (lambdaBqS (4 * m) Su) := fun v => by
          cases v with
          | bot1 j =>
            dsimp only [addBoard, Bmin, lambdaBqS, single, Su]
            by_cases h : LambdaVert.bot1 (D := D) (s := stdWidths D) (r3 := m) (r1 := m) j = .bot1 i <;> simp [h]
          | _ => simp [addBoard, Bmin, lambdaBqS, single, Su]; try omega
        have hh' : ¬ Delivers G (lambdaBqS (4 * m) Su) .v0 2 :=
          (thm_lambda_single_delivery_bound D 0 (stdWidths D) hD hs (by omega) (4 * m) Su
            (by omega) (by rw [hSu_sz]; omega)).2
        exact hh' (delivers_mono G hle hrep)
    · intro r hr hdel
      have hle : leBoard (addBoard Bmin (single .vx r)) Bmax := fun v => by
        cases v <;> simp [addBoard, Bmin, Bmax, lambdaBqS, single] <;> omega
      have hh' : ¬ Delivers G Bmax .v0 2 :=
        (thm_lambda_single_delivery_bound D 0 (stdWidths D) hD hs (by omega) (5 * m - 1) (fun _ => false)
          (by omega) (by rw [botSetSize_false]; omega)).2
      exact hh' (delivers_mono G hle hdel)
  · -- Part 3: unbounded `e_+ ≤ m - 1`
    intro S hS
    let B := lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (5 * m - 1 - botSetSize S) S
    have hmo := lambdaBqS_mass_and_odd (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (5 * m - 1 - botSetSize S) S
    have hh : ¬ Delivers G B .v0 2 :=
      (thm_lambda_single_delivery_bound D 0 (stdWidths D) hD hs (by omega)
        (5 * m - 1 - botSetSize S) S (by omega) (by omega)).2
    have hGeq : mass G B = mass (LambdaTTF D (stdWidths D) m m) B ∧
        oddCount G B = oddCount (LambdaTTF D (stdWidths D) m m) B := ⟨rfl, rfl⟩
    refine ⟨⟨hh, by dsimp only [B, m] at *; omega⟩, ?_⟩
    change evenPileCount (LambdaTTF D (stdWidths D) m m) B = botSetSize S
    unfold evenPileCount; rw [filter_len_eq_total_prop, lambda_total_eq]
    have h0 : (if 2 ≤ B .v0 ∧ B .v0 % 2 = 0 then 1 else 0) = 0 := rfl
    have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (stdWidths D j))
        (fun k => if 2 ≤ B (.up j k) ∧ B (.up j k) % 2 = 0 then 1 else 0)) = 0 :=
      total_zero_of_all_zero (fun _ _ => total_zero_of_all_zero (fun _ _ => rfl))
    have hmid : total (List.finRange (m + m)) (fun i => if 2 ≤ B (.mid i) ∧ B (.mid i) % 2 = 0 then 1 else 0) = 0 :=
      total_zero_of_all_zero (fun _ _ => rfl)
    have hvx : (if 2 ≤ B .vx ∧ B .vx % 2 = 0 then 1 else 0) = 0 := by
      dsimp only [B, lambdaBqS]; simp
    have hbot := total_bot_eq_sum_groups (fun v : LambdaVert D (stdWidths D) m m => if 2 ≤ B v ∧ B v % 2 = 0 then 1 else 0)
    have hgrp : total (List.finRange (m + m)) (fun i => total (groupVerts i) (fun v => if 2 ≤ B v ∧ B v % 2 = 0 then 1 else 0)) =
        botSetSize S := by
      unfold botSetSize
      apply total_congr; intro i _
      apply total_congr; intro v hv
      unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; dsimp only [B, lambdaBqS]; split <;> decide
      · simp only [List.mem_singleton] at hv; subst hv; dsimp only [B, lambdaBqS]; split <;> decide
    omega

theorem thm_lambda_trunc_odd_failure (D t : Nat) (hD : 4 ≤ D) (_ht1 : 1 ≤ t) (ht : t ≤ 2 ^ (D - 3) - 1) :
    let m := 2 ^ (D - 3)
    let G := LambdaTrunc D t
    let Bmax := lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m - t) (5 * m - 1) (fun _ => false)
    HasExactRootedPrice G .v0 1 (2 ^ D) ∧
    G.order + 2 * t = 2 ^ D ∧
    IsOdd2PPFailure G .v0 (2 ^ D) Bmax ∧
    mass G Bmax + oddCount G Bmax = 2 * (2 ^ D) + (2 ^ (D - 2) - 2 * t) := by
  intro m G Bmax
  have hm_ge2 : 2 ≤ m := by
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ D - 3); simpa [m] using this
  have hs : ∀ j : Fin (D - 3), 2 ≤ stdWidths D j := fun j => by
    unfold stdWidths
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ j.val + 1)
    simpa using this
  have h2m : 2 ^ (D - 2) = 2 * m := by
    calc 2 ^ (D - 2) = 2 ^ ((D - 3) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * m := by rw [Nat.pow_succ]; dsimp only [m]; omega
  have h8m : 2 ^ D = 8 * m := by
    calc 2 ^ D = 2 ^ ((D - 3) + 3) := congrArg (2 ^ ·) (by omega)
      _ = 8 * m := by rw [Nat.pow_add]; dsimp only [m]; omega
  have htr := thm_lambda_trunc_exact D t hD ht
  have hmo := lambdaBqS_mass_and_odd (D := D) (s := stdWidths D) (r3 := m) (r1 := m - t) (5 * m - 1) (fun _ => false)
  have hh := (thm_lambda_single_delivery_bound D t (stdWidths D) hD hs (by omega) (5 * m - 1) (fun _ => false)
    (by omega) (by rw [botSetSize_false]; omega)).2
  rw [botSetSize_false] at hmo
  have hGeq : mass G Bmax = mass (LambdaTTF D (stdWidths D) m (m - t)) (lambdaBqS (5 * m - 1) (fun _ => false)) ∧
      oddCount G Bmax = oddCount (LambdaTTF D (stdWidths D) m (m - t)) (lambdaBqS (5 * m - 1) (fun _ => false)) := ⟨rfl, rfl⟩
  dsimp only [G, Bmax, m] at *
  refine ⟨htr.2, by have := htr.1; omega, ⟨hh, by omega⟩, by omega⟩

/-! ## 5. Exact `2^(D-3)`-Step `PZL-2PP` Lower Bound -/

/-- The hard copy-0 stock `A_hard = 1_T + e_{vx}` on `LambdaStd D`, picking `bot3 i 0` and `bot1 i`. -/
def lambdaAhard (D : Nat) : Board (LambdaVert D (stdWidths D) (2 ^ (D - 3)) (2 ^ (D - 3)))
  | .bot3 _ t => if t.val = 0 then 1 else 0
  | .bot1 _ => 1
  | .vx => 1
  | _ => 0

theorem lambdaAhard_mass (D : Nat) :
    mass (LambdaStd D) (lambdaAhard D) = 2 * 2 ^ (D - 3) + 1 := by
  unfold mass LambdaStd LambdaCanon; rw [lambda_total_eq]
  have hv0 : lambdaAhard D .v0 = 0 := rfl
  have hvx : lambdaAhard D .vx = 1 := rfl
  have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (stdWidths D j)) (fun k => lambdaAhard D (.up j k))) = 0 :=
    total_zero_of_all_zero (fun _ _ => total_zero_of_all_zero (fun _ _ => rfl))
  have hmid : total (List.finRange (2 ^ (D - 3) + 2 ^ (D - 3))) (fun i => lambdaAhard D (.mid i)) = 0 :=
    total_zero_of_all_zero (fun _ _ => rfl)
  have hb3 : total (List.finRange (2 ^ (D - 3)))
      (fun i => total (List.finRange 3) (fun t => lambdaAhard D (.bot3 i t))) = 2 ^ (D - 3) := by
    have hpt : ∀ i ∈ List.finRange (2 ^ (D - 3)),
        total (List.finRange 3) (fun t => lambdaAhard D (.bot3 i t)) = 1 := fun _ _ => by
      have h3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
      rw [h3]; simp [total, lambdaAhard]
    rw [total_congr hpt, total_const_list, List.length_finRange]; omega
  have hb1 : total (List.finRange (2 ^ (D - 3))) (fun i => lambdaAhard D (.bot1 i)) = 2 ^ (D - 3) := by
    have hc : total (List.finRange (2 ^ (D - 3))) (fun i => lambdaAhard D (.bot1 i)) =
        total (List.finRange (2 ^ (D - 3))) (fun _ => 1) := rfl
    rw [hc, total_const_list, List.length_finRange]; omega
  omega

/-- Every `ZeroLossStep` conserves `pairSum G B` exactly! -/
private theorem zeroLossStep_pairSum_eq {V : Type} [DecidableEq V] (G : Graph V)
    {B B' : Board V} (hstep : ZeroLossStep G B B') :
    pairSum G B' = pairSum G B := by
  rcases hstep with ⟨u, v, huv, hu2, hv_odd, hu_eq, hv_eq, hoth⟩
  have huv_ne : u ≠ v := fun h => G.irrefl u (h ▸ huv)
  unfold pairSum
  have h1 : total G.verts (fun w => B' w / 2) + total G.verts (fun w => if w = u then 1 else 0) =
      total G.verts (fun w => B w / 2) + total G.verts (fun w => if w = v then 1 else 0) := by
    rw [← total_add, ← total_add]
    apply total_congr; intro w _
    by_cases hwu : w = u
    · subst hwu; simp only [↓reduceIte, huv_ne]; omega
    · by_cases hwv : w = v
      · subst hwv; simp only [hwu, ↓reduceIte]; omega
      · have heq := hoth w hwu hwv; simp only [hwu, hwv, ↓reduceIte, heq]
  rw [total_ite_eq G.nodup (G.complete u) 1, total_ite_eq G.nodup (G.complete v) 1] at h1
  omega

/-- Exact invariant along any `t`-step zero-loss path starting from `B_q = 1_{L_{D-1}} + (2q + 1) e_{vx}`:
    all vertices of `L_0..L_{D-2}` stay `0`, every `v ∈ L_{D-1}` stays in `{0, 1, 2}`,
    and setting `S v := decide (lambdaLayer v = D - 1 ∧ B' v = 2)`,
    `botSetSize S ≤ t` and `B' .vx / 2 + botSetSize S = q`! -/
theorem zeroLossReachN_from_Bq {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} (hD : 4 ≤ D) (q : Nat) :
    let G := LambdaTTF D s r3 r1
    let B0 := lambdaBqS (D := D) (s := s) (r3 := r3) (r1 := r1) q (fun _ => false)
    ∀ (t : Nat) (B' : Board (LambdaVert D s r3 r1)),
      ZeroLossReachN G t B0 B' →
      (∀ v, lambdaLayer v ≤ D - 2 → B' v = 0) ∧
      (∀ v, lambdaLayer v = D - 1 → B' v ≤ 2) ∧
      let S : LambdaVert D s r3 r1 → Bool := fun v => decide (lambdaLayer v = D - 1 ∧ B' v = 2)
      botSetSize S ≤ t ∧
      B' .vx / 2 + botSetSize S = q := by
  intro G B0 t B' hr
  have hinv_all : ∀ (t : Nat) (B1 B2 : Board (LambdaVert D s r3 r1)),
      ZeroLossReachN G t B1 B2 → B1 = B0 →
      (∀ v, lambdaLayer v ≤ D - 2 → B2 v = 0) ∧
      (∀ v, lambdaLayer v = D - 1 → B2 v ≤ 2) ∧
      pairSum G B2 = q ∧
      total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (fun v => B2 v / 2)) ≤ t := by
    intro t0 B1 B2 hr0
    induction hr0 with
    | zero =>
      intro heq; subst heq
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv; cases v <;> (simp [lambdaLayer] at hv; first | rfl | omega)
      · intro v hv; cases v <;> (simp [lambdaLayer] at hv; first | omega | simp [B0, lambdaBqS])
      · unfold pairSum; rw [lambda_total_eq]
        have hup : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => B0 (.up j k) / 2)) = 0 :=
          total_zero_of_all_zero (fun _ _ => total_zero_of_all_zero (fun _ _ => by simp [B0, lambdaBqS]))
        have hmid : total (List.finRange (r3 + r1)) (fun i => B0 (.mid i) / 2) = 0 :=
          total_zero_of_all_zero (fun _ _ => by simp [B0, lambdaBqS])
        have hb3 : total (List.finRange r3) (fun i => total (List.finRange 3) (fun t => B0 (.bot3 i t) / 2)) = 0 :=
          total_zero_of_all_zero (fun _ _ => total_zero_of_all_zero (fun _ _ => by simp [B0, lambdaBqS]))
        have hb1 : total (List.finRange r1) (fun i => B0 (.bot1 i) / 2) = 0 :=
          total_zero_of_all_zero (fun _ _ => by simp [B0, lambdaBqS])
        have hv0 : B0 .v0 / 2 = 0 := by simp [B0, lambdaBqS]
        have hvx : B0 .vx / 2 = q := by simp [B0, lambdaBqS]; omega
        rw [hv0, hup, hmid, hb3, hb1, hvx]; omega
      · have hz : total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (fun v => B0 v / 2)) = 0 :=
          total_zero_of_all_zero (fun i _ => total_zero_of_all_zero (fun v hv => by
            unfold groupVerts at hv; split at hv
            · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp [B0, lambdaBqS]
            · simp only [List.mem_singleton] at hv; subst hv; simp [B0, lambdaBqS]))
        rw [hz]; exact Nat.le_refl 0
    | @succ t' _ B1' B2' _ hstep ih =>
      intro heq
      rcases ih heq with ⟨hup1, hbot1, hp1, hcnt1⟩
      have hp2 : pairSum G B2' = q := by rw [zeroLossStep_pairSum_eq G hstep, hp1]
      rcases hstep with ⟨u, v, huv, hu2, hv_odd, hu_eq, hv_eq, hoth⟩
      have huv_ne : u ≠ v := fun h => G.irrefl u (h ▸ huv)
      have hv_not_up : ¬ (lambdaLayer v ≤ D - 2) := fun h => by
        have := hup1 v h; omega
      refine ⟨?_, ?_, hp2, ?_⟩
      · intro w hw
        have hwu : w ≠ u := fun h => by subst h; have := hup1 w hw; omega
        have hwv : w ≠ v := fun h => by subst h; exact hv_not_up hw
        rw [hoth w hwu hwv]; exact hup1 w hw
      · intro w hw
        by_cases hwu : w = u
        · subst hwu; have := hbot1 w hw; omega
        · by_cases hwv : w = v
          · subst hwv; have := hbot1 w hw; omega
          · rw [hoth w hwu hwv]; exact hbot1 w hw
      · -- `total (L_{D-1}) (B2' / 2) ≤ total (L_{D-1}) (B1' / 2) + 1`!
        have hinc : total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (fun w => B2' w / 2)) ≤
            total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (fun w => B1' w / 2)) +
            total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (fun w => if w = v then 1 else 0)) := by
          rw [← total_add]
          apply total_le_total; intro i _
          rw [← total_add]
          apply total_le_total; intro w _
          by_cases hwu : w = u
          · subst hwu; simp only [huv_ne, ↓reduceIte, Nat.add_zero]; omega
          · by_cases hwv : w = v
            · subst hwv; simp only [↓reduceIte]; omega
            · rw [hoth w hwu hwv]; simp [hwv]
        have hv1 : total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (fun w => if w = v then 1 else 0)) ≤ 1 := by
          rw [← total_bot_eq_sum_groups]
          have hle_all : total (List.finRange r3) (fun i => total (List.finRange 3) (fun t => if LambdaVert.bot3 i t = v then 1 else 0)) +
              total (List.finRange r1) (fun i => if LambdaVert.bot1 i = v then 1 else 0) ≤
              total G.verts (fun w => if w = v then 1 else 0) := by
            rw [lambda_total_eq]; omega
          rw [total_ite_eq G.nodup (G.complete v) 1] at hle_all; exact hle_all
        omega
  rcases hinv_all t B0 B' hr rfl with ⟨hup, hbot, hp, hcnt⟩
  let S : LambdaVert D s r3 r1 → Bool := fun v => decide (lambdaLayer v = D - 1 ∧ B' v = 2)
  have hS_eq : botSetSize S = total (List.finRange (r3 + r1)) (fun i => total (groupVerts i) (fun v => B' v / 2)) := by
    unfold botSetSize
    apply total_congr; intro i _
    apply total_congr; intro v hv
    have hlay : lambdaLayer v = D - 1 := by
      unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; rfl
      · simp only [List.mem_singleton] at hv; subst hv; rfl
    have hle := hbot v hlay
    dsimp only [S]; simp only [hlay, true_and]
    by_cases h2 : B' v = 2 <;> simp [h2] <;> omega
  have hp_decomp : pairSum G B' = B' .vx / 2 + botSetSize S := by
    unfold pairSum; rw [lambda_total_eq, hS_eq]
    have h0 : B' .v0 / 2 = 0 := by rw [hup .v0 (by simp [lambdaLayer])]
    have hupz : total (List.finRange (D - 3)) (fun j => total (List.finRange (s j)) (fun k => B' (.up j k) / 2)) = 0 :=
      total_zero_of_all_zero (fun j _ => total_zero_of_all_zero (fun k _ => by
        rw [hup (.up j k) (by simp [lambdaLayer]; omega)]))
    have hmidz : total (List.finRange (r3 + r1)) (fun i => B' (.mid i) / 2) = 0 :=
      total_zero_of_all_zero (fun i _ => by rw [hup (.mid i) (by simp [lambdaLayer])])
    have hbot_eq := total_bot_eq_sum_groups (fun v : LambdaVert D s r3 r1 => B' v / 2)
    omega
  exact ⟨hup, hbot, by change botSetSize S ≤ t; omega, by change B' .vx / 2 + botSetSize S = q; omega⟩

/-- Convex slope function `ψ̃(a_i, s_i)(A) = max(A - a_i, 2A - 1 - s_i)` for the PZL-step lower bound. -/
private def tildePsi (a s A : Nat) : Int :=
  max ((A : Int) - (a : Int)) (2 * (A : Int) - 1 - (s : Int))

private theorem tildePsi_slope (a s A δ : Nat) :
    (δ : Int) ≤ tildePsi a s (A + δ) - tildePsi a s A ∧
    tildePsi a s (A + δ) - tildePsi a s A ≤ 2 * (δ : Int) := by
  unfold tildePsi; omega

/-- **Exact `2^(D-3)`-Step `PZL-2PP` Lower Bound:**
    On `LambdaStd D` (`n = 2^D`, `m = 2^(D-3)`), with `B_max` (`q = 5m - 1`) and
    `A_hard = 1_T + e_{vx}` (`|A_hard| + |B_max| = 2 n`):
    1. For EVERY `t ≤ 2^(D-3) - 1` and EVERY `B'` with `ZeroLossReachN (LambdaStd D) t B_max B'`,
       `addBoard (lambdaAhard D) (halfFloor B')` avoids `v_0`!
       Hence `¬ HasKStepPZL2PP (LambdaStd D) .v0 (2 ^ D) (2 ^ (D - 3) - 1)`!
    2. At `t = 2^(D-3)`, there exists `B*` with `ZeroLossReachN (LambdaStd D) (2^(D-3)) B_max B*`
       such that `Solves (LambdaStd D) (addBoard (lambdaAhard D) (halfFloor B*)) .v0`! -/
theorem thm_lambda_pzl_step_lower_bound (D : Nat) (hD : 4 ≤ D) :
    let m := 2 ^ (D - 3)
    let G := LambdaStd D
    let Bmax := lambdaBqS (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (5 * m - 1) (fun _ => false)
    (∀ (t : Nat), t ≤ m - 1 → ∀ B' : Board (LambdaVert D (stdWidths D) m m),
      ZeroLossReachN G t Bmax B' → ¬ Solves G (addBoard (lambdaAhard D) (halfFloor B')) .v0) ∧
    ¬ HasKStepPZL2PP G .v0 (2 ^ D) (m - 1) ∧
    (∃ Bstar : Board (LambdaVert D (stdWidths D) m m),
      ZeroLossReachN G m Bmax Bstar ∧ Solves G (addBoard (lambdaAhard D) (halfFloor Bstar)) .v0) := by
  intro m G Bmax
  have hm_ge2 : 2 ≤ m := by
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ D - 3); simpa [m] using this
  have hs : ∀ j : Fin (D - 3), 2 ≤ stdWidths D j := fun j => by
    unfold stdWidths
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ j.val + 1)
    simpa using this
  have h8m : 2 ^ D = 8 * m := by
    calc 2 ^ D = 2 ^ ((D - 3) + 3) := congrArg (2 ^ ·) (by omega)
      _ = 8 * m := by rw [Nat.pow_add]; dsimp only [m]; omega
  -- Part 1: Every `t ≤ m - 1` avoids `v_0` via convex-slope flow reduction!
  have hpart1 : ∀ (t : Nat), t ≤ m - 1 → ∀ B' : Board (LambdaVert D (stdWidths D) m m),
      ZeroLossReachN G t Bmax B' → ¬ Solves G (addBoard (lambdaAhard D) (halfFloor B')) .v0 := by
    intro t ht B' hzr hsol
    rcases zeroLossReachN_from_Bq (D := D) (s := stdWidths D) (r3 := m) (r1 := m) hD (5 * m - 1) t B' hzr with
      ⟨hup, hbot, hSle, hSsum⟩
    let S : LambdaVert D (stdWidths D) m m → Bool := fun v => decide (lambdaLayer v = D - 1 ∧ B' v = 2)
    let C : Board (LambdaVert D (stdWidths D) m m) := addBoard (lambdaAhard D) (halfFloor B')
    have hC_supp : ∀ v, lambdaLayer v ≤ D - 2 → C v = 0 := fun v hv => by
      have h1 : lambdaAhard D v = 0 := by cases v <;> (simp [lambdaLayer] at hv; first | rfl | omega)
      have h2 : halfFloor B' v = 0 := by unfold halfFloor; rw [hup v hv]
      unfold C addBoard; omega
    let sGrp : Fin (m + m) → Nat := fun i => total (groupVerts i) (fun v => if S v then 1 else 0)
    let aGrp : Fin (m + m) → Nat := fun i => if S (groupMember i) then 1 else 0
    have ha_le_s : ∀ i : Fin (m + m), aGrp i ≤ sGrp i := fun i => by
      have hmem : groupMember i ∈ groupVerts (D := D) (s := stdWidths D) (r3 := m) (r1 := m) i := by
        unfold groupMember groupVerts; split
        · exact List.mem_map.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩
        · exact List.mem_singleton.mpr rfl
      exact le_total_mem (groupVerts i) (fun v => if S v then 1 else 0) hmem
    have hC_bot_val : ∀ (i : Fin (m + m)) (u : LambdaVert D (stdWidths D) m m),
        u ∈ groupVerts i →
        C u = (if u = groupMember i then 1 else 0) + (if S u then 1 else 0) := fun i u hu => by
      have hlay : lambdaLayer u = D - 1 := by
        unfold groupVerts at hu; split at hu
        · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; rfl
        · simp only [List.mem_singleton] at hu; subst hu; rfl
      have hle2 := hbot u hlay
      have hhf : halfFloor B' u = if S u then 1 else 0 := by
        unfold halfFloor; dsimp only [S]; simp only [hlay, true_and]
        by_cases h2 : B' u = 2 <;> simp [h2] <;> omega
      have hAh : lambdaAhard D u = if u = groupMember i then 1 else 0 := by
        unfold groupVerts at hu; unfold groupMember
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte] at hu ⊢
          rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
          dsimp only [lambdaAhard]
          by_cases hx0 : x.val = 0
          · have : x = ⟨0, by decide⟩ := Fin.ext hx0
            subst this; simp
          · have hne : x ≠ 0 := fun h => hx0 (congrArg Fin.val h)
            simp [hx0, hne]
        · simp only [hi, ↓reduceDIte, List.mem_singleton] at hu ⊢
          subst hu; simp [lambdaAhard]
      unfold C addBoard; omega
    let f : Fin (m + m) → Nat → Int := fun i A => tildePsi (aGrp i) (sGrp i) A
    have hgrp_lb : ∀ (y : LambdaVert D (stdWidths D) m m → LambdaVert D (stdWidths D) m m → Nat)
        (E : Board (LambdaVert D (stdWidths D) m m)),
        (∀ u v, 0 < y u v → G.adj u v) →
        (∀ v, E v + 2 * total G.verts (fun w => y v w) = C v + total G.verts (fun u => y u v)) →
        ∀ i : Fin (m + m),
          f i (total (groupVerts i) (fun u => total G.verts (fun w => y u w))) ≤
          (total (groupVerts i) (fun u => total G.verts (fun w => y w u)) : Int) := by
      intro y E _ hbal i
      have hmem_gm : groupMember i ∈ groupVerts (D := D) (s := stdWidths D) (r3 := m) (r1 := m) i := by
        unfold groupMember groupVerts; split
        · exact List.mem_map.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩
        · exact List.mem_singleton.mpr rfl
      -- Bound 1: `A_i ≤ E_i + aGrp i`!
      have hlb1 : total (groupVerts i) (fun u => total G.verts (fun w => y u w)) ≤
          total (groupVerts i) (fun u => total G.verts (fun w => y w u)) + aGrp i := by
        have hpt : ∀ u ∈ groupVerts i,
            total G.verts (fun w => y u w) ≤
            total G.verts (fun w => y w u) + (if u = groupMember i then aGrp i else 0) := fun u hu => by
          have hb := hbal u; have hc := hC_bot_val i u hu
          by_cases hgm : u = groupMember i
          · subst hgm; dsimp only [aGrp] at *; simp only [↓reduceIte] at hc ⊢
            by_cases hS : S (groupMember i) = true <;> simp [hS] at hc ⊢ <;> omega
          · simp only [hgm, ↓reduceIte] at hc ⊢
            by_cases hS : S u = true <;> simp [hS] at hc ⊢ <;> omega
        have hsum := total_le_on (groupVerts i) _ _ hpt
        rw [total_add, total_ite_eq (groupVerts_nodup i) hmem_gm] at hsum; exact hsum
      -- Bound 2: `2 * A_i ≤ E_i + 1 + sGrp i`!
      have hlb2 : 2 * total (groupVerts i) (fun u => total G.verts (fun w => y u w)) ≤
          total (groupVerts i) (fun u => total G.verts (fun w => y w u)) + 1 + sGrp i := by
        rw [← total_scale_left]
        have hCsum : total (groupVerts i) C = 1 + sGrp i := by
          rw [total_congr (hC_bot_val i), total_add, total_ite_eq (groupVerts_nodup i) hmem_gm 1]
        have hsum := total_le_on (groupVerts i) (fun u => 2 * total G.verts (fun w => y u w))
          (fun u => C u + total G.verts (fun w => y w u)) (fun u _ => by have hb := hbal u; omega)
        rw [total_add, hCsum] at hsum; omega
      dsimp only [f, tildePsi]; omega
    rcases lemma_2_3_convex_slope_flow hD C hC_supp f (fun i => tildePsi_slope (aGrp i) (sGrp i))
      hgrp_lb hsol with ⟨V', hV'sum, hV'cost⟩
    -- Key inequality: `tildePsi (aGrp i) (sGrp i) (2 v) ≥ 3 v - sGrp i` for ALL `v : Nat`!
    have hpt_lb : ∀ i ∈ List.finRange (m + m),
        3 * (V' i : Int) - (sGrp i : Int) ≤ f i (2 * V' i) := fun i _ => by
      have ha := ha_le_s i
      dsimp only [f, tildePsi]; omega
    have hsum_lb := totalInt_le (List.finRange (m + m)) _ _ hpt_lb
    rw [totalInt_sub, totalInt_scale] at hsum_lb
    simp only [totalInt_ofNat] at hsum_lb
    have hCvx : C .vx = 5 * m - botSetSize S := by
      change lambdaAhard D .vx + B' .vx / 2 = 5 * m - botSetSize S
      have hAhvx : lambdaAhard D .vx = 1 := rfl
      change B' .vx / 2 + botSetSize S = 5 * m - 1 at hSsum
      omega
    have hs_eq : total (List.finRange (m + m)) sGrp = botSetSize S := rfl
    rw [hCvx] at hV'cost
    change botSetSize S ≤ t at hSle
    dsimp only [m] at *; omega
  -- Part 1b: `¬ HasKStepPZL2PP G .v0 (2 ^ D) (m - 1)` directly from `A_hard` and `B_max`!
  have hnot_kstep : ¬ HasKStepPZL2PP G .v0 (2 ^ D) (m - 1) := by
    intro hk
    have hfail := (thm_lambda_linear_odd_defect D hD).1.1
    have hAh_v0 : lambdaAhard D .v0 = 0 := rfl
    have hBm_mass := (lambdaBqS_mass_and_odd (D := D) (s := stdWidths D) (r3 := m) (r1 := m) (5 * m - 1) (fun _ => false)).1
    rw [botSetSize_false] at hBm_mass
    have hsum_mass : mass G (lambdaAhard D) + mass G Bmax = 2 * (2 ^ D) := by
      rw [lambdaAhard_mass D]
      have hBm_eq : mass G Bmax = mass (LambdaTTF D (stdWidths D) m m) (lambdaBqS (5 * m - 1) (fun _ => false)) := rfl
      dsimp only [m] at *; omega
    rcases hk (lambdaAhard D) Bmax hfail hAh_v0 hsum_mass with ⟨t, ht, B', hzr, hsol⟩
    exact hpart1 t ht B' hzr hsol
  -- Part 2: Explicit `m`-step zero-loss witness `B*` firing `vx → bot3 i 1` for `i = 0..m-1`!
  have hpart2 : ∃ Bstar : Board (LambdaVert D (stdWidths D) m m),
      ZeroLossReachN G m Bmax Bstar ∧ Solves G (addBoard (lambdaAhard D) (halfFloor Bstar)) .v0 := by
    -- Build `B_k` inductively by firing `vx → bot3 i 1` for `0 ≤ i < k` (`k ≤ m`).
    let Bk : Nat → Board (LambdaVert D (stdWidths D) m m) := fun k v =>
      match v with
      | .bot3 i t => if i.val < k ∧ t.val = 1 then 2 else 1
      | .bot1 _ => 1
      | .vx => 2 * (5 * m - 1 - k) + 1
      | _ => 0
    have hzr_k : ∀ k ≤ m, ZeroLossReachN G k Bmax (Bk k) := by
      intro k; induction k with
      | zero =>
        intro _
        have heq : Bk 0 = Bmax := by
          funext v; cases v <;> simp [Bk, Bmax, lambdaBqS]
        rw [heq]; exact .zero Bmax
      | succ k ih =>
        intro hk
        apply ZeroLossReachN.succ (ih (by omega))
        let vk : LambdaVert D (stdWidths D) m m := .bot3 ⟨k, by omega⟩ ⟨1, by decide⟩
        refine ⟨.vx, vk, by simp [G, LambdaStd, LambdaCanon, LambdaTTF, lambdaAdjBool, vk],
          by dsimp only [Bk]; omega,
          by dsimp only [Bk, vk]; simp,
          by dsimp only [Bk]; omega,
          by dsimp only [Bk, vk]; simp,
          fun w hwu hwv => ?_⟩
        cases w with
        | v0 | up _ _ | mid _ | bot1 _ => rfl
        | vx => exact absurd rfl hwu
        | bot3 i t =>
          dsimp only [Bk]
          have hne : ¬ (i.val = k ∧ t.val = 1) := by
            rintro ⟨hi, ht⟩; apply hwv
            have h1 : i = ⟨k, by omega⟩ := Fin.ext hi
            have h2 : t = ⟨1, by decide⟩ := Fin.ext ht
            rw [h1, h2]
          by_cases h1 : i.val < k ∧ t.val = 1
          · have h2 : i.val < k + 1 ∧ t.val = 1 := ⟨by omega, h1.2⟩
            simp [h1, h2]
          · have h2 : ¬ (i.val < k + 1 ∧ t.val = 1) := by omega
            simp [h1, h2]
    refine ⟨Bk m, hzr_k m (Nat.le_refl m), ?_⟩
    -- Prove `C* = A_hard + halfFloor (Bk m)` solves `v_0` by activating the `m` size-3 groups!
    apply Classical.byContradiction; intro havoid
    let Cstar := addBoard (lambdaAhard D) (halfFloor (Bk m))
    let I : List (Fin (m + m)) := (List.finRange m).map (fun i : Fin m => ⟨i.val, by omega⟩)
    have hI_nd : I.Nodup := nodup_map_inj (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this)) (List.nodup_finRange m)
    have hI_len : I.length = m := by simp [I]
    have hReq_le : upperReq Cstar (D - 3) (Nat.le_refl _) ≤ m :=
      (lemma_2_1_delivery hD hs Cstar havoid (D - 3) (Nat.le_refl _)).2.1
    have hlt := lambda_win_of_bottom_activate hD hs Cstar havoid I hI_nd (by omega)
    have hcost : total I (fun i =>
        let r := 2 - Cstar (.mid i) % 2
        r + (r - grpPairs Cstar i - grpOdds Cstar i)) ≤ 2 * m := by
      simp only [I, total_map]
      have hle := total_le_on (List.finRange m) _ (fun _ => 2) (fun i _ => by
        change (2 - Cstar (.mid ⟨i.val, by omega⟩) % 2) +
          ((2 - Cstar (.mid ⟨i.val, by omega⟩) % 2) -
            grpPairs Cstar ⟨i.val, by omega⟩ - grpOdds Cstar ⟨i.val, by omega⟩) ≤ 2
        have hmid : Cstar (.mid ⟨i.val, by omega⟩) = 0 := by simp [Cstar, addBoard, lambdaAhard, halfFloor, Bk]
        rw [hmid]
        have ho2 : 2 ≤ grpOdds Cstar ⟨i.val, by omega⟩ := by
          unfold grpOdds groupVerts
          have hilt : i.val < 2 ^ (D - 3) := i.isLt
          dsimp only [m] at *
          simp only [hilt, ↓reduceDIte, total_map]
          have h0 : Cstar (.bot3 ⟨i.val, hilt⟩ ⟨0, by decide⟩) % 2 = 1 := by
            simp [Cstar, addBoard, lambdaAhard, halfFloor, Bk]
          have h1 : Cstar (.bot3 ⟨i.val, hilt⟩ ⟨1, by decide⟩) % 2 = 1 := by
            simp [Cstar, addBoard, lambdaAhard, halfFloor, Bk]
          have hfin3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
          rw [hfin3]; simp only [total_cons, total_nil, Nat.add_zero, h0, h1]; omega
        omega)
      rw [total_const_list, List.length_finRange] at hle; omega
    have hpool : 2 * m ≤ botPool Cstar := by
      unfold botPool; dsimp only [Cstar, addBoard, lambdaAhard, halfFloor, Bk]; omega
    dsimp only [m] at *; omega
  exact ⟨hpart1, hnot_kstep, hpart2⟩

/-! ## 6. Unconditional Full `PZL-2PP` on Entire Class-0 `Λ_D^{ttf}` -/

/-- Starting from `B_q = 1_{L_{D-1}} + (2q + 1) e_{vx}`, for ANY target subset `S : V → Bool`
    with `botSetSize S ≤ q`, there exists `B'` with `ZeroLossReach G B_q B'` such that
    `halfFloor B' = 1_{S ∩ L_{D-1}} + (q - botSetSize S) e_{vx}`! -/
theorem zeroLoss_push_from_vx {D : Nat} {s : Fin (D - 3) → Nat} {r3 r1 : Nat} (hD : 4 ≤ D)
    (q : Nat) (S : LambdaVert D s r3 r1 → Bool) (hSq : botSetSize S ≤ q) :
    let G := LambdaTTF D s r3 r1
    let B0 := lambdaBqS (D := D) (s := s) (r3 := r3) (r1 := r1) q (fun _ => false)
    ∃ B' : Board (LambdaVert D s r3 r1),
      ZeroLossReach G B0 B' ∧
      B' .vx = 2 * (q - botSetSize S) + 1 ∧
      (∀ i : Fin (r3 + r1), ∀ v ∈ groupVerts i, B' v = if S v then 2 else 1) ∧
      (∀ v, lambdaLayer v ≤ D - 2 → B' v = 0) := by
  intro G B0
  let botList : List (LambdaVert D s r3 r1) := (List.finRange (r3 + r1)).flatMap groupVerts
  let targets : List (LambdaVert D s r3 r1) := botList.filter (fun v => S v)
  have hbot_nd : botList.Nodup := nodup_flatMap_disj (List.nodup_finRange _) (fun i _ => groupVerts_nodup i)
    (fun i _ j _ hne v hi hj => groupVerts_disj hne hi hj)
  have htgt_nd : targets.Nodup := nodup_filter _ hbot_nd
  have htgt_len : targets.length = botSetSize S := by
    unfold targets botSetSize botList
    have haux : ∀ (l : List (LambdaVert D s r3 r1)),
        (l.filter (fun v => S v)).length = total l (fun v => if S v then 1 else 0) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        by_cases h : S a = true <;> simp [h, total_cons, ih] <;> omega
    rw [haux, total_flatMap]
  -- Fire `vx → v` sequentially for every `v ∈ targets`!
  have hpush : ∀ (L : List (LambdaVert D s r3 r1)), L.Nodup →
      (∀ v ∈ L, ∃ i : Fin (r3 + r1), v ∈ groupVerts i) → L.length ≤ q →
      ∃ B' : Board (LambdaVert D s r3 r1),
        ZeroLossReach G B0 B' ∧
        B' .vx = 2 * (q - L.length) + 1 ∧
        (∀ i : Fin (r3 + r1), ∀ v ∈ groupVerts i, B' v = if v ∈ L then 2 else 1) ∧
        (∀ v, lambdaLayer v ≤ D - 2 → B' v = 0) := by
    intro L; induction L with
    | nil =>
      intro _ _ _
      refine ⟨B0, .refl B0, by simp [B0, lambdaBqS], ?_, ?_⟩
      · intro i v hv; unfold groupVerts at hv; split at hv
        · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp [B0, lambdaBqS]
        · simp only [List.mem_singleton] at hv; subst hv; simp [B0, lambdaBqS]
      · intro v hv; cases v <;> (simp [lambdaLayer] at hv; first | rfl | omega)
    | cons a t ih =>
      intro hnd hmem hlen
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons] at hlen
      rcases ih hnd.2 (fun v hv => hmem v (List.mem_cons_of_mem a hv)) (by omega) with ⟨B1, hzr1, hvx1, hbot1, hup1⟩
      rcases hmem a (List.mem_cons_self ..) with ⟨ia, ha_grp⟩
      have ha_ne_vx : a ≠ .vx := by
        intro h; subst h; unfold groupVerts at ha_grp; split at ha_grp
        · rcases List.mem_map.mp ha_grp with ⟨_, _, hc⟩; cases hc
        · simp at ha_grp
      have hB1a : B1 a = 1 := by rw [hbot1 ia a ha_grp]; simp [hnd.1]
      let B2 : Board (LambdaVert D s r3 r1) := fun v =>
        if v = .vx then B1 .vx - 2
        else if v = a then B1 a + 1
        else B1 v
      have hstep : ZeroLossStep G B1 B2 := by
        refine ⟨.vx, a, vx_adj_groupVerts ia ha_grp, by omega, by omega, ?_, ?_, ?_⟩
        · dsimp only [B2]; simp only [↓reduceIte]; omega
        · dsimp only [B2]; simp only [ha_ne_vx, ↓reduceIte]
        · intro w hwu hwv; dsimp only [B2]; simp [hwu, hwv]
      refine ⟨B2, .tail hzr1 hstep, ?_, ?_, ?_⟩
      · dsimp only [B2]; simp only [↓reduceIte, List.length_cons]; omega
      · intro i v hv
        have hv_ne_vx : v ≠ .vx := by
          intro h; subst h; unfold groupVerts at hv; split at hv
          · rcases List.mem_map.mp hv with ⟨_, _, hc⟩; cases hc
          · simp at hv
        dsimp only [B2]; simp only [hv_ne_vx, ↓reduceIte]
        by_cases hva : v = a
        · subst hva; simp [hB1a]
        · simp only [hva, ↓reduceIte, List.mem_cons, false_or]; exact hbot1 i v hv
      · intro v hv
        have hv_ne_vx : v ≠ .vx := by intro h; subst h; simp [lambdaLayer] at hv; omega
        have hv_ne_a : v ≠ a := by
          intro h; subst h; unfold groupVerts at ha_grp; split at ha_grp
          · rcases List.mem_map.mp ha_grp with ⟨_, _, hc⟩; rw [← hc] at hv; simp [lambdaLayer] at hv; omega
          · simp only [List.mem_singleton] at ha_grp; rw [ha_grp] at hv; simp [lambdaLayer] at hv; omega
        dsimp only [B2]; simp only [hv_ne_vx, hv_ne_a, ↓reduceIte]; exact hup1 v hv
  rcases hpush targets htgt_nd (fun v hv => by
    have hm := (List.mem_filter.mp hv).1
    rcases List.mem_flatMap.mp hm with ⟨i, _, hi⟩; exact ⟨i, hi⟩) (by omega) with ⟨B', hzr, hvx, hbot, hup⟩
  refine ⟨B', hzr, by omega, ?_, hup⟩
  intro i v hv
  rw [hbot i v hv]
  have hiff : v ∈ targets ↔ S v = true := by
    simp only [targets, List.mem_filter, botList, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨i, hv⟩, h⟩⟩
  by_cases hS : S v = true
  · simp [hS, hiff.mpr hS]
  · have hnt : v ∉ targets := fun h => hS (hiff.mp h)
    simp [hS, hnt]

/-- **Unconditional Full `PZL-2PP` on Entire Class-0 Family `Λ_D^{ttf}`:**
    For EVERY `D ≥ 4` (`m = 2^(D-3)`), EVERY upper-layer width schedule `s` satisfying `StarWidthCond D s`
    (with `∀ j, 2 ≤ s j`), EVERY odd-2PP failure `B_q = 1_{L_{D-1}} + (2q + 1) e_{vx}`
    (`2m + sumUp D s + 2 ≤ q ≤ 5m - 1`), and EVERY copy-0 stock `A` with `A v_0 = 0` and
    `mass G A + mass G B_q = 2 * G.order`, there exists `B'` reachable from `B_q` by zero-loss moves
    such that `A + halfFloor B'` reaches `v_0`! -/
theorem thm_lambda_full_pzl (D : Nat) (s : Fin (D - 3) → Nat)
    (hD : 4 ≤ D) (hs : ∀ j, 2 ≤ s j) (hstar : StarWidthCond D s)
    (q : Nat) (hq_lo : 2 * 2 ^ (D - 3) + sumUp D s + 2 ≤ q) (hq_hi : q ≤ 5 * 2 ^ (D - 3) - 1)
    (A : Board (LambdaVert D s (2 ^ (D - 3)) (2 ^ (D - 3))))
    (hAv0 : A .v0 = 0)
    (hsum : mass (LambdaCanon D s) A +
      mass (LambdaCanon D s) (lambdaBqS (D := D) (s := s) (r3 := 2 ^ (D - 3)) (r1 := 2 ^ (D - 3)) q (fun _ => false)) =
      2 * (LambdaCanon D s).order) :
    ∃ B' : Board (LambdaVert D s (2 ^ (D - 3)) (2 ^ (D - 3))),
      ZeroLossReach (LambdaCanon D s) (lambdaBqS q (fun _ => false)) B' ∧
      Solves (LambdaCanon D s) (addBoard A (halfFloor B')) .v0 := by
  let m := 2 ^ (D - 3)
  let G := LambdaCanon D s
  let Bq := lambdaBqS (D := D) (s := s) (r3 := m) (r1 := m) q (fun _ => false)
  have hm_ge2 : 2 ≤ m := by
    have := Nat.pow_le_pow_right (n := 2) (by omega : 1 ≤ 2) (by omega : 1 ≤ D - 3); simpa [m] using this
  -- If `A` already solves `v_0`, take `B' = Bq`!
  by_cases hAsol : Solves G A .v0
  · exact ⟨Bq, .refl Bq, delivers_mono G (fun v => by unfold addBoard; omega) hAsol⟩
  -- Otherwise apply upper-layer telescoping to `A`!
  rcases lemma_2_1_delivery hD hs A hAsol (D - 3) (Nat.le_refl _) with ⟨hN_pos, hN_le, hp_lt, A_top, hAt_supp, hAt_tot, hAt_del⟩
  let N := upperReq A (D - 3) (Nat.le_refl _)
  have htele := lemma_2_1_telescoping hstar A hp_lt
  -- Note `sumUp D s ≥ 2m - 2` by `hstar (fun _ => true)`!
  have hSup_ge : 2 * m - 2 ≤ sumUp D s := by
    have hcnt : total (List.finRange (D - 3)) (fun _ : Fin (D - 3) => if true then 1 else 0) = D - 3 := by
      simp only [↓reduceIte, total_const_list, List.length_finRange]; omega
    have hst := hstar (fun _ => true) (by rw [hcnt]; omega)
    rw [hcnt] at hst
    have hpow : 2 ^ (D - 3 + 1) = 2 * m := by rw [Nat.pow_succ]; omega
    have hsum_eq : total (List.finRange (D - 3)) (fun j : Fin (D - 3) => if true then s j else 0) = sumUp D s := by
      simp only [↓reduceIte]; rfl
    omega
  -- If `midPairs A ≥ N`, then `A` itself already wins via `I = []`!
  have hp2_lt : midPairs A < N := by
    by_cases h : midPairs A < N; exact h
    have hfail := lambda_win_of_bottom_activate hD hs A hAsol [] .nil (by omega)
    simp [total] at hfail
  let N' := N - midPairs A
  have hN'_pos : 1 ≤ N' := by omega
  have hN'_le : N' ≤ m := by omega
  -- Explicit closed-form zero-loss target set `S = O_3 ⊔ ⊔_{k < N'} B_k`!
  -- On each size-3 group `k < N'`, `r_k = 2 - (A (mid k) % 2) ≤ 2`, and `3 - o_{3,k} ≥ r_k - o_{3,k}`,
  -- so we pick `b_k = r_k - o_{3,k}` even vertices of `C_k` deterministically!
  -- Concrete deterministic rule on `bot3 k t` (`t ∈ Fin 3`):
  --   if `A (bot3 k t) % 2 = 1`: ALWAYS in `S` (part of `O_3`)!
  --   if `A (bot3 k t) % 2 = 0` and `k.val < N'`:
  --     include `t` iff `(# of earlier even vertices in C_k) < r_k - o_{3,k}`!
  let evenBefore : Fin m → Fin 3 → Nat := fun k t =>
    (if 0 < t.val ∧ A (.bot3 k ⟨0, by decide⟩) % 2 = 0 then 1 else 0) +
    (if 1 < t.val ∧ A (.bot3 k ⟨1, by decide⟩) % 2 = 0 then 1 else 0)
  let rOf : Fin (m + m) → Nat := fun i => 2 - A (.mid i) % 2
  let S : LambdaVert D s m m → Bool := fun v =>
    match v with
    | .bot3 k t =>
      if A (.bot3 k t) % 2 = 1 then true
      else decide (k.val < N' ∧ evenBefore k t < rOf ⟨k.val, by omega⟩ - grpOdds A ⟨k.val, by omega⟩)
    | .bot1 i => decide (A (.bot1 i) % 2 = 1)
    | _ => false
  -- Compute exact properties of `S` on EVERY group `i : Fin (m + m)`!
  -- (a) On every group `i`, `|S ∩ C_i| = grpOdds A i + (if i.val < N' then rOf i - grpOdds A i else 0)`.
  have hS_grp_size : ∀ i : Fin (m + m),
      total (groupVerts i) (fun v => if S v then 1 else 0) =
      grpOdds A i + (if i.val < N' then rOf i - grpOdds A i else 0) := by
    intro i
    by_cases him : i.val < m
    · let k : Fin m := ⟨i.val, him⟩
      have hgrp_eq : groupVerts (D := D) (s := s) (r3 := m) (r1 := m) i =
          [.bot3 k 0, .bot3 k 1, .bot3 k 2] := by
        unfold groupVerts; simp only [him, ↓reduceDIte]
        have h3 : List.finRange 3 = [0, 1, 2] := rfl
        rw [h3]; rfl
      rw [hgrp_eq]; unfold grpOdds; rw [hgrp_eq]
      simp only [total_cons, total_nil, Nat.add_zero]
      -- Case-split on the 3 parities of `bot3 k 0, 1, 2` and `k.val < N'` (pure `omega` on 3 bits!)
      have h0 : A (.bot3 k 0) % 2 = 0 ∨ A (.bot3 k 0) % 2 = 1 := by omega
      have h1 : A (.bot3 k 1) % 2 = 0 ∨ A (.bot3 k 1) % 2 = 1 := by omega
      have h2 : A (.bot3 k 2) % 2 = 0 ∨ A (.bot3 k 2) % 2 = 1 := by omega
      have hr : rOf i = 1 ∨ rOf i = 2 := by dsimp only [rOf]; omega
      by_cases hk : i.val < N'
      · have hkeq : (⟨k.val, by omega⟩ : Fin (m + m)) = i := Fin.ext rfl
        have hr_eq : rOf ⟨k.val, by omega⟩ = rOf i := congrArg rOf hkeq
        have hg_eq : grpOdds A ⟨k.val, by omega⟩ = grpOdds A i := congrArg (grpOdds A) hkeq
        have hkk : k.val < N' := hk
        simp only [S, evenBefore, hr_eq, hg_eq, hkk, hk]
        rcases h0 with p0 | p0 <;> rcases h1 with p1 | p1 <;> rcases h2 with p2 | p2 <;> rcases hr with pr | pr <;>
          simp [p0, p1, p2, pr, grpOdds, hgrp_eq, total_cons, total_nil]
      · have hkk : ¬ k.val < N' := hk
        simp only [S, hkk, hk]
        rcases h0 with p0 | p0 <;> rcases h1 with p1 | p1 <;> rcases h2 with p2 | p2 <;>
          simp [p0, p1, p2]
    · have hk : ¬ (i.val < N') := by omega
      simp only [hk, ↓reduceIte, Nat.add_zero]
      dsimp only [m] at *
      unfold grpOdds groupVerts; simp only [him, ↓reduceDIte, total_cons, total_nil, Nat.add_zero]
      dsimp only [S]
      by_cases h : A (.bot1 ⟨i.val - 2 ^ (D - 3), by omega⟩) % 2 = 1 <;> simp [h] <;> omega
  -- Note `botSetSize S ≤ 4 m ≤ q`!
  have hS_le_4m : botSetSize S ≤ 4 * m := by
    unfold botSetSize
    have hlen_all : total (List.finRange (m + m)) (fun i => (groupVerts (D := D) (s := s) (r3 := m) (r1 := m) i).length) = 4 * m := by
      have h1 := total_bot_eq_sum_groups (D := D) (s := s) (r3 := m) (r1 := m) (fun _ => 1)
      have h2 : total (List.finRange (m + m)) (fun i => total (groupVerts (D := D) (s := s) (r3 := m) (r1 := m) i) (fun _ => 1)) =
          total (List.finRange (m + m)) (fun i => (groupVerts (D := D) (s := s) (r3 := m) (r1 := m) i).length) :=
        total_congr (fun i _ => by rw [total_const_list]; omega)
      rw [h2] at h1; simp only [total_const_list, List.length_finRange] at h1; omega
    have hle := total_le_on (List.finRange (m + m))
      (fun i => total (groupVerts i) (fun v => if S v then 1 else 0))
      (fun i => (groupVerts i).length) (fun i _ => by
        have h := total_le_on (groupVerts i) (fun v => if S v then 1 else 0) (fun _ => 1) (fun _ _ => by split <;> omega)
        rw [total_const_list] at h; omega)
    omega
  -- Execute the zero-loss moves `vx → S` from `Bq` to get `B'`!
  rcases zeroLoss_push_from_vx (D := D) (s := s) (r3 := m) (r1 := m) hD q S (by omega) with ⟨B', hzr, hvx', hbot', hup'⟩
  refine ⟨B', hzr, ?_⟩
  -- Prove `C := A + halfFloor B'` solves `v_0`!
  let C : Board (LambdaVert D s m m) := addBoard A (halfFloor B')
  apply Classical.byContradiction; intro hC_avoid
  -- Notice `C = A` on `L_0..L_{D-2}` (so `upperReq C = upperReq A = N` and `midPairs C = midPairs A`)!
  have hC_eq_A_up : ∀ v, lambdaLayer v ≤ D - 2 → C v = A v := fun v hv => by
    unfold C addBoard halfFloor; rw [hup' v hv]; omega
  have hC_upPairs : ∀ j, upPairs C j = upPairs A j := fun j =>
    total_congr (fun k _ => by rw [hC_eq_A_up (.up j k) (by simp [lambdaLayer]; omega)])
  have hC_upMass : ∀ j, upMass C j = upMass A j := fun j =>
    total_congr (fun k _ => by rw [hC_eq_A_up (.up j k) (by simp [lambdaLayer]; omega)])
  have hC_req : ∀ (t : Nat) (ht : t ≤ D - 3), upperReq C t ht = upperReq A t ht := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp only [upperReq, ih (by omega), hC_upPairs, hC_upMass]
  have hC_midPairs : midPairs C = midPairs A :=
    total_congr (fun i _ => by rw [hC_eq_A_up (.mid i) (by simp [lambdaLayer])])
  -- Activate the first `N'` size-3 groups `I := {0, ..., N' - 1}` on `C`!
  let I : List (Fin (m + m)) := (List.finRange N').map (fun x : Fin N' => ⟨x.val, by omega⟩)
  have hI_nd : I.Nodup := nodup_map_inj (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this)) (List.nodup_finRange N')
  have hI_len : I.length = N' := by simp [I]
  have hC_fail := lambda_win_of_bottom_activate hD hs C hC_avoid I hI_nd (by rw [hC_req, hC_midPairs, hI_len]; omega)
  -- On `C`, every `v ∈ L_{D-1}` has `C v = A v + (if S v then 1 else 0)`!
  have hC_bot_eq : ∀ i : Fin (m + m), ∀ v ∈ groupVerts i, C v = A v + (if S v then 1 else 0) := fun i v hv => by
    unfold C addBoard halfFloor; rw [hbot' i v hv]; split <;> omega
  -- Key pair & odd counts on `C`:
  -- (i) For EVERY `i : Fin (m + m)`, `grpPairs C i = grpPairs A i + grpOdds A i` (every odd vertex in `A` was in `S`, gaining 1 pair; every even vertex in `S` stayed at the same pair count!).
  have hC_grpPairs : ∀ i : Fin (m + m), grpPairs C i = grpPairs A i + grpOdds A i := fun i => by
    unfold grpPairs grpOdds; rw [← total_add]
    apply total_congr; intro v hv
    rw [hC_bot_eq i v hv]
    have hS_odd : A v % 2 = 1 → S v = true := fun hodd => by
      unfold groupVerts at hv; split at hv
      · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp [S, hodd]
      · simp only [List.mem_singleton] at hv; subst hv; simp [S, hodd]
    by_cases hodd : A v % 2 = 1
    · simp only [hS_odd hodd, ↓reduceIte]; omega
    · have hev : A v % 2 = 0 := by omega
      cases hSv : S v
      · simp; omega
      · simp; omega
  -- (ii) For EVERY `i ∈ I` (`i.val < N'`), `grpPairs C i + grpOdds C i ≥ rOf i`!
  --      Why? Every `v ∈ C_i` with `A v` even and `S v = true` becomes odd in `C`, so `grpOdds C i = rOf i - grpOdds A i`,
  --      giving `grpPairs C i + grpOdds C i = grpPairs A i + grpOdds A i + (rOf i - grpOdds A i) ≥ rOf i`!
  have hC_I_zero_def : ∀ i ∈ I,
      (2 - C (.mid i) % 2) + ((2 - C (.mid i) % 2) - grpPairs C i - grpOdds C i) = rOf i := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
    have hmid : C (.mid ⟨x.val, by omega⟩) = A (.mid ⟨x.val, by omega⟩) :=
      hC_eq_A_up (.mid ⟨x.val, by omega⟩) (by simp [lambdaLayer])
    rw [hmid]
    have hC_sum : 2 * grpPairs C ⟨x.val, by omega⟩ + grpOdds C ⟨x.val, by omega⟩ =
        2 * grpPairs A ⟨x.val, by omega⟩ + grpOdds A ⟨x.val, by omega⟩ +
        total (groupVerts ⟨x.val, by omega⟩) (fun v => if S v then 1 else 0) := by
      unfold grpPairs grpOdds
      rw [← total_scale_left, ← total_add, ← total_scale_left, ← total_add, ← total_add]
      apply total_congr; intro v hv; rw [hC_bot_eq _ v hv]; omega
    have hSz := hS_grp_size ⟨x.val, by omega⟩
    simp only [x.isLt, ↓reduceIte] at hSz
    have hCp := hC_grpPairs ⟨x.val, by omega⟩
    dsimp only [rOf] at *; omega
  -- Plug into `hC_fail`: `botPool C < total I rOf`!
  have hC_rhs : total I (fun i => (2 - C (.mid i) % 2) + ((2 - C (.mid i) % 2) - grpPairs C i - grpOdds C i)) =
      total I rOf := total_congr hC_I_zero_def
  rw [hC_rhs] at hC_fail
  -- Now evaluate `botPool C`: `C .vx = A .vx + (q - botSetSize S)` and `∑ grpPairs C = P_3 + o_3`!
  have hC_vx : C .vx = A .vx + (q - botSetSize S) := by
    unfold C addBoard halfFloor; rw [hvx']; omega
  have hC_pool : botPool C = (A .vx + (q - botSetSize S)) / 2 +
      total (List.finRange (m + m)) (grpPairs A) + total (List.finRange (m + m)) (grpOdds A) := by
    unfold botPool; rw [hC_vx, total_congr (fun i _ => hC_grpPairs i), total_add]; omega
  -- Evaluate `botSetSize S = o_3 + ∑_{i ∈ I} b_i`, where `b_i = rOf i - grpOdds A i ≤ rOf i`!
  let o2 := total (List.finRange (m + m)) (fun i => A (.mid i) % 2)
  let o3 := total (List.finRange (m + m)) (grpOdds A)
  let P3 := total (List.finRange (m + m)) (grpPairs A)
  have hS_total : botSetSize S = o3 + total I (fun i => rOf i - grpOdds A i) := by
    unfold botSetSize o3
    rw [total_congr (fun i _ => hS_grp_size i), total_add]
    congr 1
    rw [total_finRange_split N' (m + m - N') (by omega : m + m = N' + (m + m - N'))]
    have h1 : total (List.finRange N') (fun x : Fin N' =>
        if (⟨x.val, by omega⟩ : Fin (m + m)).val < N' then rOf ⟨x.val, by omega⟩ - grpOdds A ⟨x.val, by omega⟩ else 0) =
        total I (fun i => rOf i - grpOdds A i) := by
      simp only [I, total_map]; exact total_congr (fun x _ => by simp [x.isLt])
    have h2 : total (List.finRange (m + m - N')) (fun x : Fin (m + m - N') =>
        if (⟨N' + x.val, by omega⟩ : Fin (m + m)).val < N' then rOf ⟨N' + x.val, by omega⟩ - grpOdds A ⟨N' + x.val, by omega⟩ else 0) = 0 :=
      total_zero_of_all_zero (fun x _ => by simp [show ¬ (N' + x.val < N') by omega])
    omega
  -- Exact mass decomposition of `A` and `Bq`:
  have hA_mass : mass G A = total (List.finRange (D - 3)) (upMass A) + 2 * midPairs A + o2 + 2 * P3 + o3 + A .vx := by
    change total (LambdaTTF D s m m).verts A = _
    rw [lambda_total_eq, hAv0, Nat.zero_add]
    have hmid_eq : total (List.finRange (m + m)) (fun i => A (.mid i)) = 2 * midPairs A + o2 := by
      unfold midPairs o2; rw [← total_scale_left, ← total_add]; exact total_congr (fun _ _ => by omega)
    have hbot_eq := total_bot_eq_sum_groups A
    have hgrp_eq : total (List.finRange (m + m)) (fun i => total (groupVerts i) A) = 2 * P3 + o3 := by
      unfold P3 o3; rw [← total_scale_left, ← total_add]
      apply total_congr; intro i _; unfold grpPairs grpOdds
      rw [← total_scale_left, ← total_add]; exact total_congr (fun _ _ => by omega)
    unfold upMass; dsimp only [m] at hmid_eq hbot_eq hgrp_eq ⊢; omega
  have hord : G.order = 2 + sumUp D s + 6 * m := by unfold G LambdaCanon; rw [lambda_order]; omega
  have hBq_mass : mass G Bq = 4 * m + 2 * q + 1 := by
    have hbot0 : botSetSize (D := D) (s := s) (r3 := m) (r1 := m) (fun _ => false) = 0 :=
      total_zero_of_all_zero (fun _ _ => total_zero_of_all_zero (fun _ _ => rfl))
    have hm := (lambdaBqS_mass_and_odd (D := D) (s := s) (r3 := m) (r1 := m) q (fun _ => false)).1
    rw [hbot0] at hm
    change mass (LambdaTTF D s m m) (lambdaBqS q (fun _ => false)) = 4 * m + 2 * q + 1
    omega
  -- Final 3-line key inequality: `o2 + 2 * ∑_I r_i + ∑_I (r_i - o_{3,i}) ≤ 6 N' + (2m - N') = 2m + 5 N' ≤ 5m + 2 N'`!
  have hkey_I : o2 + 2 * total I rOf + total I (fun i => rOf i - grpOdds A i) ≤ 2 * m + 5 * N' := by
    have ho2_split : o2 =
        total (List.finRange N') (fun x : Fin N' => A (.mid ⟨x.val, by omega⟩) % 2) +
        total (List.finRange (m + m - N')) (fun x : Fin (m + m - N') => A (.mid ⟨N' + x.val, by omega⟩) % 2) :=
      total_finRange_split N' (m + m - N') (by omega : m + m = N' + (m + m - N')) (fun i : Fin (m + m) => A (.mid i) % 2)
    have hhead : total (List.finRange N') (fun x : Fin N' => A (.mid ⟨x.val, by omega⟩) % 2) +
        2 * total I rOf + total I (fun i => rOf i - grpOdds A i) ≤ 6 * N' := by
      simp only [I, total_map]
      rw [← total_scale_left, ← total_add, ← total_add]
      have hle := total_le_on (List.finRange N') _ (fun _ => 6) (fun x _ => by
        change A (.mid ⟨x.val, by omega⟩) % 2 + 2 * rOf ⟨x.val, by omega⟩ +
          (rOf ⟨x.val, by omega⟩ - grpOdds A ⟨x.val, by omega⟩) ≤ 6
        dsimp only [rOf]; omega)
      rw [total_const_list, List.length_finRange] at hle; omega
    have htail : total (List.finRange (m + m - N')) (fun x : Fin (m + m - N') => A (.mid ⟨N' + x.val, by omega⟩) % 2) ≤ 2 * m - N' := by
      have hle := total_le_on (List.finRange (m + m - N'))
        (fun x : Fin (m + m - N') => A (.mid ⟨N' + x.val, by omega⟩) % 2) (fun _ => 1) (fun _ _ => by omega)
      rw [total_const_list, List.length_finRange] at hle; omega
    omega
  -- Exact zero-margin contradiction (`7m ≤ 7m`, `3*(m - N') ≥ 0`)!
  have hsum' : mass G A + mass G Bq = 2 * G.order := hsum
  dsimp only [m, N', N, o2, o3, P3] at *
  omega

end GraphPebbling.PaperD

