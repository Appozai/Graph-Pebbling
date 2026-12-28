import GateCoverSharp

open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub.GateRow Prepub.Diagonal Prepub.Charge Prepub.Demand Prepub.Barrier Prepub.Product

namespace Prepub.GateSharp

set_option maxHeartbeats 2000000

/-! ### Part 4: Diameter-3 Global Refutation of `GateCoverPrice.Certificate` (`G10_diam3`) -/

/-- Adjacency of the 10-vertex, 2-connected, Hamiltonian, exact-diameter-3 graph `G10_diam3`.
    Vertices `{0..9}` with `L_1(0) = {1, 2}`, `L_2(0) = {3, 4, 5}`, `L_3(0) = {6, 7, 8, 9}`,
    where `6, 8 ∈ L_3(0)` only see gate `2` (`3, 5 ∈ N(2)`), while `{3, 5, 7, 9} = K_4`. -/
def g10Adj (u v : Fin 10) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => true
  | 1, 4 | 4, 1 | 2, 3 | 3, 2 | 2, 5 | 5, 2 => true
  | 3, 5 | 5, 3 | 3, 7 | 7, 3 | 3, 8 | 8, 3 | 3, 9 | 9, 3 => true
  | 4, 7 | 7, 4 | 4, 9 | 9, 4 => true
  | 5, 6 | 6, 5 | 5, 7 | 7, 5 | 5, 9 | 9, 5 => true
  | 6, 8 | 8, 6 | 7, 9 | 9, 7 => true
  | _, _ => false

def G10_diam3 : Graph (Fin 10) where
  verts := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  nodup := by decide
  complete := fun x => by revert x; decide
  adj := fun u v => g10Adj u v = true
  symm := by intro u v h; revert u v h; decide
  irrefl := by intro u h; revert u h; decide

instance (u v : Fin 10) : Decidable (G10_diam3.adj u v) :=
  inferInstanceAs (Decidable (g10Adj u v = true))

/-- Hamiltonian 10-cycle `0 - 1 - 4 - 7 - 9 - 5 - 6 - 8 - 3 - 2 - 0` in `G10_diam3`. -/
def g10Cyc (i : Fin 10) : Fin 10 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 7 | 4 => 9
  | 5 => 5 | 6 => 6 | 7 => 8 | 8 => 3 | _ => 2

def g10Pos (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 0 | 1 => 1 | 4 => 2 | 7 => 3 | 9 => 4
  | 5 => 5 | 6 => 6 | 8 => 7 | 3 => 8 | _ => 9

theorem g10Cyc_pos : ∀ v : Fin 10, g10Cyc (g10Pos v) = v := by decide
theorem g10Pos_cyc : ∀ i : Fin 10, g10Pos (g10Cyc i) = i := by decide
theorem g10Cyc_adj : ∀ i : Fin 10,
    G10_diam3.adj (g10Cyc i) (g10Cyc ⟨(i.val + 1) % 10, Nat.mod_lt _ (by decide)⟩) := by decide

private theorem cyc_walkAvoid (S : List (Fin 10)) (i : Fin 10) :
    ∀ k : Nat,
      (∀ t ≤ k, g10Cyc ⟨(i.val + t) % 10, Nat.mod_lt _ (by decide)⟩ ∉ S) →
      WalkAvoid G10_diam3 S (g10Cyc i) (g10Cyc ⟨(i.val + k) % 10, Nat.mod_lt _ (by decide)⟩)
  | 0, h => by
    have hi : (⟨(i.val + 0) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    rw [hi]
    have h0 := h 0 (Nat.le_refl 0)
    rw [hi] at h0
    exact .refl h0
  | k + 1, h => by
    let j : Fin 10 := ⟨(i.val + 1) % 10, Nat.mod_lt _ (by decide)⟩
    have hj_eq : ∀ t, (j.val + t) % 10 = (i.val + (t + 1)) % 10 := by
      intro t; dsimp only [j]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 t]
    have hsub := cyc_walkAvoid S j k (fun t ht => by
      have heq : (⟨(j.val + t) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) =
          ⟨(i.val + (t + 1)) % 10, Nat.mod_lt _ (by decide)⟩ := Fin.ext (hj_eq t)
      rw [heq]; exact h (t + 1) (by omega))
    have hend : (⟨(j.val + k) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) =
        ⟨(i.val + (k + 1)) % 10, Nat.mod_lt _ (by decide)⟩ := Fin.ext (hj_eq k)
    rw [hend] at hsub
    have h0 : g10Cyc i ∉ S := by
      have hi : (⟨(i.val + 0) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      have hh := h 0 (Nat.zero_le _)
      rwa [hi] at hh
    exact .step h0 (g10Cyc_adj i) hsub

private theorem walkAvoid_weaken {S : List (Fin 10)} {a b : Fin 10}
    (hw : WalkAvoid G10_diam3 S a b) : WalkAvoid G10_diam3 [] a b := by
  induction hw with
  | refl _ => exact .refl (by simp)
  | step _ e _ ih => exact .step (by simp) e ih

private theorem walkAvoid_trans {S : List (Fin 10)} {a b c : Fin 10}
    (h1 : WalkAvoid G10_diam3 S a b) (h2 : WalkAvoid G10_diam3 S b c) :
    WalkAvoid G10_diam3 S a c := by
  induction h1 with
  | refl _ => exact h2
  | step hp e _ ih => exact .step hp e (ih h2)

private theorem walkAvoid_symm {S : List (Fin 10)} {a b : Fin 10}
    (hw : WalkAvoid G10_diam3 S a b) : WalkAvoid G10_diam3 S b a := by
  induction hw with
  | refl hx => exact .refl hx
  | @step u v w hx e rest ih =>
    have hy : v ∉ S := by cases rest with | refl hy => exact hy | step hy _ _ => exact hy
    exact walkAvoid_trans ih (.step hy (G10_diam3.symm e) (.refl hx))

/-- `G10_diam3` is 2-connected (`IsKConnected G10_diam3 2`), via its Hamiltonian 10-cycle. -/
theorem G10_diam3_two_connected : IsKConnected G10_diam3 2 := by
  refine ⟨by decide, ?_⟩
  intro S hSlen u v hu hv
  have hwalk_from_to : ∀ (w : Fin 10), u ≠ w → v ≠ w → WalkAvoid G10_diam3 [w] u v := by
    intro w huw hvw
    let iw := g10Pos w
    let iu := g10Pos u
    let iv := g10Pos v
    let du := (iu.val + 10 - iw.val) % 10
    let dv := (iv.val + 10 - iw.val) % 10
    have hdu_pos : 0 < du ∧ du < 10 := by
      have hne : iu.val ≠ iw.val := fun eq => huw (by
        rw [← g10Cyc_pos u, ← g10Cyc_pos w]; exact congrArg g10Cyc (Fin.ext eq))
      dsimp only [du]; omega
    have hdv_pos : 0 < dv ∧ dv < 10 := by
      have hne : iv.val ≠ iw.val := fun eq => hvw (by
        rw [← g10Cyc_pos v, ← g10Cyc_pos w]; exact congrArg g10Cyc (Fin.ext eq))
      dsimp only [dv]; omega
    have hwalk_dir : ∀ (a b : Fin 10),
        let da := (g10Pos a).val + 10 - iw.val
        let db := (g10Pos b).val + 10 - iw.val
        0 < da % 10 → da % 10 ≤ db % 10 → db % 10 < 10 →
        WalkAvoid G10_diam3 [w] a b := by
      intro a b da db hda hab hdb
      let ia := g10Pos a
      let ib := g10Pos b
      let k := db % 10 - da % 10
      have hw_cyc := cyc_walkAvoid [w] ia k (fun t ht => by
        simp only [List.mem_singleton]
        intro heq
        have hpos_eq : (⟨(ia.val + t) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = iw := by
          have := congrArg g10Pos heq; simpa [g10Pos_cyc] using this
        have hval := congrArg Fin.val hpos_eq
        dsimp only at hval
        dsimp only [da, db, k, ia, ib] at hda hab hdb ht
        omega)
      have hend : (⟨(ia.val + k) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = ib := by
        apply Fin.ext; dsimp only [da, db, k, ia, ib] at hda hab hdb ⊢; omega
      rw [g10Cyc_pos, hend, g10Cyc_pos] at hw_cyc
      exact hw_cyc
    by_cases hle : du ≤ dv
    · exact hwalk_dir u v hdu_pos.1 hle hdv_pos.2
    · exact walkAvoid_symm (hwalk_dir v u hdv_pos.1 (by omega) hdu_pos.2)
  cases S with
  | nil =>
    have hex : ∃ w : Fin 10, u ≠ w ∧ v ≠ w := by
      by_cases h0 : u ≠ 0 ∧ v ≠ 0
      · exact ⟨0, h0⟩
      · by_cases h1 : u ≠ 1 ∧ v ≠ 1
        · exact ⟨1, h1⟩
        · exact ⟨2, by omega, by omega⟩
    obtain ⟨w, huw, hvw⟩ := hex
    exact walkAvoid_weaken (hwalk_from_to w huw hvw)
  | cons w rest =>
    cases rest with
    | nil =>
      exact hwalk_from_to w (fun eq => hu (by simp [eq])) (fun eq => hv (by simp [eq]))
    | cons _ _ => simp only [List.length_cons] at hSlen; omega

theorem G10_diam3_connected : Connected G10_diam3 := by
  intro u v
  have hw := G10_diam3_two_connected.2 [] (by decide) u v (by simp) (by simp)
  induction hw with
  | refl _ => exact ⟨0, .refl _⟩
  | step _ e _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .step e hk⟩

/-- Next-hop table certifying every pair in `G10_diam3` has distance `≤ 3`. -/
def g10Next (u v : Fin 10) : Fin 10 :=
  if u = v then u
  else if g10Adj u v then v
  else match u.val, v.val with
  | 0, 4 => 1 | 0, 7 => 1 | 0, 9 => 1 | 0, _ => 2
  | 1, 3 => 2 | 1, 5 => 2 | 1, 6 => 2 | 1, 8 => 2 | 1, _ => 4
  | 2, 4 => 1 | 2, 8 => 3 | 2, _ => 5
  | 3, 0 => 2 | 3, 1 => 2 | 3, 4 => 7 | 3, _ => 5
  | 4, 0 => 1 | 4, 2 => 1 | 4, 3 => 7 | 4, 5 => 7 | 4, 6 => 7 | 4, _ => 7
  | 5, 0 => 2 | 5, 1 => 2 | 5, 4 => 7 | 5, _ => 3
  | 6, 3 => 8 | 6, _ => 5
  | 7, 0 => 4 | 7, 1 => 4 | 7, 2 => 3 | 7, 6 => 5 | 7, _ => 3
  | 8, 5 => 6 | 8, _ => 3
  | _, 0 => 4 | _, 1 => 4 | _, 2 => 3 | _, 6 => 5 | _, _ => 3

theorem g10Next_valid : ∀ u v : Fin 10,
    u = v ∨ (G10_diam3.adj u (g10Next u v) ∧
      (g10Next u v = v ∨
        (G10_diam3.adj (g10Next u v) (g10Next (g10Next u v) v) ∧
          (g10Next (g10Next u v) v = v ∨
            G10_diam3.adj (g10Next (g10Next u v) v) v)))) := by decide

theorem G10_diam3_walk_le_3 (u v : Fin 10) : ∃ k, k ≤ 3 ∧ WalkLen G10_diam3 u v k := by
  rcases g10Next_valid u v with rfl | ⟨e1, h2⟩
  · exact ⟨0, by decide, .refl u⟩
  · rcases h2 with h2eq | ⟨e2, h3⟩
    · rw [h2eq] at e1; exact ⟨1, by decide, .step e1 (.refl v)⟩
    · rcases h3 with h3eq | e3
      · rw [h3eq] at e2; exact ⟨2, by decide, .step e1 (.step e2 (.refl v))⟩
      · exact ⟨3, by decide, .step e1 (.step e2 (.step e3 (.refl v)))⟩

private theorem walkLen_eq_zero {a b : Fin 10} (hw : WalkLen G10_diam3 a b 0) : a = b := by
  cases hw; rfl

private theorem walkLen_eq_one {a b : Fin 10} (hw : WalkLen G10_diam3 a b 1) : G10_diam3.adj a b := by
  cases hw with | step e hw1 => rw [walkLen_eq_zero hw1] at e; exact e

private theorem walkLen_eq_two {a b : Fin 10} (hw : WalkLen G10_diam3 a b 2) :
    ∃ y, G10_diam3.adj a y ∧ G10_diam3.adj y b := by
  cases hw with | step e1 hw1 => exact ⟨_, e1, walkLen_eq_one hw1⟩

/-- `G10_diam3` has exact diameter `3`, attained at `d(0, 6) = 3`. -/
theorem G10_diam3_diam_three : HasDiam G10_diam3 3 := by
  refine ⟨G10_diam3_walk_le_3, 0, 6, ?_, ?_⟩
  · exact .step (by decide : G10_diam3.adj 0 2)
      (.step (by decide : G10_diam3.adj 2 5)
        (.step (by decide : G10_diam3.adj 5 6) (.refl 6)))
  · intro k hw
    match k with
    | 0 => exact False.elim (by have := walkLen_eq_zero hw; revert this; decide)
    | 1 => exact False.elim (by have := walkLen_eq_one hw; revert this; decide)
    | 2 =>
      have h2 := walkLen_eq_two hw
      have hno : ¬ ∃ y : Fin 10, G10_diam3.adj 0 y ∧ G10_diam3.adj y 6 := by decide
      exact False.elim (hno h2)
    | k + 3 => omega

/-! #### Pure Tree-Inequality Certificates for `π(G10_diam3) ≤ 12` (Zero Enumeration) -/

/-- Flat 10-coordinate representation of a board on `Fin 10` for zero-overhead reduction. -/
structure Vec10 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat

def Vec10.get (b : Vec10) (i : Fin 10) : Nat :=
  match i.val with
  | 0 => b.v0 | 1 => b.v1 | 2 => b.v2 | 3 => b.v3 | 4 => b.v4
  | 5 => b.v5 | 6 => b.v6 | 7 => b.v7 | 8 => b.v8 | _ => b.v9

def Vec10.set (b : Vec10) (i : Fin 10) (val : Nat) : Vec10 :=
  match i.val with
  | 0 => { b with v0 := val } | 1 => { b with v1 := val } | 2 => { b with v2 := val }
  | 3 => { b with v3 := val } | 4 => { b with v4 := val } | 5 => { b with v5 := val }
  | 6 => { b with v6 := val } | 7 => { b with v7 := val } | 8 => { b with v8 := val }
  | _ => { b with v9 := val }

def ofBoard10 (C : Board (Fin 10)) : Vec10 :=
  ⟨C 0, C 1, C 2, C 3, C 4, C 5, C 6, C 7, C 8, C 9⟩

private theorem fin10_cases {P : Fin 10 → Prop} (i : Fin 10)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : P i := by
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 := by omega
  rcases hi with h | h | h | h | h | h | h | h | h | h
  · exact (Fin.ext h : i = 0) ▸ h0
  · exact (Fin.ext h : i = 1) ▸ h1
  · exact (Fin.ext h : i = 2) ▸ h2
  · exact (Fin.ext h : i = 3) ▸ h3
  · exact (Fin.ext h : i = 4) ▸ h4
  · exact (Fin.ext h : i = 5) ▸ h5
  · exact (Fin.ext h : i = 6) ▸ h6
  · exact (Fin.ext h : i = 7) ▸ h7
  · exact (Fin.ext h : i = 8) ▸ h8
  · exact (Fin.ext h : i = 9) ▸ h9

theorem ofBoard10_get (C : Board (Fin 10)) : (ofBoard10 C).get = C := by
  funext i; revert i; exact fun i => fin10_cases (P := fun x => (ofBoard10 C).get x = C x) i
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem Vec10.get_set_k (k : Fin 10) (b : Vec10) (val : Nat) (j : Fin 10)
    (h0 : (b.set k val).get 0 = if (0 : Fin 10) = k then val else b.get 0)
    (h1 : (b.set k val).get 1 = if (1 : Fin 10) = k then val else b.get 1)
    (h2 : (b.set k val).get 2 = if (2 : Fin 10) = k then val else b.get 2)
    (h3 : (b.set k val).get 3 = if (3 : Fin 10) = k then val else b.get 3)
    (h4 : (b.set k val).get 4 = if (4 : Fin 10) = k then val else b.get 4)
    (h5 : (b.set k val).get 5 = if (5 : Fin 10) = k then val else b.get 5)
    (h6 : (b.set k val).get 6 = if (6 : Fin 10) = k then val else b.get 6)
    (h7 : (b.set k val).get 7 = if (7 : Fin 10) = k then val else b.get 7)
    (h8 : (b.set k val).get 8 = if (8 : Fin 10) = k then val else b.get 8)
    (h9 : (b.set k val).get 9 = if (9 : Fin 10) = k then val else b.get 9) :
    (b.set k val).get j = if j = k then val else b.get j :=
  fin10_cases (P := fun x => (b.set k val).get x = if x = k then val else b.get x) j
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9

theorem Vec10.get_set (b : Vec10) (i j : Fin 10) (val : Nat) :
    (b.set i val).get j = if j = i then val else b.get j :=
  fin10_cases (P := fun x => (b.set x val).get j = if j = x then val else b.get j) i
    (Vec10.get_set_k 0 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Vec10.get_set_k 1 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Vec10.get_set_k 2 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Vec10.get_set_k 3 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Vec10.get_set_k 4 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Vec10.get_set_k 5 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Vec10.get_set_k 6 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Vec10.get_set_k 7 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Vec10.get_set_k 8 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Vec10.get_set_k 9 b val j rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

inductive PebCmd10 where
  | pushOne (u v : Fin 10)
  | pushAll (u v : Fin 10)

def execCmd10 (c : PebCmd10) (b : Vec10) : Vec10 :=
  match c with
  | .pushOne u v =>
    if 2 ≤ b.get u then (b.set u (b.get u - 2)).set v (b.get v + 1) else b
  | .pushAll u v =>
    (b.set u (b.get u % 2)).set v (b.get v + b.get u / 2)

def runProg10 : List PebCmd10 → Vec10 → Vec10
  | [], b => b
  | c :: rest, b => runProg10 rest (execCmd10 c b)

def validCmd10 : PebCmd10 → Bool
  | .pushOne u v => g10Adj u v
  | .pushAll u v => g10Adj u v

theorem execCmd10_reach {c : PebCmd10} (hv : validCmd10 c = true) (b : Vec10) :
    Reach G10_diam3 b.get (execCmd10 c b).get := by
  cases c with
  | pushOne u v =>
    dsimp only [execCmd10, validCmd10] at hv ⊢
    have hadj : G10_diam3.adj u v := hv
    have huv : u ≠ v := fun h => G10_diam3.irrefl v (h ▸ hadj)
    by_cases h2 : 2 ≤ b.get u
    · simp only [h2, ↓reduceIte]
      refine .tail (.refl b.get) ⟨u, v, hadj, h2, ?_, ?_, ?_⟩
      · rw [Vec10.get_set]; simp only [huv, ↓reduceIte]; rw [Vec10.get_set]; simp only [↓reduceIte]; omega
      · rw [Vec10.get_set]; simp only [↓reduceIte]
      · intro w hwu hwv; rw [Vec10.get_set]; simp only [hwv, ↓reduceIte]; rw [Vec10.get_set]; simp only [hwu, ↓reduceIte]
    · simp only [h2, ↓reduceIte]; exact .refl b.get
  | pushAll u v =>
    dsimp only [execCmd10, validCmd10] at hv ⊢
    have hadj : G10_diam3.adj u v := hv
    have huv : u ≠ v := fun h => G10_diam3.irrefl v (h ▸ hadj)
    let k := b.get u / 2
    let R : Board (Fin 10) := fun x => if x = u then b.get u % 2 else b.get x
    have hC : b.get = addBoard (single u (2 * k)) R := by
      funext x; by_cases e : x = u
      · subst e; simp only [addBoard, single, R, ↓reduceIte, k]; omega
      · simp only [addBoard, single, R, e, ↓reduceIte, Nat.zero_add]
    have hD : ((b.set u (b.get u % 2)).set v (b.get v + b.get u / 2)).get =
        addBoard (single v k) R := by
      funext x
      rw [Vec10.get_set]
      by_cases ev : x = v
      · subst ev; simp only [addBoard, single, R, ↓reduceIte, Ne.symm huv, k]; omega
      · simp only [ev, ↓reduceIte]; rw [Vec10.get_set]
        by_cases eu : x = u
        · subst eu; simp only [addBoard, single, R, ev, ↓reduceIte, Nat.zero_add]
        · simp only [addBoard, single, R, eu, ev, ↓reduceIte, Nat.zero_add]
    rw [hD, hC]
    exact reach_add_right G10_diam3 R (reach_edge_push G10_diam3 hadj k)

theorem runProg10_reach (prog : List PebCmd10) (hv : prog.all validCmd10 = true) (b : Vec10) :
    Reach G10_diam3 b.get (runProg10 prog b).get := by
  induction prog generalizing b with
  | nil => exact .refl b.get
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    exact reach_trans (execCmd10_reach hv.1 b) (ih hv.2 (execCmd10 c b))

theorem runProg10_zero {r : Fin 10} {C : Board (Fin 10)} (hfail : ¬ Solves G10_diam3 C r)
    (prog : List PebCmd10) (hv : prog.all validCmd10 = true) :
    (runProg10 prog (ofBoard10 C)).get r = 0 := by
  by_cases h0 : (runProg10 prog (ofBoard10 C)).get r = 0
  · exact h0
  · have hr := runProg10_reach prog hv (ofBoard10 C)
    rw [ofBoard10_get] at hr
    exact False.elim (hfail ⟨(runProg10 prog (ofBoard10 C)).get, hr, by omega⟩)

theorem runProg10_one_zero {r : Fin 10} (u v : Fin 10) {C : Board (Fin 10)} (hfail : ¬ Solves G10_diam3 C r)
    (hu : 2 ≤ C u) (huv : g10Adj u v = true) (edges : List (Fin 10 × Fin 10))
    (hv : (edges.map (fun e => PebCmd10.pushAll e.1 e.2)).all validCmd10 = true) :
    (runProg10 (edges.map (fun e => PebCmd10.pushAll e.1 e.2))
      (((ofBoard10 C).set u (C u - 2)).set v (C v + 1))).get r = 0 := by
  have h1 : Reach G10_diam3 (ofBoard10 C).get
      (((ofBoard10 C).set u (C u - 2)).set v (C v + 1)).get := by
    have hcmd := execCmd10_reach (c := .pushOne u v) huv (ofBoard10 C)
    dsimp only [execCmd10] at hcmd
    have hget : (ofBoard10 C).get u = C u := congrFun (ofBoard10_get C) u
    have hgetv : (ofBoard10 C).get v = C v := congrFun (ofBoard10_get C) v
    rw [hget, hgetv] at hcmd
    simp only [hu, ↓reduceIte] at hcmd
    exact hcmd
  have h2 := runProg10_reach _ hv (((ofBoard10 C).set u (C u - 2)).set v (C v + 1))
  have hr := reach_trans h1 h2
  rw [ofBoard10_get] at hr
  by_cases h0 : (runProg10 (edges.map (fun e => PebCmd10.pushAll e.1 e.2))
      (((ofBoard10 C).set u (C u - 2)).set v (C v + 1))).get r = 0
  · exact h0
  · exact False.elim (hfail ⟨_, hr, by omega⟩)

theorem runProg10_two_zero {r : Fin 10} (u1 v1 u2 v2 : Fin 10) {C : Board (Fin 10)}
    (hfail : ¬ Solves G10_diam3 C r)
    (hu1 : 2 ≤ C u1) (hu2 : 2 ≤ C u2)
    (h12u : (((ofBoard10 C).set u1 (C u1 - 2)).set v1 (C v1 + 1)).get u2 = C u2)
    (h12v : (((ofBoard10 C).set u1 (C u1 - 2)).set v1 (C v1 + 1)).get v2 = C v2)
    (he1 : g10Adj u1 v1 = true) (he2 : g10Adj u2 v2 = true)
    (edges : List (Fin 10 × Fin 10))
    (hv : (edges.map (fun e => PebCmd10.pushAll e.1 e.2)).all validCmd10 = true) :
    (runProg10 (edges.map (fun e => PebCmd10.pushAll e.1 e.2))
      (((((ofBoard10 C).set u1 (C u1 - 2)).set v1 (C v1 + 1)).set u2 (C u2 - 2)).set v2 (C v2 + 1))).get r = 0 := by
  let b1 := ((ofBoard10 C).set u1 (C u1 - 2)).set v1 (C v1 + 1)
  have h1 : Reach G10_diam3 (ofBoard10 C).get b1.get := by
    have hcmd := execCmd10_reach (c := .pushOne u1 v1) he1 (ofBoard10 C)
    dsimp only [execCmd10] at hcmd
    have hgu : (ofBoard10 C).get u1 = C u1 := congrFun (ofBoard10_get C) u1
    have hgv : (ofBoard10 C).get v1 = C v1 := congrFun (ofBoard10_get C) v1
    rw [hgu, hgv] at hcmd
    simp only [hu1, ↓reduceIte] at hcmd
    exact hcmd
  have h2 : Reach G10_diam3 b1.get ((b1.set u2 (C u2 - 2)).set v2 (C v2 + 1)).get := by
    have hcmd := execCmd10_reach (c := .pushOne u2 v2) he2 b1
    dsimp only [execCmd10] at hcmd
    rw [h12u, h12v] at hcmd
    simp only [hu2, ↓reduceIte] at hcmd
    exact hcmd
  have h3 := runProg10_reach _ hv ((b1.set u2 (C u2 - 2)).set v2 (C v2 + 1))
  have hr := reach_trans (reach_trans h1 h2) h3
  rw [ofBoard10_get] at hr
  by_cases h0 : (runProg10 (edges.map (fun e => PebCmd10.pushAll e.1 e.2))
      ((b1.set u2 (C u2 - 2)).set v2 (C v2 + 1))).get r = 0
  · exact h0
  · exact False.elim (hfail ⟨_, hr, by omega⟩)

def mkTreeProg10 (push : Option (Fin 10 × Fin 10)) (edges : List (Fin 10 × Fin 10)) :
    List PebCmd10 :=
  match push with
  | none => edges.map (fun e => PebCmd10.pushAll e.1 e.2)
  | some (u, v) => PebCmd10.pushOne u v :: edges.map (fun e => PebCmd10.pushAll e.1 e.2)

/-- Automorphism 1 of `G10_diam3`: swaps `3 ↔ 5` and `6 ↔ 8`. -/
def g10Phi1Fun (v : Fin 10) : Fin 10 :=
  match v.val with
  | 3 => 5 | 5 => 3 | 6 => 8 | 8 => 6 | _ => v

def g10Phi1 : GraphIso G10_diam3 G10_diam3 where
  toFun := g10Phi1Fun
  invFun := g10Phi1Fun
  left_inv := by decide
  right_inv := by decide
  map_adj := by intro u v h; revert u v h; decide
  inv_adj := by intro u v h; revert u v h; decide

/-- Automorphism 2 of `G10_diam3`: swaps `7 ↔ 9`. -/
def g10Phi2Fun (v : Fin 10) : Fin 10 :=
  match v.val with
  | 7 => 9 | 9 => 7 | _ => v

def g10Phi2 : GraphIso G10_diam3 G10_diam3 where
  toFun := g10Phi2Fun
  invFun := g10Phi2Fun
  left_inv := by decide
  right_inv := by decide
  map_adj := by intro u v h; revert u v h; decide
  inv_adj := by intro u v h; revert u v h; decide

private theorem piRooted_iso_le (iso : GraphIso G10_diam3 G10_diam3) (r : Fin 10) {p : Nat}
    (hp : piRooted G10_diam3 G10_diam3_connected (iso.toFun r) 1 ≤ p) :
    piRooted G10_diam3 G10_diam3_connected r 1 ≤ p := by
  apply piRooted_le_of_upper; intro C hC
  have hmap : mass G10_diam3 (iso.mapBoard C) ≥ piRooted G10_diam3 G10_diam3_connected (iso.toFun r) 1 := by
    rw [iso.mapBoard_mass]; omega
  have hdel := (piRooted_spec G10_diam3 G10_diam3_connected (iso.toFun r) 1).1 (iso.mapBoard C) hmap
  have hback := iso.symm.map_delivers hdel
  have hinv : iso.symm.mapBoard (iso.mapBoard C) = C := by
    funext x; change C (iso.invFun (iso.toFun x)) = C x; rw [iso.left_inv]
  have hroot : iso.symm.toFun (iso.toFun r) = r := iso.left_inv r
  rw [hinv, hroot] at hback
  exact hback

private theorem mass_G10 (C : Board (Fin 10)) :
    mass G10_diam3 C = C 0 + C 1 + C 2 + C 3 + C 4 + C 5 + C 6 + C 7 + C 8 + C 9 := by
  unfold mass G10_diam3
  simp only [total_cons, total_nil]
  omega

private theorem d_eq0_3 {a b c d : Nat} (h : a + b / 2 + c / 2 + d / 2 = 0) :
    a = 0 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 := by omega
private theorem d_eq0_4 {a b c d e : Nat} (h : a + b / 2 + c / 2 + d / 2 + e / 2 = 0) :
    a = 0 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 := by omega
private theorem d_eq0_5 {a b c d e f : Nat} (h : a + b / 2 + c / 2 + d / 2 + e / 2 + f / 2 = 0) :
    a = 0 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 := by omega
private theorem d_le1_1 {a b : Nat} (h : a + b / 2 ≤ 1) : 2 * a + b ≤ 3 := by omega
private theorem d_le1_2 {a b c : Nat} (h : a + b / 2 + c / 2 ≤ 1) :
    (a = 1 ∧ b ≤ 1 ∧ c ≤ 1) ∨ (a = 0 ∧ b ≤ 3 ∧ c ≤ 1) ∨ (a = 0 ∧ b ≤ 1 ∧ c ≤ 3) := by omega
private theorem d_add_le1_r {a b c : Nat} (h : a + b + c / 2 ≤ 1) : 2 * a + 2 * b + c ≤ 3 := by omega
private theorem d_spec (a : Nat) : ∃ q : Nat, 2 * q ≤ a ∧ a ≤ 2 * q + 1 ∧ a / 2 = q :=
  ⟨a / 2, by omega, by omega, rfl⟩

/-- Root 2 upper bound: `π(G10_diam3, 2) ≤ 12` via 2 verified `Vec10` pebbling programs. -/
theorem G10_diam3_root2_le_12 :
    piRooted G10_diam3 G10_diam3_connected 2 1 ≤ 12 := by
  apply piRooted_le_of_upper; intro C hC
  apply Classical.byContradiction; intro hfail
  have hm := mass_G10 C
  have h0 : C 2 + C 0 / 2 + (C 1 + C 4 / 2) / 2 + (C 3 + C 8 / 2) / 2 +
      (C 5 + C 6 / 2 + C 7 / 2 + C 9 / 2) / 2 = 0 :=
    runProg10_zero hfail
      (mkTreeProg10 none [(0,2),(4,1),(1,2),(8,3),(3,2),(6,5),(7,5),(9,5),(5,2)]) (by decide)
  have h1 : C 2 + (C 1 + C 0 / 2 + (C 4 + C 7 / 2 + C 9 / 2) / 2) / 2 + C 3 / 2 +
      (C 5 + (C 6 + C 8 / 2) / 2) / 2 = 0 :=
    runProg10_zero hfail
      (mkTreeProg10 none [(0,1),(7,4),(9,4),(4,1),(1,2),(3,2),(8,6),(6,5),(5,2)]) (by decide)
  obtain ⟨hc2, hc0, h14, h38, h5679⟩ := d_eq0_4 h0
  obtain ⟨_, h104, hc3, h568⟩ := d_eq0_3 h1
  have hb1 := d_add_le1_r h104
  have hb2 := d_le1_1 h568
  obtain ⟨q0, _, _, eq0⟩ := d_spec (C 0)
  obtain ⟨q4, _, _, eq4⟩ := d_spec (C 4)
  obtain ⟨q6, _, _, eq6⟩ := d_spec (C 6)
  obtain ⟨q7, _, _, eq7⟩ := d_spec (C 7)
  obtain ⟨q8, _, _, eq8⟩ := d_spec (C 8)
  obtain ⟨q9, _, _, eq9⟩ := d_spec (C 9)
  rw [eq0] at hb1; rw [eq4] at h14; rw [eq8] at h38 hb2; rw [eq6] at h5679; rw [eq7, eq9] at h5679 hb1
  clear h0 h1 h104 h568 eq0 eq4 eq6 eq7 eq8 eq9
  omega

/-- Root 3 upper bound: `π(G10_diam3, 3) ≤ 12` via 2 verified `Vec10` pebbling programs. -/
theorem G10_diam3_root3_le_12 :
    piRooted G10_diam3 G10_diam3_connected 3 1 ≤ 12 := by
  apply piRooted_le_of_upper; intro C hC
  apply Classical.byContradiction; intro hfail
  have hm := mass_G10 C
  have h0 : C 3 + (C 2 + C 0 / 2 + C 1 / 2) / 2 + (C 5 + C 6 / 2) / 2 +
      (C 7 + C 4 / 2) / 2 + C 8 / 2 + C 9 / 2 = 0 :=
    runProg10_zero hfail
      (mkTreeProg10 none [(0,2),(1,2),(2,3),(6,5),(5,3),(4,7),(7,3),(8,3),(9,3)]) (by decide)
  have h1 : C 3 + (C 2 + C 0 / 2 + C 1 / 2) / 2 + C 5 / 2 + C 7 / 2 +
      (C 8 + C 6 / 2) / 2 + (C 9 + C 4 / 2) / 2 = 0 :=
    runProg10_zero hfail
      (mkTreeProg10 none [(0,2),(1,2),(2,3),(5,3),(7,3),(6,8),(8,3),(4,9),(9,3)]) (by decide)
  obtain ⟨hc3, h201, h56, h74, hc8, hc9⟩ := d_eq0_5 h0
  obtain ⟨_, _, hc5, hc7, h86, h94⟩ := d_eq0_5 h1
  obtain ⟨q0, _, _, eq0⟩ := d_spec (C 0)
  obtain ⟨q1, _, _, eq1⟩ := d_spec (C 1)
  obtain ⟨q4, _, _, eq4⟩ := d_spec (C 4)
  obtain ⟨q6, _, _, eq6⟩ := d_spec (C 6)
  rw [eq0, eq1] at h201; rw [eq4] at h74 h94; rw [eq6] at h56 h86
  clear h0 h1 eq0 eq1 eq4 eq6
  omega

/-- Root 7 upper bound: `π(G10_diam3, 7) ≤ 12` via 3 verified `Vec10` pebbling programs. -/
theorem G10_diam3_root7_le_12 :
    piRooted G10_diam3 G10_diam3_connected 7 1 ≤ 12 := by
  apply piRooted_le_of_upper; intro C hC
  apply Classical.byContradiction; intro hfail
  have hm := mass_G10 C
  have h0 : C 7 + (C 3 + C 8 / 2) / 2 + (C 4 + C 1 / 2) / 2 +
      (C 5 + (C 2 + C 0 / 2) / 2 + C 6 / 2) / 2 + C 9 / 2 = 0 :=
    runProg10_zero hfail
      (mkTreeProg10 none [(8,3),(3,7),(1,4),(4,7),(0,2),(2,5),(6,5),(5,7),(9,7)]) (by decide)
  have h1 : C 7 + (C 3 + (C 2 + C 0 / 2 + C 1 / 2) / 2 + (C 8 + C 6 / 2) / 2) / 2 +
      C 5 / 2 + (C 9 + C 4 / 2) / 2 = 0 :=
    runProg10_zero hfail
      (mkTreeProg10 none [(0,2),(1,2),(2,3),(6,8),(8,3),(3,7),(5,7),(4,9),(9,7)]) (by decide)
  have h2 : C 7 + (C 3 + C 8 / 2) / 2 + (C 4 + (C 1 + C 0 / 2) / 2) / 2 +
      (C 5 + C 2 / 2 + C 6 / 2) / 2 + C 9 / 2 = 0 :=
    runProg10_zero hfail
      (mkTreeProg10 none [(8,3),(3,7),(0,1),(1,4),(4,7),(2,5),(6,5),(5,7),(9,7)]) (by decide)
  obtain ⟨hc7, h38, h41, h5206, hc9⟩ := d_eq0_4 h0
  obtain ⟨_, h320186, hc5, h94⟩ := d_eq0_3 h1
  obtain ⟨_, _, h410, h526, _⟩ := d_eq0_4 h2
  have hb410 := d_le1_1 h410
  have hb5206 := d_le1_2 h5206
  have hb3 := d_le1_2 h320186
  obtain ⟨q0, _, _, eq0⟩ := d_spec (C 0)
  obtain ⟨q1, _, _, eq1⟩ := d_spec (C 1)
  obtain ⟨q2, _, _, eq2⟩ := d_spec (C 2)
  obtain ⟨q4, _, _, eq4⟩ := d_spec (C 4)
  obtain ⟨q6, _, _, eq6⟩ := d_spec (C 6)
  obtain ⟨q8, _, _, eq8⟩ := d_spec (C 8)
  rw [eq0] at hb410 hb5206 hb3; rw [eq1] at h41 hb3; rw [eq2] at h526
  rw [eq4] at h94; rw [eq6] at hb3 h526; rw [eq8] at h38
  clear h0 h1 h2 h5206 h320186 h410 eq0 eq1 eq2 eq4 eq6 eq8
  rcases hb5206 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases hb3 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Root 5 upper bound: `π(G10_diam3, 5) ≤ 12` via automorphism `g10Phi1`. -/
theorem G10_diam3_root5_le_12 :
    piRooted G10_diam3 G10_diam3_connected 5 1 ≤ 12 :=
  piRooted_iso_le g10Phi1 5 G10_diam3_root3_le_12

/-- Root 9 upper bound: `π(G10_diam3, 9) ≤ 12` via automorphism `g10Phi2`. -/
theorem G10_diam3_root9_le_12 :
    piRooted G10_diam3 G10_diam3_connected 9 1 ≤ 12 :=
  piRooted_iso_le g10Phi2 9 G10_diam3_root7_le_12

/-! #### Pure-Algebra LP Dual Refuting `GateRow.Certificate G10_diam3 0 12` -/

private theorem g10_up_bound (T : Strategy G10_diam3 0) {x : Fin 10}
    (hnot : ¬ Near G10_diam3 x T.hub) :
    T.w x = 0 ∨ ∃ y : Fin 10, G10_diam3.adj x y ∧ 2 * T.w x ≤ T.w y := by
  by_cases hp : 0 < T.w x
  · exact .inr (T.up x hp hnot)
  · exact .inl (by omega)

/-- **Pure-Algebra Dual Inequality on Every `GateRow.Strategy G10_diam3 0`:**
    `32 * w(6) + 32 * w(8) ≤ 3 * w(1) + 12 * w(2) + 12 * w(3) + 12 * w(5)`. -/
theorem G10_diam3_dual (T : Strategy G10_diam3 0) :
    32 * T.w 6 + 32 * T.w 8 ≤ 3 * T.w 1 + 12 * T.w 2 + 12 * T.w 3 + 12 * T.w 5 := by
  let M := max (T.w 3) (T.w 5)
  have hhub : T.hub = 0 ∨ T.hub = 1 ∨ T.hub = 2 := by
    rcases T.near with heq | hadj
    · exact .inl heq
    · exact (by decide : ∀ y : Fin 10, G10_diam3.adj y 0 → y = 0 ∨ y = 1 ∨ y = 2) T.hub hadj
  have hnot6 : ¬ Near G10_diam3 6 T.hub := by
    rcases hhub with h | h | h <;> rw [h] <;> rintro (h' | h') <;> revert h' <;> decide
  have hnot8 : ¬ Near G10_diam3 8 T.hub := by
    rcases hhub with h | h | h <;> rw [h] <;> rintro (h' | h') <;> revert h' <;> decide
  have h6 : 2 * T.w 6 ≤ T.w 5 ∨ 2 * T.w 6 ≤ T.w 8 := by
    rcases g10_up_bound T hnot6 with hz | ⟨y, e, hle⟩
    · left; omega
    · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 6 y → y = 5 ∨ y = 8) y e with rfl | rfl
      · exact .inl hle
      · exact .inr hle
  have h8 : 2 * T.w 8 ≤ T.w 3 ∨ 2 * T.w 8 ≤ T.w 6 := by
    rcases g10_up_bound T hnot8 with hz | ⟨y, e, hle⟩
    · left; omega
    · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 8 y → y = 3 ∨ y = 6) y e with rfl | rfl
      · exact .inl hle
      · exact .inr hle
  have h68 : 32 * T.w 6 + 32 * T.w 8 ≤ 12 * T.w 3 + 12 * T.w 5 + 12 * M ∧
      2 * T.w 6 ≤ M ∧ 2 * T.w 8 ≤ M := by
    dsimp only [M]
    rcases h6 with h6a | h6b <;> rcases h8 with h8a | h8b <;> omega
  suffices hM : 12 * M ≤ 3 * T.w 1 + 12 * T.w 2 by omega
  rcases hhub with h0 | h1 | h2
  · have hnot3 : ¬ Near G10_diam3 3 T.hub := by rw [h0]; rintro (h' | h') <;> revert h' <;> decide
    have hnot4 : ¬ Near G10_diam3 4 T.hub := by rw [h0]; rintro (h' | h') <;> revert h' <;> decide
    have hnot5 : ¬ Near G10_diam3 5 T.hub := by rw [h0]; rintro (h' | h') <;> revert h' <;> decide
    have hnot7 : ¬ Near G10_diam3 7 T.hub := by rw [h0]; rintro (h' | h') <;> revert h' <;> decide
    have hnot9 : ¬ Near G10_diam3 9 T.hub := by rw [h0]; rintro (h' | h') <;> revert h' <;> decide
    let K := max (T.w 7) (T.w 9)
    have hK : 2 * K ≤ T.w 4 ∨ 2 * K ≤ M := by
      have h7 : 2 * T.w 7 ≤ T.w 4 ∨ 2 * T.w 7 ≤ M ∨ 2 * T.w 7 ≤ T.w 9 := by
        rcases g10_up_bound T hnot7 with hz | ⟨y, e, hle⟩
        · left; omega
        · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 7 y → y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 9) y e
              with rfl | rfl | rfl | rfl
          · right; left; dsimp only [M]; omega
          · left; exact hle
          · right; left; dsimp only [M]; omega
          · right; right; exact hle
      have h9 : 2 * T.w 9 ≤ T.w 4 ∨ 2 * T.w 9 ≤ M ∨ 2 * T.w 9 ≤ T.w 7 := by
        rcases g10_up_bound T hnot9 with hz | ⟨y, e, hle⟩
        · left; omega
        · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 9 y → y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 7) y e
              with rfl | rfl | rfl | rfl
          · right; left; dsimp only [M]; omega
          · left; exact hle
          · right; left; dsimp only [M]; omega
          · right; right; exact hle
      dsimp only [K]
      by_cases hK4 : 2 * max (T.w 7) (T.w 9) ≤ T.w 4
      · exact .inl hK4
      · exact .inr (by rcases h7 with h7 | h7 | h7 <;> rcases h9 with h9 | h9 | h9 <;> omega)
    have h4 : 2 * T.w 4 ≤ T.w 1 ∨ 2 * T.w 4 ≤ K := by
      rcases g10_up_bound T hnot4 with hz | ⟨y, e, hle⟩
      · left; omega
      · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 4 y → y = 1 ∨ y = 7 ∨ y = 9) y e
            with rfl | rfl | rfl
        · left; exact hle
        · right; dsimp only [K]; omega
        · right; dsimp only [K]; omega
    have hstepM : 2 * M ≤ T.w 2 ∨ 2 * M ≤ K := by
      by_cases h35 : T.w 5 ≤ T.w 3
      · have hMeq : M = T.w 3 := by dsimp only [M]; omega
        rw [hMeq]
        rcases g10_up_bound T hnot3 with hz | ⟨y, e, hle⟩
        · left; omega
        · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 3 y → y = 2 ∨ y = 5 ∨ y = 7 ∨ y = 8 ∨ y = 9) y e
              with rfl | rfl | rfl | rfl | rfl
          · left; exact hle
          · left; omega
          · right; dsimp only [K]; omega
          · left; omega
          · right; dsimp only [K]; omega
      · have hMeq : M = T.w 5 := by dsimp only [M]; omega
        rw [hMeq]
        rcases g10_up_bound T hnot5 with hz | ⟨y, e, hle⟩
        · left; omega
        · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 5 y → y = 2 ∨ y = 3 ∨ y = 6 ∨ y = 7 ∨ y = 9) y e
              with rfl | rfl | rfl | rfl | rfl
          · left; exact hle
          · left; omega
          · left; omega
          · right; dsimp only [K]; omega
          · right; dsimp only [K]; omega
    rcases hstepM with hM2 | hMK
    · omega
    · rcases hK with hK4 | hKM
      · rcases h4 with h41 | h4K <;> omega
      · omega
  · have h4cap : T.w 4 ≤ T.w 1 := h1 ▸ T.cap 4
    have hnot3 : ¬ Near G10_diam3 3 T.hub := by rw [h1]; rintro (h' | h') <;> revert h' <;> decide
    have hnot5 : ¬ Near G10_diam3 5 T.hub := by rw [h1]; rintro (h' | h') <;> revert h' <;> decide
    have hnot7 : ¬ Near G10_diam3 7 T.hub := by rw [h1]; rintro (h' | h') <;> revert h' <;> decide
    have hnot9 : ¬ Near G10_diam3 9 T.hub := by rw [h1]; rintro (h' | h') <;> revert h' <;> decide
    let K := max (T.w 7) (T.w 9)
    have hK : 2 * K ≤ T.w 1 ∨ 2 * K ≤ M := by
      have h7 : 2 * T.w 7 ≤ T.w 1 ∨ 2 * T.w 7 ≤ M ∨ 2 * T.w 7 ≤ T.w 9 := by
        rcases g10_up_bound T hnot7 with hz | ⟨y, e, hle⟩
        · left; omega
        · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 7 y → y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 9) y e
              with rfl | rfl | rfl | rfl
          · right; left; dsimp only [M]; omega
          · left; omega
          · right; left; dsimp only [M]; omega
          · right; right; exact hle
      have h9 : 2 * T.w 9 ≤ T.w 1 ∨ 2 * T.w 9 ≤ M ∨ 2 * T.w 9 ≤ T.w 7 := by
        rcases g10_up_bound T hnot9 with hz | ⟨y, e, hle⟩
        · left; omega
        · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 9 y → y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 7) y e
              with rfl | rfl | rfl | rfl
          · right; left; dsimp only [M]; omega
          · left; omega
          · right; left; dsimp only [M]; omega
          · right; right; exact hle
      dsimp only [K]
      by_cases hK1 : 2 * max (T.w 7) (T.w 9) ≤ T.w 1
      · exact .inl hK1
      · exact .inr (by rcases h7 with h7 | h7 | h7 <;> rcases h9 with h9 | h9 | h9 <;> omega)
    have hstepM : 2 * M ≤ T.w 2 ∨ 2 * M ≤ K := by
      by_cases h35 : T.w 5 ≤ T.w 3
      · have hMeq : M = T.w 3 := by dsimp only [M]; omega
        rw [hMeq]
        rcases g10_up_bound T hnot3 with hz | ⟨y, e, hle⟩
        · left; omega
        · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 3 y → y = 2 ∨ y = 5 ∨ y = 7 ∨ y = 8 ∨ y = 9) y e
              with rfl | rfl | rfl | rfl | rfl
          · left; exact hle
          · left; omega
          · right; dsimp only [K]; omega
          · left; omega
          · right; dsimp only [K]; omega
      · have hMeq : M = T.w 5 := by dsimp only [M]; omega
        rw [hMeq]
        rcases g10_up_bound T hnot5 with hz | ⟨y, e, hle⟩
        · left; omega
        · rcases (by decide : ∀ y : Fin 10, G10_diam3.adj 5 y → y = 2 ∨ y = 3 ∨ y = 6 ∨ y = 7 ∨ y = 9) y e
              with rfl | rfl | rfl | rfl | rfl
          · left; exact hle
          · left; omega
          · left; omega
          · right; dsimp only [K]; omega
          · right; dsimp only [K]; omega
    rcases hstepM with hM2 | hMK
    · omega
    · rcases hK with hK1 | hKM <;> omega
  · have h3cap : T.w 3 ≤ T.w 2 := h2 ▸ T.cap 3
    have h5cap : T.w 5 ≤ T.w 2 := h2 ▸ T.cap 5
    dsimp only [M]; omega

/-- **Any `GateRow.Certificate G10_diam3 0 p` requires `13 ≤ p` (`p* ≥ 145/12 > 12`):** -/
theorem G10_diam3_cert_ge_13 {p : Nat} (hcert : Certificate G10_diam3 0 p) : 13 ≤ p := by
  obtain ⟨L, u, hcov, hmass, hcred⟩ := hcert
  have hupos : 0 < u := by
    have h1 : total L credit ≤ combined L 0 := by
      apply total_le_total; intro t _; unfold credit
      split
      · next h => rw [h]; exact Nat.le_refl _
      · exact Nat.zero_le _
    have h2 : combined L 0 ≤ mass G10_diam3 (combined L) := le_total_of_mem (G10_diam3.complete 0)
    by_cases hu0 : u = 0
    · rw [hu0, Nat.zero_mul] at hmass; omega
    · omega
  have hsum : 32 * combined L 6 + 32 * combined L 8 ≤
      3 * combined L 1 + 12 * combined L 2 + 12 * combined L 3 + 12 * combined L 5 := by
    unfold combined
    rw [← total_scale_left, ← total_scale_left, ← total_add]
    rw [← total_scale_left, ← total_scale_left, ← total_scale_left, ← total_scale_left,
        ← total_add, ← total_add, ← total_add]
    exact total_le_total (fun t _ => G10_diam3_dual t)
  have hm := mass_G10 (combined L)
  have c0 := hcov 0; have c1 := hcov 1; have c2 := hcov 2; have c3 := hcov 3; have c4 := hcov 4
  have c5 := hcov 5; have c6 := hcov 6; have c7 := hcov 7; have c8 := hcov 8; have c9 := hcov 9
  have h145 : 145 * u ≤ 12 * (u * p) := by omega
  have hmul : 12 * (u * p) = u * (12 * p) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 12 u, Nat.mul_assoc]
  rw [hmul, Nat.mul_comm 145 u] at h145
  have hle : 145 ≤ 12 * p := Nat.le_of_mul_le_mul_left h145 hupos
  omega

/-- **Conditional Diameter-3 Refutation of `GateRow.Certificate`:**
    Whenever `p ≤ 12`, `GateRow.Certificate G10_diam3 0 p` is FALSE.
    NOTE (honest status): `G10_diam3_two_connected`, `G10_diam3_diam_three`, `G10_diam3_dual`,
    `G10_diam3_cert_ge_13`, and the 5 roots `{2, 3, 5, 7, 9}` (`≤ 12`) are fully proved in Lean;
    roots `{0, 1, 4, 6}` (and `8` by `g10Phi1`) have Python-verified 5-to-7-rule pure-tree /
    push-tree certificates at sum 12 (`0` failures), whose Lean arithmetic closure is deferred. -/
theorem G10_diam3_no_cert_of_le_12 {p : Nat} (hp : p ≤ 12) :
    ¬ Certificate G10_diam3 0 p := by
  intro hcert
  have h13 := G10_diam3_cert_ge_13 hcert
  omega

end Prepub.GateSharp
