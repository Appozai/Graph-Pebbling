import VertexObstruction

open GraphPebbling.Core GraphPebbling.PaperF Prepub.Demand Prepub.Table

namespace Prepub.VertexCut

set_option maxHeartbeats 1500000

variable {V : Type} [DecidableEq V] {G : Graph V} {B D X H : Board V} {m : Nat}

/-- Distance from `X i` to the nearest multiple of `m` (at most `m / 2`). -/
def nearestErr (m : Nat) (X : Board V) : Board V :=
  fun i => min (X i % m) ((m - X i % m) % m)

/-- **Nearest-Multiple Rounding Descent (arbitrary scale `m`):**
    Strictly sharpens upward-only rounding (`shortage`): if the sum over all vertices
    of the distance from `X i` to the nearest multiple of `m` is strictly less than `m`,
    then the unscaled board `B` covers `D`. -/
theorem nearest_round_covers (hm : 0 < m)
    (h : Test G (scale m B) (addBoard (scale m D) H) X)
    (small : mass G (nearestErr m X) < m) :
    CoversDist G B D := by
  apply Classical.byContradiction; intro loss
  let up : V → Bool := fun i => decide ((m - X i % m) % m < X i % m)
  let Y : Board V := fun i => if up i then X i / m + 1 else X i / m
  let E : Board V := fun i => if up i then (m - X i % m) % m else 0
  let L : Board V := fun i => if up i then 0 else X i % m
  have heq : addBoard (scale m Y) L = addBoard X E := by
    funext i
    have hd := Nat.mod_add_div (X i) m
    have hlt := Nat.mod_lt (X i) hm
    simp only [addBoard, scale, Y, E, L]
    cases hu : up i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    | true =>
      have hpos : 0 < X i % m := by
        have hlt' : (m - X i % m) % m < X i % m := of_decide_eq_true hu
        omega
      have hmod : (m - X i % m) % m = m - X i % m := Nat.mod_eq_of_lt (by omega)
      simp only [↓reduceIte, Nat.add_zero, hmod, Nat.mul_add, Nat.mul_one]
      omega
  obtain ⟨c, bad⟩ := discrepancy loss h Y E L heq
  have hbound : part G (inner c) E + part G (mid G c) L ≤ mass G (nearestErr m X) := by
    unfold part mass
    rw [← total_add]
    apply total_le_total
    intro i _
    have hdisj : ¬ (inner c i = true ∧ mid G c i = true) := by
      unfold inner mid; cases c.b i <;> simp
    dsimp only [nearestErr, E, L, up]
    cases hi : inner c i <;> cases hmd : mid G c i
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      by_cases hc : (m - X i % m) % m < X i % m <;> simp [hc] <;> omega
    · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      by_cases hc : (m - X i % m) % m < X i % m <;> simp [hc] <;> omega
    · exact False.elim (hdisj ⟨hi, hmd⟩)
  omega

/-- Legal-play corollary of `nearest_round_covers`. -/
theorem nearest_round_play {F : Moves V} (hm : 0 < m)
    (a : Legal G F) (q : Pays G F (scale m B) (addBoard (scale m D) H))
    (small : mass G (nearestErr m (out G F)) < m) :
    CoversDist G B D :=
  nearest_round_covers hm (outgoing a q) small

/-- At scale 2, a scaled solution with at most one odd-departure vertex
    immediately descends to an unscaled cover. -/
theorem scale_two_one_odd
    (h : Test G (scale 2 B) (addBoard (scale 2 D) H) X)
    (few : oddCount G X ≤ 1) :
    CoversDist G B D := by
  apply nearest_round_covers (m := 2) (by decide) h
  have eq : mass G (nearestErr 2 X) = oddCount G X := by
    unfold mass oddCount
    have len_eq : ∀ (l : List V),
        total l (nearestErr 2 X) = (l.filter (fun v => decide (X v % 2 = 1))).length := by
      intro l; induction l with
      | nil => rfl
      | cons x rest ih =>
        simp only [total_cons, List.filter_cons, ih]
        have hm : X x % 2 = 0 ∨ X x % 2 = 1 := by omega
        rcases hm with h0 | h1
        · simp [nearestErr, h0]
        · simp [nearestErr, h1]; omega
    exact len_eq G.verts
  omega

/-- Signed odd-departure boards for an arbitrary rounding choice `S : V → Bool`
    (rounding up on `S`, down outside `S`). -/
def upOdds (S : V → Bool) (X : Board V) : Board V := fun i => if S i then X i % 2 else 0
def dnOdds (S : V → Bool) (X : Board V) : Board V := fun i => if S i then 0 else X i % 2

/-- For ANY sign choice `S : V → Bool` at scale 2, failure forces a cut with nonempty interior
    and signed odd-departure imbalance at least `2 + H(U)`. -/
theorem signed_cut_loss (loss : ¬ CoversDist G B D)
    (h : Test G (scale 2 B) (addBoard (scale 2 D) H) X) (S : V → Bool) :
    ∃ c : Cut G,
      0 < part G (inner c) (fun _ => 1) ∧
      2 + part G (inner c) H + part G (inner c) (dnOdds S X) + part G (mid G c) (upOdds S X) ≤
        part G (inner c) (upOdds S X) + part G (mid G c) (dnOdds S X) := by
  let Y : Board V := fun i => X i / 2 + if S i then X i % 2 else 0
  have eq : addBoard (scale 2 Y) (dnOdds S X) = addBoard X (upOdds S X) := by
    funext i
    simp only [addBoard, scale, Y, dnOdds, upOdds]
    cases S i <;> simp <;> omega
  obtain ⟨c, g⟩ := defeat loss Y
  have hnonempty : 0 < part G (inner c) (fun _ => 1) := by
    apply Nat.pos_of_ne_zero; intro z
    have allf : ∀ i ∈ G.verts, inner c i = false := by
      intro i hi
      have := total_eq_zero_iff.mp z i hi
      cases e : inner c i <;> simp_all
    have hD0 : part G (inner c) D = 0 :=
      total_zero_of_all_zero (fun i hi => by simp [allf i hi])
    have hY0 : part G (inner c) Y = 0 :=
      total_zero_of_all_zero (fun i hi => by simp [allf i hi])
    omega
  have a := h c
  rw [part_add, part_add, part_scale, part_scale] at a
  have i := congrArg (part G (inner c)) eq
  have j := congrArg (part G (mid G c)) eq
  rw [part_add, part_add, part_scale] at i j
  have e := Nat.mul_le_mul_left 2 g
  simp only [Nat.mul_add, Nat.mul_one] at e
  exact ⟨c, hnonempty, by omega⟩

/-- Every board `X` admits a balanced sign assignment `S : V → Bool` splitting its odd sites
    within at most 1. -/
theorem balanced_split_exists (G : Graph V) (X : Board V) :
    ∃ S : V → Bool, mass G (upOdds S X) ≤ mass G (dnOdds S X) + 1 := by
  have aux : ∀ (l : List V), l.Nodup →
      ∃ S : V → Bool,
        total l (upOdds S X) ≤ total l (dnOdds S X) + 1 ∧
        total l (dnOdds S X) ≤ total l (upOdds S X) + 1 := by
    intro l; induction l with
    | nil => intro _; exact ⟨fun _ => false, by simp⟩
    | cons x rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨S, h1, h2⟩ := ih hnd.2
      by_cases hx : X x % 2 = 0
      · refine ⟨S, ?_, ?_⟩
        · simp only [total_cons, upOdds, dnOdds, hx]; cases S x <;> simp <;> omega
        · simp only [total_cons, upOdds, dnOdds, hx]; cases S x <;> simp <;> omega
      · have hx1 : X x % 2 = 1 := by omega
        let b : Bool := decide (total rest (upOdds S X) ≤ total rest (dnOdds S X))
        let S' : V → Bool := fun v => if v = x then b else S v
        have hup : total rest (upOdds S' X) = total rest (upOdds S X) := by
          apply total_congr; intro y hy
          have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
          simp [upOdds, S', hne]
        have hdn : total rest (dnOdds S' X) = total rest (dnOdds S X) := by
          apply total_congr; intro y hy
          have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
          simp [dnOdds, S', hne]
        refine ⟨S', ?_, ?_⟩
        · simp only [total_cons, hup, hdn, upOdds, dnOdds, S', ↓reduceIte, hx1]
          cases hb : b with
          | true =>
            have hle : total rest (upOdds S X) ≤ total rest (dnOdds S X) := of_decide_eq_true hb
            simp; omega
          | false =>
            have hgt : ¬ total rest (upOdds S X) ≤ total rest (dnOdds S X) :=
              of_decide_eq_false hb
            simp; omega
        · simp only [total_cons, hup, hdn, upOdds, dnOdds, S', ↓reduceIte, hx1]
          cases hb : b with
          | true =>
            have hle : total rest (upOdds S X) ≤ total rest (dnOdds S X) := of_decide_eq_true hb
            simp; omega
          | false =>
            have hgt : ¬ total rest (upOdds S X) ≤ total rest (dnOdds S X) :=
              of_decide_eq_false hb
            simp; omega
  obtain ⟨S, h1, _⟩ := aux G.verts G.nodup
  exact ⟨S, h1⟩

/-- **Balanced Proper-Cut Obstruction at Scale 2:**
    Unlike upward-only rounding (`double_loss`), a balanced rounding completely eliminates
    both the empty interior `U = ∅` and the whole-graph cut `U = V`, forcing a strictly
    proper nonempty cut `0 < |U| < |V|` with signed odd-departure imbalance `≥ 2 + H(U)`. -/
theorem balanced_proper_cut (loss : ¬ CoversDist G B D)
    (h : Test G (scale 2 B) (addBoard (scale 2 D) H) X) :
    ∃ (S : V → Bool) (c : Cut G),
      0 < part G (inner c) (fun _ => 1) ∧
      part G (inner c) (fun _ => 1) < G.order ∧
      2 + part G (inner c) H + part G (inner c) (dnOdds S X) + part G (mid G c) (upOdds S X) ≤
        part G (inner c) (upOdds S X) + part G (mid G c) (dnOdds S X) := by
  obtain ⟨S, hbal⟩ := balanced_split_exists G X
  obtain ⟨c, hpos, hineq⟩ := signed_cut_loss loss h S
  have hproper : part G (inner c) (fun _ => 1) < G.order := by
    apply Nat.lt_of_not_ge; intro hge
    have hall : ∀ i ∈ G.verts, inner c i = true := by
      apply Classical.byContradiction; intro no
      have hex : ∃ i ∈ G.verts, inner c i = false := by
        apply Classical.byContradiction; intro no2
        apply no; intro i hi
        cases e : inner c i
        · exact False.elim (no2 ⟨i, hi, e⟩)
        · rfl
      obtain ⟨u, hu, huf⟩ := hex
      have hlt : total G.verts (fun i => if inner c i then 1 else 0) < G.order := by
        have haux : ∀ (l : List V), u ∈ l →
            total l (fun i => if inner c i then 1 else 0) < l.length := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons a rest ih =>
            intro hmem
            simp only [total_cons, List.length_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · simp only [huf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              have hle : total rest (fun i => if inner c i then 1 else 0) ≤ rest.length := by
                rw [← Nat.mul_one rest.length, ← total_const]
                exact total_le_total (fun i _ => by split <;> omega)
              omega
            · have := ih hmem'
              split <;> omega
        exact haux G.verts hu
      unfold part mass at hge
      dsimp only at hge
      omega
    have hup_all : part G (inner c) (upOdds S X) = mass G (upOdds S X) :=
      total_congr (fun i hi => by simp [hall i hi])
    have hdn_all : part G (inner c) (dnOdds S X) = mass G (dnOdds S X) :=
      total_congr (fun i hi => by simp [hall i hi])
    have hmid_zero : part G (mid G c) (dnOdds S X) = 0 := by
      apply total_zero_of_all_zero
      intro i hi
      have hbi : c.b i = false := by
        have := hall i hi; unfold inner at this; cases e : c.b i <;> simp_all
      simp [mid, hbi]
    rw [hup_all, hdn_all, hmid_zero] at hineq
    omega
  exact ⟨S, c, hpos, hproper, hineq⟩

end Prepub.VertexCut
