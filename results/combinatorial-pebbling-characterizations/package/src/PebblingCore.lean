import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PebblingCore: Core Graph Pebbling Definitions, Directed Deficit Reachability, and Clamped-Weight Bounds

This module defines ordinary unweighted graph pebbling over Mathlib's `SimpleGraph`,
move-table balance equations on arbitrary finite irreflexive digraphs (for directed
integer-deficit reachability and common-reserve cancellation), shortest-path delivery,
and the clamped-weight all-shell / ball-complement lower bound.

Note on attribution: the undirected integer-flow equivalence for `SimpleGraph` is a
baseline result established in companion Paper D (`coversDist_iff_flowCovers`) and the
directed cycle-elimination balance mechanism is credited to Bunde–Chambers–Cranston–Milans–West
(2005). This module packages the digraph generalization and common-reserve cancellation as
reusable infrastructure for the new characterizations proved in subsequent modules.
-/

namespace PaperY

open scoped BigOperators

section Definitions

variable {V : Type*}

/-- A pebble configuration (board) assigning a nonnegative integer to each vertex. -/
abbrev Board (V : Type*) := V → ℕ

/-- A directed move table recording nonnegative integer move counts along ordered pairs. -/
abbrev MoveTable (V : Type*) := V → V → ℕ

/-- The unit indicator configuration placing `k` pebbles at vertex `v`. -/
def single [DecidableEq V] (v : V) (k : ℕ) : Board V :=
  fun u => if u = v then k else 0

/-- Add `k` pebbles to vertex `v`. -/
def addAt [DecidableEq V] (B : Board V) (v : V) (k : ℕ) : Board V :=
  fun u => if u = v then B u + k else B u

/-- Subtract `k` pebbles from vertex `v` (truncated at 0). -/
def subAt [DecidableEq V] (B : Board V) (v : V) (k : ℕ) : Board V :=
  fun u => if u = v then B u - k else B u

/-- Pointwise addition of boards. -/
def addBoard (B C : Board V) : Board V := fun u => B u + C u

/-- Pointwise domination `∀ v, D v ≤ B v`. -/
def Dom (B D : Board V) : Prop := ∀ v, D v ≤ B v

/-- Mass of a configuration over a finite vertex type. -/
def mass [Fintype V] (B : Board V) : ℕ := ∑ v : V, B v

/-- Support finset `{v | 0 < B v}`. -/
def support [Fintype V] [DecidableEq V] (B : Board V) : Finset V :=
  Finset.univ.filter fun v => 0 < B v

/-- One legal directed pebbling move along an ordered pair `(u, v)` with `R u v`. -/
inductive DirStep (R : V → V → Prop) [DecidableEq V] : Board V → Board V → Prop
  | move {B : Board V} {u v : V} (hadj : R u v) (hge : 2 ≤ B u) :
      DirStep R B (fun w =>
        if w = u then B u - 2
        else if w = v then B v + 1
        else B w)

/-- Reflexive-transitive closure of directed pebbling moves. -/
inductive DirReaches (R : V → V → Prop) [DecidableEq V] : Board V → Board V → Prop
  | refl (B : Board V) : DirReaches R B B
  | tail {B C D : Board V} : DirReaches R B C → DirStep R C D → DirReaches R B D

lemma DirReaches.trans {R : V → V → Prop} [DecidableEq V] {A B C : Board V}
    (h1 : DirReaches R A B) (h2 : DirReaches R B C) : DirReaches R A C := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact DirReaches.tail ih hstep

lemma DirReaches.head {R : V → V → Prop} [DecidableEq V] {A B C : Board V}
    (h1 : DirStep R A B) (h2 : DirReaches R B C) : DirReaches R A C :=
  DirReaches.trans (DirReaches.tail (DirReaches.refl A) h1) h2

/-- A board `B` covers demand `D` in digraph `R` if some move sequence reaches `E ≥ D`. -/
def DirCovers (R : V → V → Prop) [DecidableEq V] (B D : Board V) : Prop :=
  ∃ E, DirReaches R B E ∧ Dom E D

/-- Undirected simple-graph specialization. -/
abbrev Step (G : SimpleGraph V) [DecidableEq V] := DirStep G.Adj
abbrev Reaches (G : SimpleGraph V) [DecidableEq V] := DirReaches G.Adj
abbrev Covers (G : SimpleGraph V) [DecidableEq V] := DirCovers G.Adj

/-- Deliver `k` pebbles to target `r`. -/
def Delivers (G : SimpleGraph V) [DecidableEq V] (B : Board V) (r : V) (k : ℕ) : Prop :=
  Covers G B (single r k)

/-- Solve target `r` (deliver at least 1 pebble to `r`). -/
def Solves (G : SimpleGraph V) [DecidableEq V] (B : Board V) (r : V) : Prop :=
  Delivers G B r 1

/-- Monotonicity of one directed step under pointwise board domination. -/
lemma DirStep.mono {R : V → V → Prop} [DecidableEq V] {B B' C : Board V}
    (hirr : ∀ u, ¬R u u) (hstep : DirStep R B B') (hdom : Dom C B) :
    ∃ C', DirStep R C C' ∧ Dom C' B' := by
  cases hstep with
  | @move u v hadj hge =>
    have hne : u ≠ v := fun h => hirr u (h ▸ hadj)
    refine ⟨fun w => if w = u then C u - 2 else if w = v then C v + 1 else C w,
      DirStep.move hadj (le_trans hge (hdom u)), ?_⟩
    intro w
    have hBu := hdom u
    have hBv := hdom v
    have hBw := hdom w
    by_cases hwu : w = u
    · subst hwu; simp; omega
    · by_cases hwv : w = v
      · subst hwv; simp [hne.symm]; omega
      · simp [hwu, hwv]; exact hBw

/-- Monotonicity of directed reachability under pointwise board domination. -/
lemma DirReaches.mono {R : V → V → Prop} [DecidableEq V] {B B' C : Board V}
    (hirr : ∀ u, ¬R u u) (hreach : DirReaches R B B') (hdom : Dom C B) :
    ∃ C', DirReaches R C C' ∧ Dom C' B' := by
  induction hreach with
  | refl => exact ⟨C, DirReaches.refl C, hdom⟩
  | tail _ hstep ih =>
    obtain ⟨M, hCM, hMdom⟩ := ih
    obtain ⟨C', hMC', hC'dom⟩ := hstep.mono hirr hMdom
    exact ⟨C', DirReaches.tail hCM hMC', hC'dom⟩

/-- Monotonicity of directed covering. -/
lemma DirCovers.mono {R : V → V → Prop} [DecidableEq V] {B B' D D' : Board V}
    (hirr : ∀ u, ¬R u u) (hcov : DirCovers R B D) (hB : Dom B' B) (hD : Dom D D') :
    DirCovers R B' D' := by
  obtain ⟨E, hBE, hED⟩ := hcov
  obtain ⟨E', hB'E', hE'E⟩ := hBE.mono hirr hB
  exact ⟨E', hB'E', fun v => le_trans (hD v) (le_trans (hED v) (hE'E v))⟩

/-- Superposition of directed reachability: if `B` reaches `B'` and `C` is untouched,
    then `B + C` reaches `B' + C`. -/
lemma DirReaches.add_right {R : V → V → Prop} [DecidableEq V] {B B' C : Board V}
    (hirr : ∀ u, ¬R u u) (h : DirReaches R B B') :
    DirReaches R (addBoard B C) (addBoard B' C) := by
  induction h with
  | refl => exact DirReaches.refl _
  | @tail X Y _ hstep ih =>
    cases hstep with
    | @move u v hadj hge =>
      have hne : u ≠ v := fun h' => hirr u (h' ▸ hadj)
      refine DirReaches.tail ih ?_
      have hge' : 2 ≤ addBoard X C u := by simp [addBoard]; omega
      have hstep' := DirStep.move (B := addBoard X C) hadj hge'
      convert hstep' using 1
      ext w
      by_cases hwu : w = u
      · subst hwu; simp [addBoard]; omega
      · by_cases hwv : w = v
        · subst hwv; simp [addBoard, hne.symm]; omega
        · simp [addBoard, hwu, hwv]

lemma DirCovers.add {R : V → V → Prop} [DecidableEq V] {B₁ B₂ D₁ D₂ : Board V}
    (hirr : ∀ u, ¬R u u) (h1 : DirCovers R B₁ D₁) (h2 : DirCovers R B₂ D₂) :
    DirCovers R (addBoard B₁ B₂) (addBoard D₁ D₂) := by
  obtain ⟨E₁, hBE₁, hE₁D₁⟩ := h1
  obtain ⟨E₂, hBE₂, hE₂D₂⟩ := h2
  have r1 : DirReaches R (addBoard B₁ B₂) (addBoard E₁ B₂) := hBE₁.add_right hirr
  have r2 : DirReaches R (addBoard E₁ B₂) (addBoard E₁ E₂) := by
    have h := hBE₂.add_right (C := E₁) hirr
    have heq1 : addBoard B₂ E₁ = addBoard E₁ B₂ := by ext w; simp [addBoard, Nat.add_comm]
    have heq2 : addBoard E₂ E₁ = addBoard E₁ E₂ := by ext w; simp [addBoard, Nat.add_comm]
    rwa [heq1, heq2] at h
  exact ⟨addBoard E₁ E₂, r1.trans r2, fun v => Nat.add_le_add (hE₁D₁ v) (hE₂D₂ v)⟩

/-- If `B r ≥ 1`, then `B` solves `r`. -/
lemma solves_of_pos {G : SimpleGraph V} [DecidableEq V] {B : Board V} {r : V}
    (h : 1 ≤ B r) : Solves G B r := by
  refine ⟨B, DirReaches.refl B, ?_⟩
  intro v
  by_cases hv : v = r
  · subst hv; simpa [single] using h
  · simp [single, hv]

/-- Exact single-pebble delivery along a walk of length `ℓ`. -/
lemma walk_delivers {G : SimpleGraph V} [DecidableEq V] {u v : V} (p : G.Walk u v) :
    Solves G (single u (2 ^ p.length)) v := by
  induction p with
  | nil =>
    exact solves_of_pos (by simp [single])
  | @cons a b c hadj rest ih =>
    have hstep1 : ∀ k : ℕ, DirReaches G.Adj (single a (2 * k)) (single b k) := by
      intro k
      induction k with
      | zero =>
        have h0 : single a 0 = single b 0 := by ext w; simp [single]
        rw [h0]; exact DirReaches.refl _
      | succ k ihk =>
        have hadd : single a (2 * (k + 1)) = addBoard (single a 2) (single a (2 * k)) := by
          ext w; by_cases hw : w = a <;> simp [single, addBoard, hw]; omega
        have hmove : Step G (single a 2) (single b 1) := by
          have hs := DirStep.move (B := single a 2) hadj (by simp [single])
          convert hs using 1
          ext w
          have hne : a ≠ b := G.ne_of_adj hadj
          by_cases hwa : w = a
          · subst hwa; simp [single, hne]
          · by_cases hwb : w = b
            · subst hwb; simp [single, hne.symm]
            · simp [single, hwa, hwb]
        have hr1 : Reaches G (addBoard (single a 2) (single a (2 * k)))
            (addBoard (single b 1) (single a (2 * k))) :=
          (DirReaches.tail (DirReaches.refl _) hmove).add_right (fun x => G.loopless.irrefl x)
        have hr2 : Reaches G (addBoard (single b 1) (single a (2 * k)))
            (addBoard (single b 1) (single b k)) := by
          have h := ihk.add_right (C := single b 1) (fun x => G.loopless.irrefl x)
          have heq1 : addBoard (single a (2 * k)) (single b 1) =
              addBoard (single b 1) (single a (2 * k)) := by ext w; simp [addBoard, Nat.add_comm]
          have heq2 : addBoard (single b k) (single b 1) =
              addBoard (single b 1) (single b k) := by ext w; simp [addBoard, Nat.add_comm]
          rwa [heq1, heq2] at h
        have hfin : addBoard (single b 1) (single b k) = single b (k + 1) := by
          ext w; by_cases hw : w = b <;> simp [single, addBoard, hw]; omega
        rw [hadd, ← hfin]
        exact hr1.trans hr2
    have hpow : 2 ^ (SimpleGraph.Walk.cons hadj rest).length = 2 * 2 ^ rest.length := by
      simp [SimpleGraph.Walk.length_cons, pow_succ, Nat.mul_comm]
    rw [hpow]
    obtain ⟨E, hE, hdom⟩ := ih
    exact ⟨E, (hstep1 (2 ^ rest.length)).trans hE, hdom⟩

/-- A single pile of `2 ^ G.dist u v` pebbles at `u` solves `v` (in a reachable pair). -/
lemma single_dist_solves {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (hr : G.Reachable u v) : Solves G (single u (2 ^ G.dist u v)) v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  exact walk_delivers p

/-- A pile of `t` pebbles at `a` delivers `t / 2 ^ p.length` pebbles along walk `p` to `w`. -/
lemma walk_delivers_div {G : SimpleGraph V} [DecidableEq V] {a w : V} (p : G.Walk a w) (t : ℕ) :
    Delivers G (single a t) w (t / 2 ^ p.length) := by
  induction p generalizing t with
  | @nil a =>
    refine ⟨single a t, DirReaches.refl _, fun v => ?_⟩
    simp only [SimpleGraph.Walk.length_nil, pow_zero, Nat.div_one, le_rfl]
  | @cons x y z hadj rest ih =>
    have hne : x ≠ y := G.ne_of_adj hadj
    have hstep_div : ∀ k : ℕ, Reaches G (single x (2 * k)) (single y k) := by
      intro k
      induction k with
      | zero =>
        have h0 : single x 0 = single y 0 := by ext v; simp [single]
        rw [h0]; exact DirReaches.refl _
      | succ k ihk =>
        have hadd : single x (2 * (k + 1)) = addBoard (single x 2) (single x (2 * k)) := by
          ext v; by_cases hv : v = x <;> simp [single, addBoard, hv]; omega
        have hmove : Step G (single x 2) (single y 1) := by
          have hs := DirStep.move (B := single x 2) hadj (by simp [single])
          convert hs using 1
          ext v
          by_cases hvx : v = x
          · subst hvx; simp [single, hne]
          · by_cases hvy : v = y
            · subst hvy; simp [single, hne.symm]
            · simp [single, hvx, hvy]
        have hr1 := (DirReaches.tail (DirReaches.refl _) hmove).add_right
          (C := single x (2 * k)) (fun v => G.loopless.irrefl v)
        have hr2 := ihk.add_right (C := single y 1) (fun v => G.loopless.irrefl v)
        have heq1 : addBoard (single x (2 * k)) (single y 1) =
            addBoard (single y 1) (single x (2 * k)) := by ext v; simp [addBoard, Nat.add_comm]
        have heq2 : addBoard (single y k) (single y 1) =
            addBoard (single y 1) (single y k) := by ext v; simp [addBoard, Nat.add_comm]
        rw [heq1, heq2] at hr2
        have hfin : addBoard (single y 1) (single y k) = single y (k + 1) := by
          ext v; by_cases hv : v = y <;> simp [single, addBoard, hv]; omega
        rw [hadd, ← hfin]
        exact hr1.trans hr2
    have hdom : Dom (single x t) (single x (2 * (t / 2))) := by
      intro v; by_cases hv : v = x <;> simp [single, hv]; omega
    obtain ⟨E, hE, hEdom⟩ := ih (t / 2)
    have hpow : t / 2 ^ (SimpleGraph.Walk.cons hadj rest).length = (t / 2) / 2 ^ rest.length := by
      rw [SimpleGraph.Walk.length_cons, pow_succ', Nat.div_div_eq_div_mul]
    rw [hpow]
    exact DirCovers.mono (fun v => G.loopless.irrefl v)
      ⟨E, (hstep_div (t / 2)).trans hE, hEdom⟩ hdom (fun _ => le_rfl)

/-- A pile of `t` pebbles at `a` delivers `t / 2 ^ G.dist a w` pebbles to `w`. -/
lemma single_dist_delivers_div {G : SimpleGraph V} [DecidableEq V] {a w : V}
    (hr : G.Reachable a w) (t : ℕ) :
    Delivers G (single a t) w (t / 2 ^ G.dist a w) := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  exact walk_delivers_div p t

end Definitions

/-!
## Move-table balance, cycle removal, and directed integer-deficit reachability
-/

section MoveTables

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Outgoing move count at vertex `u`. -/
def outDeg (F : MoveTable V) (u : V) : ℕ := ∑ v : V, F u v

/-- Incoming move count at vertex `v`. -/
def inDeg (F : MoveTable V) (v : V) : ℕ := ∑ u : V, F u v

/-- Total move count across all ordered pairs. -/
def totalMoves (F : MoveTable V) : ℕ := ∑ u : V, outDeg F u

/-- Support condition: positive entries must be permitted directed arcs. -/
def LegalTable (R : V → V → Prop) (F : MoveTable V) : Prop :=
  ∀ u v, 0 < F u v → R u v

/-- Balance condition: `F` pays demand `D` from board `B`. -/
def Pays (R : V → V → Prop) (B D : Board V) (F : MoveTable V) : Prop :=
  LegalTable R F ∧ ∀ v, 2 * outDeg F v + D v ≤ B v + inDeg F v

omit [DecidableEq V] in
/-- Handshake identity: total outgoing moves equals total incoming moves. -/
lemma sum_outDeg_eq_sum_inDeg (F : MoveTable V) :
    ∑ u : V, outDeg F u = ∑ v : V, inDeg F v := by
  simp only [outDeg, inDeg]
  exact Finset.sum_comm

/-- Mass balance inequality for any paying table: `totalMoves F + mass D ≤ mass B`. -/
lemma totalMoves_add_mass_le (R : V → V → Prop) (B D : Board V) (F : MoveTable V)
    (hp : Pays R B D F) : totalMoves F + mass D ≤ mass B := by
  have hsum : ∑ v : V, (2 * outDeg F v + D v) ≤ ∑ v : V, (B v + inDeg F v) :=
    Finset.sum_le_sum fun v _ => hp.2 v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hhs := sum_outDeg_eq_sum_inDeg F
  have h1 : ∑ v : V, outDeg F v = totalMoves F := rfl
  have h2 : ∑ v : V, D v = mass D := rfl
  have h3 : ∑ v : V, B v = mass B := rfl
  rw [h1, h2, h3, ← hhs, h1] at hsum
  omega

/-- Single-edge table `e_{(u,v)}`. -/
def edgeTable (u v : V) : MoveTable V :=
  fun x y => if x = u ∧ y = v then 1 else 0

lemma outDeg_edgeTable (u v x : V) :
    outDeg (edgeTable u v) x = if x = u then 1 else 0 := by
  simp only [outDeg, edgeTable]
  by_cases hx : x = u
  · subst hx; simp
  · simp [hx]

lemma inDeg_edgeTable (u v y : V) :
    inDeg (edgeTable u v) y = if y = v then 1 else 0 := by
  simp only [inDeg, edgeTable]
  by_cases hy : y = v
  · subst hy; simp
  · simp [hy]

/-- Incrementing a table by one copy of `(u, v)`. -/
def incTable (F : MoveTable V) (u v : V) : MoveTable V :=
  fun x y => F x y + edgeTable u v x y

/-- Decrementing a table by one copy of `(u, v)` (assuming `F u v > 0`). -/
def decTable (F : MoveTable V) (u v : V) : MoveTable V :=
  fun x y => if x = u ∧ y = v then F u v - 1 else F x y

lemma outDeg_incTable (F : MoveTable V) (u v x : V) :
    outDeg (incTable F u v) x = outDeg F x + if x = u then 1 else 0 := by
  simp only [outDeg, incTable, Finset.sum_add_distrib]
  congr 1; exact outDeg_edgeTable u v x

lemma inDeg_incTable (F : MoveTable V) (u v y : V) :
    inDeg (incTable F u v) y = inDeg F y + if y = v then 1 else 0 := by
  simp only [inDeg, incTable, Finset.sum_add_distrib]
  congr 1; exact inDeg_edgeTable u v y

lemma incTable_decTable {F : MoveTable V} {u v : V} (h : 0 < F u v) :
    incTable (decTable F u v) u v = F := by
  ext x y
  by_cases hxy : x = u ∧ y = v
  · rcases hxy with ⟨rfl, rfl⟩; simp [incTable, decTable, edgeTable]; omega
  · simp [incTable, decTable, edgeTable, hxy]

lemma totalMoves_decTable {F : MoveTable V} {u v : V} (h : 0 < F u v) :
    totalMoves (decTable F u v) + 1 = totalMoves F := by
  have heq := incTable_decTable h
  have ht : totalMoves (incTable (decTable F u v) u v) =
      totalMoves (decTable F u v) + 1 := by
    simp only [totalMoves, outDeg_incTable, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  calc totalMoves (decTable F u v) + 1
      = totalMoves (incTable (decTable F u v) u v) := ht.symm
    _ = totalMoves F := congrArg totalMoves heq

/-- Forward direction: any covering sequence yields a paying move table. -/
lemma pays_of_dirCovers {R : V → V → Prop} {B D : Board V}
    (hirr : ∀ u, ¬R u u) (hcov : DirCovers R B D) :
    ∃ F : MoveTable V, Pays R B D F := by
  obtain ⟨E, hBE, hED⟩ := hcov
  suffices h : ∀ {X Y : Board V}, DirReaches R X Y →
      ∃ F : MoveTable V, Pays R X Y F by
    obtain ⟨F, hleg, hbal⟩ := h hBE
    exact ⟨F, hleg, fun v => le_trans (Nat.add_le_add_left (hED v) _) (hbal v)⟩
  intro X Y hreach
  induction hreach with
  | refl =>
    refine ⟨fun _ _ => 0, fun _ _ h => by simp at h, fun v => by simp [outDeg, inDeg]⟩
  | @tail M N _ hstep ih =>
    obtain ⟨F, hleg, hbal⟩ := ih
    cases hstep with
    | @move u v hadj hge =>
      have hne : u ≠ v := fun h' => hirr u (h' ▸ hadj)
      refine ⟨incTable F u v, ?_, ?_⟩
      · intro x y hpos
        by_cases hxy : x = u ∧ y = v
        · rcases hxy with ⟨rfl, rfl⟩; exact hadj
        · simp [incTable, edgeTable, hxy] at hpos; exact hleg x y hpos
      · intro w
        rw [outDeg_incTable, inDeg_incTable]
        have hw := hbal w
        by_cases hwu : w = u
        · subst hwu; simp [hne]; omega
        · by_cases hwv : w = v
          · subst hwv; simp [hne.symm]; omega
          · simp [hwu, hwv]; omega

/-- Backward direction: any paying move table on an irreflexive digraph yields a legal
    covering sequence (by induction on totalMoves — zero need for external topological sort!). -/
lemma dirCovers_of_pays {R : V → V → Prop} {B D : Board V}
    (hirr : ∀ u, ¬R u u) (hex : ∃ F : MoveTable V, Pays R B D F) :
    DirCovers R B D := by
  obtain ⟨F, hF⟩ := hex
  suffices h : ∀ n : ℕ, ∀ (X : Board V) (T : MoveTable V),
      totalMoves T = n → Pays R X D T → DirCovers R X D by
    exact h (totalMoves F) B F rfl hF
  intro n
  induction n with
  | zero =>
    intro X T ht hpay
    have hall : ∀ u, outDeg T u = 0 := by
      intro u
      have := Finset.single_le_sum (f := outDeg T) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      change outDeg T u ≤ totalMoves T at this
      omega
    have hin : ∀ v, inDeg T v = 0 := by
      intro v
      have hhs := sum_outDeg_eq_sum_inDeg T
      have hs0 : ∑ u : V, outDeg T u = 0 := Finset.sum_eq_zero fun u _ => hall u
      have := Finset.single_le_sum (f := inDeg T) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      omega
    refine ⟨X, DirReaches.refl X, fun v => ?_⟩
    have hv := hpay.2 v
    rw [hall v, hin v] at hv
    omega
  | succ n ih =>
    intro X T ht hpay
    by_cases hex_fire : ∃ u v : V, 0 < T u v ∧ 2 ≤ X u
    · obtain ⟨u, v, hpos, hge⟩ := hex_fire
      have hadj : R u v := hpay.1 u v hpos
      have hne : u ≠ v := fun h' => hirr u (h' ▸ hadj)
      let X' : Board V := fun w => if w = u then X u - 2 else if w = v then X v + 1 else X w
      have hstep : DirStep R X X' := DirStep.move hadj hge
      let T' : MoveTable V := decTable T u v
      have ht' : totalMoves T' = n := by
        have := totalMoves_decTable hpos; change totalMoves T' + 1 = totalMoves T at this; omega
      have hpay' : Pays R X' D T' := by
        refine ⟨fun x y hxy => ?_, fun w => ?_⟩
        · by_cases heq : x = u ∧ y = v
          · rcases heq with ⟨rfl, rfl⟩; exact hadj
          · simp [T', decTable, heq] at hxy; exact hpay.1 x y hxy
        · have ho := outDeg_incTable T' u v w
          have hi := inDeg_incTable T' u v w
          rw [incTable_decTable hpos] at ho hi
          have hw := hpay.2 w
          rw [ho, hi] at hw
          by_cases hwu : w = u
          · subst hwu; simp [X', hne] at hw ⊢; omega
          · by_cases hwv : w = v
            · subst hwv; simp [X', hne.symm] at hw ⊢; omega
            · simp [X', hwu, hwv] at hw ⊢; omega
      obtain ⟨E, hE, hED⟩ := ih X' T' ht' hpay'
      exact ⟨E, DirReaches.head hstep hE, hED⟩
    · -- No positive edge has a legal source: every vertex with outDeg > 0 has X u ≤ 1,
      -- so outDeg u ≤ inDeg u everywhere; equality holds everywhere by handshake.
      push_neg at hex_fire
      have hle : ∀ u : V, outDeg T u ≤ inDeg T u := by
        intro u
        by_cases ho : 0 < outDeg T u
        · have hex_v : ∃ v, 0 < T u v := by
            by_contra hno; push_neg at hno
            have : outDeg T u = 0 := Finset.sum_eq_zero fun v _ => by
              have := hno v; omega
            omega
          obtain ⟨v, hpos⟩ := hex_v
          have hX1 : X u ≤ 1 := by have := hex_fire u v hpos; omega
          have hu := hpay.2 u
          omega
        · omega
      have hhs := sum_outDeg_eq_sum_inDeg T
      have heq_all : ∀ u : V, outDeg T u = inDeg T u := by
        intro u
        exact (Finset.sum_eq_sum_iff_of_le (fun v _ => hle v)).mp hhs u (Finset.mem_univ u)
      refine ⟨X, DirReaches.refl X, fun v => ?_⟩
      have hv := hpay.2 v
      rw [heq_all v] at hv
      omega

/-- **Exact Directed Integer-Deficit Reachability** (general finite irreflexive digraph).
    A board `B` covers demand `D` iff there exists a legal move table `F` with
    `2 * outDeg F v + D v ≤ B v + inDeg F v` for every vertex `v`. -/
theorem digraph_deficit_reachability {R : V → V → Prop} {B D : Board V}
    (hirr : ∀ u, ¬R u u) :
    DirCovers R B D ↔ ∃ F : MoveTable V, Pays R B D F :=
  ⟨pays_of_dirCovers hirr, dirCovers_of_pays hirr⟩

/-- **Common-Reserve Cancellation**: subtracting any board `b ≤ min(B, D)` preserves
    unrestricted reachability on the same digraph. -/
theorem digraph_common_reserve_cancel {R : V → V → Prop} {B D b : Board V}
    (hirr : ∀ u, ¬R u u) (hbB : Dom B b) (hbD : Dom D b) :
    DirCovers R B D ↔ DirCovers R (fun v => B v - b v) (fun v => D v - b v) := by
  rw [digraph_deficit_reachability hirr, digraph_deficit_reachability hirr]
  constructor
  · rintro ⟨F, hleg, hbal⟩
    refine ⟨F, hleg, fun v => ?_⟩
    dsimp only
    have h1 := hbal v
    have h2 : B v - b v + b v = B v := Nat.sub_add_cancel (hbB v)
    have h3 : D v - b v + b v = D v := Nat.sub_add_cancel (hbD v)
    omega
  · rintro ⟨F, hleg, hbal⟩
    refine ⟨F, hleg, fun v => ?_⟩
    have h1 := hbal v
    dsimp only at h1
    have h2 : B v - b v + b v = B v := Nat.sub_add_cancel (hbB v)
    have h3 : D v - b v + b v = D v := Nat.sub_add_cancel (hbD v)
    omega

/-- Directed reachability predicate for positive edges in a move table. -/
def tablePath (F : MoveTable V) : V → V → Prop :=
  Relation.TransGen (fun u v => 0 < F u v)

/-- A move table is acyclic if no vertex can reach itself along positive-count arcs. -/
def AcyclicTable (F : MoveTable V) : Prop :=
  ∀ u, ¬tablePath F u u

/-- Extract a simple directed cycle list from a closed nonempty walk in `F`. -/
private lemma exists_nodup_cycle {F : MoveTable V} {u : V} (h : tablePath F u u) :
    ∃ (L : List (V × V)), L ≠ [] ∧ L.Nodup ∧
      (∀ e ∈ L, 0 < F e.1 e.2) ∧
      (∀ v, (L.filter fun e => e.1 = v).length = (L.filter fun e => e.2 = v).length) := by
  have hwalk : ∀ {a b : V}, tablePath F a b →
      ∃ vs : List V, 2 ≤ vs.length ∧
        (∀ i (hi : i + 1 < vs.length), 0 < F (vs[i]) (vs[i + 1])) ∧
        vs.head? = some a ∧ vs.getLast? = some b := by
    intro a b hp
    induction hp with
    | @single y hxy =>
      exact ⟨[a, y], by simp, fun i hi => by
        have : i = 0 := by simp at hi; omega
        subst this; simpa using hxy, rfl, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨vs, hlen, hadj, hhead, hlast⟩ := ih
      have hne : vs ≠ [] := by intro he; rw [he] at hlen; simp at hlen
      refine ⟨vs ++ [z], by simp; omega, ?_,
        by rw [List.head?_append_of_ne_nil _ hne, hhead], by simp⟩
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < vs.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hadj i hlt
      · have hpos : i = vs.length - 1 := by omega
        subst hpos
        rw [List.getElem_append_left (by omega)]
        have hlast' : vs[vs.length - 1]'(by omega) = y := by
          have hg : vs.getLast? = vs[vs.length - 1]? := List.getLast?_eq_getElem?
          rw [hlast, List.getElem?_eq_getElem (by omega)] at hg
          exact Option.some.inj hg.symm
        rw [hlast']
        have hr : (vs ++ [z])[vs.length - 1 + 1]'(by simp; omega) = z := by
          simp [show vs.length - 1 + 1 = vs.length by omega]
        rw [hr]; exact hyz
  obtain ⟨vs₀, hlen₀, hadj₀, hh₀, hl₀⟩ := hwalk h
  let valid : ℕ → Prop := fun k =>
    ∃ (hk : 0 < k) (f : Fin k → V),
      ∀ i : Fin k, 0 < F (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩)
  have hex_valid : ∃ k, valid k := by
    let k0 := vs₀.length - 1
    have hk0 : 0 < k0 := Nat.sub_pos_of_lt (by omega : 1 < vs₀.length)
    refine ⟨k0, hk0, fun i => vs₀[i.val]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ _)), fun i => ?_⟩
    by_cases hlast : i.val + 1 < k0
    · simp only [Nat.mod_eq_of_lt hlast]; exact hadj₀ i.val (by omega)
    · have hval : i.val + 1 = k0 := by omega
      have hmod : (i.val + 1) % k0 = 0 := by rw [hval, Nat.mod_self]
      simp only [hmod]
      have hhead_eq : vs₀[0]'(by omega) = u := by
        have hg : vs₀.head? = vs₀[0]? := List.head?_eq_getElem?
        rw [hh₀, List.getElem?_eq_getElem (by omega)] at hg
        exact Option.some.inj hg.symm
      have hlast_eq : vs₀[k0]'(by omega) = u := by
        have hg : vs₀.getLast? = vs₀[vs₀.length - 1]? := List.getLast?_eq_getElem?
        rw [hl₀, List.getElem?_eq_getElem (show vs₀.length - 1 < vs₀.length by omega)] at hg
        exact Option.some.inj hg.symm
      have hstep := hadj₀ i.val (by omega)
      have hidx : i.val + 1 = k0 := hval
      simp only [hidx, hlast_eq, ← hhead_eq] at hstep
      exact hstep
  classical
  let k := Nat.find hex_valid
  obtain ⟨hkpos, f, hfadj⟩ := Nat.find_spec hex_valid
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hlt_aux : ∀ x y : Fin k, f x = f y → x.val < y.val → False := by
      intro x y hxy hlt
      let m := y.val - x.val
      have hmpos : 0 < m := by omega
      have hmlt : m < k := by omega
      have hmval : valid m := by
        refine ⟨hmpos, fun i => f ⟨x.val + i.val, by omega⟩, fun i => ?_⟩
        by_cases hlast : i.val + 1 < m
        · simp only [Nat.mod_eq_of_lt hlast]
          have hs := hfadj ⟨x.val + i.val, by omega⟩
          have hfin : (⟨(x.val + i.val + 1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) =
              ⟨x.val + (i.val + 1), by omega⟩ :=
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rwa [hfin] at hs
        · have heq : i.val + 1 = m := by omega
          have hmod : (i.val + 1) % m = 0 := by rw [heq, Nat.mod_self]
          simp only [hmod]
          have hs := hfadj ⟨x.val + i.val, by omega⟩
          have hfin : (⟨(x.val + i.val + 1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = y :=
            Fin.ext (by dsimp; rw [show x.val + i.val + 1 = y.val by omega, Nat.mod_eq_of_lt y.isLt])
          rw [hfin, ← hxy] at hs
          simpa using hs
      exact Nat.find_min hex_valid hmlt hmval
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_aux a b hab hlt
    · exact hlt_aux b a hab.symm hgt
  let efn : Fin k → V × V := fun i => (f i, f ⟨(i.val + 1) % k, Nat.mod_lt _ hkpos⟩)
  have hefn_inj : Function.Injective efn := fun a b hab => hfinj (congrArg Prod.fst hab)
  let L : List (V × V) := (List.finRange k).map efn
  refine ⟨L, ?_, (List.nodup_finRange k).map hefn_inj, ?_, ?_⟩
  · simp [L]; exact Nat.ne_of_gt hkpos
  · intro e he
    simp [L] at he
    obtain ⟨i, rfl⟩ := he
    exact hfadj i
  · intro v
    have hcount_fst : (L.filter fun e => e.1 = v).length =
        ((List.finRange k).filter fun i => f i = v).length := by
      simp [L, List.filter_map, efn, Function.comp_def]
      rfl
    have hcount_snd : (L.filter fun e => e.2 = v).length =
        ((List.finRange k).filter fun i => f ⟨(i.val + 1) % k, Nat.mod_lt _ hkpos⟩ = v).length := by
      simp [L, List.filter_map, efn, Function.comp_def]
    rw [hcount_fst, hcount_snd]
    let rot : Fin k ≃ Fin k := {
      toFun := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hkpos⟩
      invFun := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hkpos⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp
        by_cases h : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt h, show i.val + 1 + k - 1 = i.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have heq : i.val + 1 = k := by omega
          rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun i => by
        apply Fin.ext; dsimp
        by_cases h : i.val = 0
        · rw [h, Nat.zero_add, show k - 1 = k - 1 from rfl]
          have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self]
        · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show i.val - 1 < k by omega),
            show i.val - 1 + 1 = i.val by omega,
            Nat.mod_eq_of_lt i.isLt]
    }
    have hcard1 : ((List.finRange k).filter fun i => f i = v).length =
        (Finset.univ.filter fun i : Fin k => f i = v).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
      congr 1; ext i; simp
    have hcard2 : ((List.finRange k).filter fun i => f (rot i) = v).length =
        (Finset.univ.filter fun i : Fin k => f (rot i) = v).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
      congr 1; ext i; simp
    change ((List.finRange k).filter fun i => f i = v).length =
      ((List.finRange k).filter fun i => f (rot i) = v).length
    rw [hcard1, hcard2]
    exact Finset.card_bij (fun i _ => rot.symm i)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hi ⊢
        exact hi)
      (fun i _ j _ hij => rot.symm.injective hij)
      (fun i hi => ⟨rot i, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi, rot.symm_apply_apply i⟩)

/-- Subtracting a simple directed cycle from a paying move table preserves `Pays`
    and strictly decreases `totalMoves`. -/
lemma cycle_cancel_step {R : V → V → Prop} {B D : Board V} {F : MoveTable V}
    (hp : Pays R B D F) (hcyc : ∃ u, tablePath F u u) :
    ∃ F' : MoveTable V, Pays R B D F' ∧ totalMoves F' < totalMoves F := by
  obtain ⟨u, hu⟩ := hcyc
  obtain ⟨L, hne, hnodup, hpos, hbal⟩ := exists_nodup_cycle hu
  let C : Finset (V × V) := L.toFinset
  have hC_pos : ∀ e ∈ C, 0 < F e.1 e.2 := fun e he => hpos e (List.mem_toFinset.mp he)
  let F' : MoveTable V := fun x y => if (x, y) ∈ C then F x y - 1 else F x y
  have hdeg_C : ∀ v : V,
      (C.filter fun e => e.1 = v).card = (C.filter fun e => e.2 = v).card := by
    intro v
    have h1 : (C.filter fun e => e.1 = v).card = (L.filter fun e => e.1 = v).length := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1; ext e; simp [C]
    have h2 : (C.filter fun e => e.2 = v).card = (L.filter fun e => e.2 = v).length := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1; ext e; simp [C]
    rw [h1, h2, hbal v]
  have hout : ∀ v : V, outDeg F' v + (C.filter fun e => e.1 = v).card = outDeg F v := by
    intro v
    have hcard : (C.filter fun e => e.1 = v).card = ∑ y : V, if (v, y) ∈ C then 1 else 0 := by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun e _ => e.2)
        (fun e he => by simp at he ⊢; exact he.2 ▸ he.1)
        (fun e1 he1 e2 he2 h => by
          simp at he1 he2
          exact Prod.ext (he1.2.trans he2.2.symm) h)
        (fun y hy => ⟨(v, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩, rfl⟩)
    rw [hcard, outDeg, outDeg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hmem : (v, y) ∈ C
    · have hp_vy : 0 < F v y := hC_pos (v, y) hmem
      simp only [F', if_pos hmem]; omega
    · simp only [F', if_neg hmem, add_zero]
  have hin : ∀ v : V, inDeg F' v + (C.filter fun e => e.2 = v).card = inDeg F v := by
    intro v
    have hcard : (C.filter fun e => e.2 = v).card = ∑ x : V, if (x, v) ∈ C then 1 else 0 := by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => by simp at he ⊢; exact he.2 ▸ he.1)
        (fun e1 he1 e2 he2 h => by
          simp at he1 he2
          exact Prod.ext h (he1.2.trans he2.2.symm))
        (fun x hx => ⟨(x, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩)
    rw [hcard, inDeg, inDeg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hmem : (x, v) ∈ C
    · have hp_xv : 0 < F x v := hC_pos (x, v) hmem
      simp only [F', if_pos hmem]; omega
    · simp only [F', if_neg hmem, add_zero]
  refine ⟨F', ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hmem : (x, y) ∈ C
    · exact hp.1 x y (hC_pos (x, y) hmem)
    · simp [F', hmem] at hxy; exact hp.1 x y hxy
  · intro v
    have ho := hout v
    have hi := hin v
    have hc := hdeg_C v
    have hv := hp.2 v
    omega
  · have hsum_out : ∑ v : V, (outDeg F' v + (C.filter fun e => e.1 = v).card) =
        ∑ v : V, outDeg F v := Finset.sum_congr rfl fun v _ => hout v
    rw [Finset.sum_add_distrib] at hsum_out
    change totalMoves F' + ∑ v : V, (C.filter fun e => e.1 = v).card = totalMoves F at hsum_out
    have hCne : C.Nonempty := by
      cases L with
      | nil => exact absurd rfl hne
      | cons e _ => exact ⟨e, List.mem_toFinset.mpr (by simp)⟩
    obtain ⟨e0, he0⟩ := hCne
    have hpos_sum : 0 < ∑ v : V, (C.filter fun e => e.1 = v).card := by
      have h1 : 0 < (C.filter fun e => e.1 = e0.1).card :=
        Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0, rfl⟩⟩
      exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun v => (C.filter fun e => e.1 = v).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e0.1))
    omega

/-- **Acyclic Table Extraction**: every paying move table can be replaced by an acyclic
    paying move table with no greater total moves. -/
theorem exists_acyclic_paying_table {R : V → V → Prop} {B D : Board V}
    (hex : ∃ F : MoveTable V, Pays R B D F) :
    ∃ F : MoveTable V, Pays R B D F ∧ AcyclicTable F := by
  classical
  have hvalid : ∃ n, ∃ F : MoveTable V, Pays R B D F ∧ totalMoves F = n := by
    obtain ⟨F, hF⟩ := hex; exact ⟨totalMoves F, F, hF, rfl⟩
  let n := Nat.find hvalid
  obtain ⟨F, hF, hn⟩ := Nat.find_spec hvalid
  refine ⟨F, hF, ?_⟩
  intro u hu
  obtain ⟨F', hF', hlt⟩ := cycle_cancel_step hF ⟨u, hu⟩
  exact Nat.find_min hvalid (by omega : totalMoves F' < n) ⟨F', hF', rfl⟩

/-- In an acyclic move table, every vertex with positive outgoing flow has an ancestor
    with positive outgoing flow and zero incoming flow. -/
lemma exists_acyclic_source_ancestor {F : MoveTable V} (hacyc : AcyclicTable F)
    {u : V} (hout : 0 < outDeg F u) :
    ∃ s : V, (s = u ∨ tablePath F s u) ∧ 0 < outDeg F s ∧ inDeg F s = 0 := by
  classical
  let anc : V → Finset V := fun x => Finset.univ.filter fun a => tablePath F a x
  suffices h : ∀ k : ℕ, ∀ x : V, (anc x).card = k →
      0 < outDeg F x →
      ∃ s : V, (s = x ∨ tablePath F s x) ∧ 0 < outDeg F s ∧ inDeg F s = 0 by
    exact h (anc u).card u rfl hout
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hk hx
    by_cases hi : inDeg F x = 0
    · exact ⟨x, Or.inl rfl, hx, hi⟩
    · have hex_p : ∃ p : V, 0 < F p x := by
        by_contra hno; push_neg at hno
        have : inDeg F x = 0 := Finset.sum_eq_zero fun p _ => by have := hno p; omega
        exact hi this
      obtain ⟨p, hpx⟩ := hex_p
      have hp_out : 0 < outDeg F p := by
        have := Finset.single_le_sum (f := fun v => F p v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ x)
        change F p x ≤ outDeg F p at this; omega
      have hsub : anc p ⊆ anc x := fun a ha => by
        simp [anc] at ha ⊢
        exact Relation.TransGen.tail ha hpx
      have hp_in_x : p ∈ anc x := by simp [anc]; exact Relation.TransGen.single hpx
      have hp_not_p : p ∉ anc p := by simp [anc]; exact hacyc p
      have hlt_card : (anc p).card < k := by
        rw [← hk]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun h => hp_not_p (h ▸ hp_in_x)⟩)
      obtain ⟨s, hsp, hs_out, hs_in⟩ := ih (anc p).card hlt_card p rfl hp_out
      refine ⟨s, Or.inr ?_, hs_out, hs_in⟩
      rcases hsp with rfl | hpath
      · exact Relation.TransGen.single hpx
      · exact Relation.TransGen.tail hpath hpx

end MoveTables

/-!
## Clamped-Weight All-Shell / Ball-Complement Lower Bound

For any connected finite simple graph `G`, root `r`, depth `1 ≤ d ≤ ecc(r)` (so there exists
`z₀` with `G.dist z₀ r = d`), and any subset `J ⊆ V≥d`, the integer-scaled clamped-weight
potential
`W_d(C) = ∑_{v ∉ J} C(v) · 2^{d - min(dist(v,r), d)} + ∑_{x ∈ J} 2 · (C(x) / 2)`
is monotonically nonincreasing under ALL legal pebbling moves.
-/

section ClampedWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integer-scaled clamped vertex weight `2^(d - min(dist(v,r), d))`. -/
noncomputable def clampedWeight (G : SimpleGraph V) (r : V) (d : ℕ) (v : V) : ℕ :=
  2 ^ (d - min (G.dist v r) d)

/-- Distance step bound along an edge in a connected graph. -/
lemma adj_dist_le_add_one (G : SimpleGraph V) (hconn : G.Connected) (r : V)
    {u v : V} (hadj : G.Adj u v) : G.dist u r ≤ G.dist v r + 1 := by
  obtain ⟨p, hp⟩ := (hconn v r).exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj p)
  rw [SimpleGraph.Walk.length_cons, hp] at hle
  exact hle

lemma clampedWeight_edge_le (G : SimpleGraph V) (r : V) (d : ℕ)
    (hconn : G.Connected) {u v : V} (hadj : G.Adj u v) :
    clampedWeight G r d v ≤ 2 * clampedWeight G r d u := by
  unfold clampedWeight
  have hd_uv : G.dist u r ≤ G.dist v r + 1 := adj_dist_le_add_one G hconn r hadj
  have hmin : min (G.dist u r) d ≤ min (G.dist v r) d + 1 := by omega
  have hexp : d - min (G.dist v r) d ≤ (d - min (G.dist u r) d) + 1 := by omega
  calc 2 ^ (d - min (G.dist v r) d)
      ≤ 2 ^ ((d - min (G.dist u r) d) + 1) := Nat.pow_le_pow_right (by omega) hexp
    _ = 2 * 2 ^ (d - min (G.dist u r) d) := by rw [pow_succ, Nat.mul_comm]

lemma clampedWeight_ge_one (G : SimpleGraph V) (r : V) (d : ℕ) (v : V) :
    1 ≤ clampedWeight G r d v :=
  Nat.one_le_pow _ _ (by omega)

lemma clampedWeight_eq_one_of_ge (G : SimpleGraph V) (r : V) (d : ℕ) {v : V}
    (hge : d ≤ G.dist v r) : clampedWeight G r d v = 1 := by
  unfold clampedWeight
  have : min (G.dist v r) d = d := Nat.min_eq_right hge
  simp [this]

lemma clampedWeight_root (G : SimpleGraph V) (r : V) (d : ℕ) :
    clampedWeight G r d r = 2 ^ d := by
  simp [clampedWeight]

/-- Integer-scaled clamped-weight potential `W_d(C)`. -/
noncomputable def clampedPotential (G : SimpleGraph V) (r : V) (d : ℕ) (J : Finset V)
    (C : Board V) : ℕ :=
  ∑ v : V, if v ∈ J then 2 * (C v / 2) else C v * clampedWeight G r d v

/-- Single-vertex term of `clampedPotential`. -/
private noncomputable def cpTerm (G : SimpleGraph V) (r : V) (d : ℕ) (J : Finset V)
    (v : V) (c : ℕ) : ℕ :=
  if v ∈ J then 2 * (c / 2) else c * clampedWeight G r d v

lemma clampedPotential_step_le (G : SimpleGraph V) (r : V) (d : ℕ) (J : Finset V)
    (hconn : G.Connected) (hJ : ∀ x ∈ J, d ≤ G.dist x r)
    {C C' : Board V} (hstep : Step G C C') :
    clampedPotential G r d J C' ≤ clampedPotential G r d J C := by
  cases hstep with
  | @move u v hadj hge =>
    have hne : u ≠ v := G.ne_of_adj hadj
    have hrest : ∀ w, w ≠ u → w ≠ v →
        cpTerm G r d J w (if w = u then C u - 2 else if w = v then C v + 1 else C w) =
        cpTerm G r d J w (C w) := by
      intro w hwu hwv; simp [hwu, hwv]
    have hsum_eq : ∀ f : V → ℕ,
        ∑ w : V, f w = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
      intro f
      have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hv_mem]
      omega
    change ∑ w : V, cpTerm G r d J w
        (if w = u then C u - 2 else if w = v then C v + 1 else C w) ≤
      ∑ w : V, cpTerm G r d J w (C w)
    rw [hsum_eq, hsum_eq]
    have htail : ∑ w ∈ (Finset.univ.erase u).erase v,
        cpTerm G r d J w (if w = u then C u - 2 else if w = v then C v + 1 else C w) =
        ∑ w ∈ (Finset.univ.erase u).erase v, cpTerm G r d J w (C w) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      exact hrest w hwu hwv
    rw [htail]
    simp only [ite_true, if_neg hne.symm]
    suffices hpair : cpTerm G r d J u (C u - 2) + cpTerm G r d J v (C v + 1) ≤
        cpTerm G r d J u (C u) + cpTerm G r d J v (C v) by omega
    have hw_edge := clampedWeight_edge_le G r d hconn hadj
    have hw_v1 := clampedWeight_ge_one G r d v
    have hw_u1 := clampedWeight_ge_one G r d u
    by_cases hu : u ∈ J <;> by_cases hv : v ∈ J
    · simp [cpTerm, hu, hv]; omega
    · have hwu_eq : clampedWeight G r d u = 1 := clampedWeight_eq_one_of_ge G r d (hJ u hu)
      simp only [cpTerm, if_pos hu, if_neg hv]
      have hwv_le2 : clampedWeight G r d v ≤ 2 := by rw [hwu_eq] at hw_edge; omega
      have hmul : (C v + 1) * clampedWeight G r d v = C v * clampedWeight G r d v + clampedWeight G r d v := by
        ring
      omega
    · have hwv_eq : clampedWeight G r d v = 1 := clampedWeight_eq_one_of_ge G r d (hJ v hv)
      simp only [cpTerm, if_neg hu, if_pos hv]
      have hmul : (C u - 2) * clampedWeight G r d u + 2 * clampedWeight G r d u =
          C u * clampedWeight G r d u := by
        calc (C u - 2) * clampedWeight G r d u + 2 * clampedWeight G r d u
            = ((C u - 2) + 2) * clampedWeight G r d u := by ring
          _ = C u * clampedWeight G r d u := by rw [Nat.sub_add_cancel hge]
      omega
    · simp only [cpTerm, if_neg hu, if_neg hv]
      have hmul_u : (C u - 2) * clampedWeight G r d u + 2 * clampedWeight G r d u =
          C u * clampedWeight G r d u := by
        calc (C u - 2) * clampedWeight G r d u + 2 * clampedWeight G r d u
            = ((C u - 2) + 2) * clampedWeight G r d u := by ring
          _ = C u * clampedWeight G r d u := by rw [Nat.sub_add_cancel hge]
      have hmul_v : (C v + 1) * clampedWeight G r d v =
          C v * clampedWeight G r d v + clampedWeight G r d v := by ring
      omega

lemma clampedPotential_reaches_le (G : SimpleGraph V) (r : V) (d : ℕ) (J : Finset V)
    (hconn : G.Connected) (hJ : ∀ x ∈ J, d ≤ G.dist x r)
    {C C' : Board V} (hreach : Reaches G C C') :
    clampedPotential G r d J C' ≤ clampedPotential G r d J C := by
  induction hreach with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (clampedPotential_step_le G r d J hconn hJ hstep) ih

/-- **Clamped-Weight Ball-Complement Lower Bound**.
    For any connected graph `G`, root `r`, and `1 ≤ d` with some vertex `z₀` at distance `d`
    from `r`, the board placing `2^d - 1` pebbles at `z₀` and `1` pebble at every other vertex
    in `V≥d = {v | d ≤ dist(v,r)}` has mass `|V≥d| + 2^d - 2` and fails to solve `r`. -/
theorem ball_complement_losing_board (G : SimpleGraph V) (r z₀ : V) (d : ℕ)
    (hconn : G.Connected) (hd : 1 ≤ d) (hz₀ : G.dist z₀ r = d) :
    let Vge : Finset V := Finset.univ.filter fun v => d ≤ G.dist v r
    let C : Board V := fun v =>
      if v = z₀ then 2 ^ d - 1
      else if v ∈ Vge then 1
      else 0
    mass C = Vge.card + 2 ^ d - 2 ∧ ¬Solves G C r := by
  intro Vge C
  have hz₀_mem : z₀ ∈ Vge := by simp [Vge, hz₀]
  have hmass : mass C = Vge.card + 2 ^ d - 2 := by
    unfold mass
    have hsplit : ∑ v : V, C v = ∑ v ∈ Vge, C v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      have hne : v ≠ z₀ := fun h => hv (h ▸ hz₀_mem)
      simp [C, hne, hv]
    rw [hsplit, ← Finset.add_sum_erase _ _ hz₀_mem]
    have hsum_rest : ∑ v ∈ Vge.erase z₀, C v = (Vge.erase z₀).card := by
      calc ∑ v ∈ Vge.erase z₀, C v
          = ∑ v ∈ Vge.erase z₀, 1 := by
            refine Finset.sum_congr rfl fun v hv => ?_
            simp [C, (Finset.mem_erase.mp hv).1, (Finset.mem_erase.mp hv).2]
        _ = (Vge.erase z₀).card := by simp
    rw [hsum_rest, Finset.card_erase_of_mem hz₀_mem]
    have hc1 : 1 ≤ Vge.card := Finset.card_pos.mpr ⟨z₀, hz₀_mem⟩
    have hp1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
    simp only [C, ite_true]
    omega
  refine ⟨hmass, ?_⟩
  rintro ⟨E, hCE, hEdom⟩
  let J : Finset V := Vge.erase z₀
  have hJ : ∀ x ∈ J, d ≤ G.dist x r := fun x hx =>
    (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
  have hle := clampedPotential_reaches_le G r d J hconn hJ hCE
  have hinit : clampedPotential G r d J C = 2 ^ d - 1 := by
    unfold clampedPotential
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
    have hz₀_notJ : z₀ ∉ J := Finset.notMem_erase _ _
    have hrest0 : ∑ v ∈ Finset.univ.erase z₀,
        (if v ∈ J then 2 * (C v / 2) else C v * clampedWeight G r d v) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hne : v ≠ z₀ := (Finset.mem_erase.mp hv).1
      by_cases hvJ : v ∈ J
      · simp [hvJ, C, hne, (Finset.mem_erase.mp hvJ).2]
      · have hv_not : v ∉ Vge := fun h => hvJ (Finset.mem_erase.mpr ⟨hne, h⟩)
        simp [hvJ, C, hne, hv_not]
    rw [hrest0, add_zero, if_neg hz₀_notJ]
    have hwt : clampedWeight G r d z₀ = 1 :=
      clampedWeight_eq_one_of_ge G r d (by omega)
    simp [C, hwt]
  have hr_notJ : r ∉ J := by
    intro hr
    have := hJ r hr
    simp at this
    omega
  have hfin : 2 ^ d ≤ clampedPotential G r d J E := by
    unfold clampedPotential
    have h1 := Finset.single_le_sum
      (f := fun v => if v ∈ J then 2 * (E v / 2) else E v * clampedWeight G r d v)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    simp only [if_neg hr_notJ, clampedWeight_root] at h1
    have hEr : 1 ≤ E r := by simpa [single] using hEdom r
    calc 2 ^ d = 1 * 2 ^ d := by ring
      _ ≤ E r * 2 ^ d := Nat.mul_le_mul_right _ hEr
      _ ≤ _ := h1
  have hp1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
  omega

end ClampedWeight

end PaperY
