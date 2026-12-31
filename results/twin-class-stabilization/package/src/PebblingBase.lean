import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PaperR3

/-- A pebble stock assigns a nonnegative integer number of pebbles to each vertex. -/
abbrev Stock (V : Type*) := V → ℕ

/-- The zero stock. -/
def zeroStock {V : Type*} : Stock V := fun _ => 0

/-- The unit stock with one pebble at `v`. -/
def unitStock {V : Type*} [DecidableEq V] (v : V) : Stock V :=
  fun u => if u = v then 1 else 0

/-- Total mass of a stock on a finite vertex type. -/
def mass {V : Type*} [Fintype V] (C : Stock V) : ℕ :=
  ∑ v : V, C v

/-- Number of pairs `⌊C(v)/2⌋` summed across all vertices. -/
def pairCount {V : Type*} [Fintype V] (C : Stock V) : ℕ :=
  ∑ v : V, C v / 2

/-- Number of odd-occupied vertices. -/
def oddCount {V : Type*} [Fintype V] (C : Stock V) : ℕ :=
  ∑ v : V, C v % 2

/-- Odd score `u(C) = ∑ ⌈C(v)/2⌉ = pairCount C + oddCount C`. -/
def uScore {V : Type*} [Fintype V] (C : Stock V) : ℕ :=
  ∑ v : V, (C v + 1) / 2

/-- Number of empty vertices in `C`. -/
def emptyCount {V : Type*} [Fintype V] [DecidableEq V] (C : Stock V) : ℕ :=
  (Finset.univ.filter (fun v => C v = 0)).card

/-- Decomposition `mass C = 2 * pairCount C + oddCount C`. -/
lemma mass_eq_two_pair_add_odd {V : Type*} [Fintype V] (C : Stock V) :
    mass C = 2 * pairCount C + oddCount C := by
  unfold mass pairCount oddCount
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  omega

/-- Identity `uScore C = pairCount C + oddCount C`. -/
lemma uScore_eq_pair_add_odd {V : Type*} [Fintype V] (C : Stock V) :
    uScore C = pairCount C + oddCount C := by
  unfold uScore pairCount oddCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  omega

/-- Identity `uScore C + pairCount C = mass C`. -/
lemma uScore_add_pairCount {V : Type*} [Fintype V] (C : Stock V) :
    uScore C + pairCount C = mass C := by
  have h1 := mass_eq_two_pair_add_odd C
  have h2 := uScore_eq_pair_add_odd C
  omega

/-- Odd count is bounded by the number of vertices. -/
lemma oddCount_le_card {V : Type*} [Fintype V] (C : Stock V) :
    oddCount C ≤ Fintype.card V := by
  unfold oddCount
  calc ∑ v : V, C v % 2 ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by omega
    _ = Fintype.card V := by simp

/-- If `C r = 0`, then `oddCount C ≤ Fintype.card V - 1`. -/
lemma oddCount_le_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (C : Stock V) {r : V} (hr : C r = 0) :
    oddCount C ≤ Fintype.card V - 1 := by
  unfold oddCount
  have hsum : ∑ v : V, C v % 2 = ∑ v ∈ Finset.univ.erase r, C v % 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun v => C v % 2) (Finset.mem_univ r)]
    simp [hr]
  rw [hsum]
  calc ∑ v ∈ Finset.univ.erase r, C v % 2
      ≤ ∑ _v ∈ Finset.univ.erase r, 1 := Finset.sum_le_sum fun v _ => by omega
    _ = (Finset.univ.erase r).card := by simp
    _ = Fintype.card V - 1 := by simp [Finset.card_erase_of_mem]

/-- A legal single pebbling move along an edge `u ~ v` of `G`. -/
inductive Move {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Stock V → Stock V → Prop
  | step {C : Stock V} {u v : V} (hadj : G.Adj u v) (hge : 2 ≤ C u) :
      Move G C (fun w =>
        if w = u then C u - 2
        else if w = v then C v + 1
        else C w)

/-- Reflexive-transitive closure of legal pebbling moves. -/
def Reach {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Stock V → Stock V → Prop :=
  Relation.ReflTransGen (Move G)

/-- A stock `C` delivers at least `t` pebbles to `r` in `G`. -/
def Delivers {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Stock V) (r : V) (t : ℕ) : Prop :=
  ∃ E : Stock V, Reach G C E ∧ t ≤ E r

/-- A stock `C` wins at `r` if it delivers at least 1 pebble to `r`. -/
def Wins {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Stock V) (r : V) : Prop :=
  Delivers G C r 1

/-- A stock `C` avoids `r` if it cannot deliver even 1 pebble to `r`. -/
def Avoids {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Stock V) (r : V) : Prop :=
  ¬ Wins G C r

/-- Rooted `t`-pebbling bound: every stock of mass ≥ `m` delivers `t` pebbles to `r`. -/
def IsRootedTBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (t m : ℕ) : Prop :=
  ∀ C : Stock V, m ≤ mass C → Delivers G C r t

/-- Rooted pebbling bound (`t = 1`). -/
def IsRootedBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (m : ℕ) : Prop :=
  IsRootedTBound G r 1 m

/-- Global (ordinary) pebbling bound: every stock of mass ≥ `m` reaches every root `r`. -/
def IsGlobalBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ r : V, IsRootedBound G r m

/-- Pointwise dominance of stocks. -/
def LeStock {V : Type*} (C D : Stock V) : Prop :=
  ∀ v : V, C v ≤ D v

/-- Addition of stocks. -/
def addStock {V : Type*} (C D : Stock V) : Stock V :=
  fun v => C v + D v

/-- The directed move vector `y u v` records the number of moves fired from `u` to `v`. -/
abbrev Flow (V : Type*) := V → V → ℕ

/-- A flow is supported on edges of `G`. -/
def Supported {V : Type*} (G : SimpleGraph V) (y : Flow V) : Prop :=
  ∀ u v, 0 < y u v → G.Adj u v

/-- Total incoming moves at vertex `v`. -/
def flowIn {V : Type*} [Fintype V] (y : Flow V) (v : V) : ℕ :=
  ∑ u : V, y u v

/-- Total outgoing moves from vertex `v`. -/
def flowOut {V : Type*} [Fintype V] (y : Flow V) (v : V) : ℕ :=
  ∑ w : V, y v w

/-- Flow balance condition: `C v + flowIn y v ≥ 2 * flowOut y v + D v`. -/
def FlowValid {V : Type*} [Fintype V] (G : SimpleGraph V) (C D : Stock V) (y : Flow V) : Prop :=
  Supported G y ∧ ∀ v : V, 2 * flowOut y v + D v ≤ C v + flowIn y v

/-- Cartesian product of two simple graphs `G □ H`. -/
def boxProd {U V : Type*} (G : SimpleGraph U) (H : SimpleGraph V) : SimpleGraph (U × V) where
  Adj p q := (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact G.loopless.irrefl p.1 h1
    · exact H.loopless.irrefl p.2 h2⟩

/-- A surjective weak graph homomorphism sending `s` to `a`. -/
structure WeakHom {U V : Type*} (F : SimpleGraph U) (G : SimpleGraph V) (s : U) (a : V) where
  toFun : U → V
  surj : Function.Surjective toFun
  map_root : toFun s = a
  map_adj : ∀ {x y : U}, F.Adj x y → toFun x = toFun y ∨ G.Adj (toFun x) (toFun y)

/-- Pushforward of a stock along a vertex map `f`. -/
def pushStock {U V : Type*} [Fintype U] [DecidableEq V] (f : U → V) (C : Stock U) : Stock V :=
  fun v => ∑ u ∈ Finset.univ.filter (fun u => f u = v), C u

/-- Basic monotonicity of `Move` under increasing stock. -/
lemma Move.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C C' D : Stock V}
    (hle : LeStock C C') (hm : Move G C D) :
    ∃ D', Move G C' D' ∧ LeStock D D' := by
  cases hm with
  | @step u v hadj hge =>
    have hge' : 2 ≤ C' u := le_trans hge (hle u)
    refine ⟨_, Move.step hadj hge', ?_⟩
    intro w
    dsimp
    split_ifs
    · have := hle u; omega
    · have := hle v; omega
    · exact hle w

/-- Basic monotonicity of `Reach` under increasing stock. -/
lemma Reach.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C C' D : Stock V}
    (hle : LeStock C C') (hr : Reach G C D) :
    ∃ D', Reach G C' D' ∧ LeStock D D' := by
  induction hr generalizing C' with
  | refl => exact ⟨C', Relation.ReflTransGen.refl, hle⟩
  | tail _ hstep ih =>
    obtain ⟨D1, hR1, hle1⟩ := ih hle
    obtain ⟨D2, hM2, hle2⟩ := hstep.mono hle1
    exact ⟨D2, hR1.tail hM2, hle2⟩

lemma Delivers.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C C' : Stock V}
    {r : V} {t : ℕ} (hle : LeStock C C') (hd : Delivers G C r t) :
    Delivers G C' r t := by
  obtain ⟨E, hR, hE⟩ := hd
  obtain ⟨E', hR', hle'⟩ := hR.mono hle
  exact ⟨E', hR', le_trans hE (hle' r)⟩

lemma Wins.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C C' : Stock V} {r : V}
    (hle : LeStock C C') (hw : Wins G C r) : Wins G C' r :=
  Delivers.mono hle hw

/-- Every legal move on a spanning subgraph is legal on the supergraph. -/
lemma Move.of_le {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (hGH : G ≤ H) {C D : Stock V} (hm : Move G C D) : Move H C D := by
  cases hm with
  | step hadj hge => exact Move.step (hGH hadj) hge

lemma Reach.of_le {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (hGH : G ≤ H) {C D : Stock V} (hr : Reach G C D) : Reach H C D := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.of_le hGH)

lemma Wins.of_le {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (hGH : G ≤ H) {C : Stock V} {r : V} (hw : Wins G C r) : Wins H C r := by
  obtain ⟨E, hR, hE⟩ := hw
  exact ⟨E, hR.of_le hGH, hE⟩

lemma Avoids.anti_le {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (hGH : G ≤ H) {C : Stock V} {r : V} (ha : Avoids H C r) : Avoids G C r :=
  fun hw => ha (hw.of_le hGH)

/-- Mass decreases by 1 per legal move. -/
lemma Move.mass_lt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C D : Stock V} (hm : Move G C D) : mass D + 1 = mass C := by
  cases hm with
  | @step u v hadj hge =>
    have hne : u ≠ v := G.ne_of_adj hadj
    unfold mass
    have h1 : ∀ w, (if w = u then C u - 2 else if w = v then C v + 1 else C w)
        + (if w = u then 2 else 0) = C w + (if w = v then 1 else 0) := by
      intro w
      by_cases hwu : w = u
      · subst hwu; simp [hne]; omega
      · by_cases hwv : w = v
        · subst hwv; simp [hwu]
        · simp [hwu, hwv]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ => h1 w)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    simp at hsum
    omega

/-- A vertex with stock ≤ 1 cannot fire in a move, so if it receives no pebble its stock persists. -/
lemma Move.preserve_of_no_arrival {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C D : Stock V} {v : V} (hm : Move G C D) (hle : C v ≤ 1) :
    D v = C v ∨ ∃ u, G.Adj u v ∧ 2 ≤ C u ∧ D v = C v + 1 := by
  cases hm with
  | @step u w hadj hge =>
    by_cases hv_u : v = u
    · subst hv_u; omega
    · by_cases hv_w : v = w
      · subst hv_w
        right
        exact ⟨u, hadj, hge, by simp [hv_u]⟩
      · left; simp [hv_u, hv_w]

/-- Pushforward preserves total mass. -/
lemma mass_pushStock {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (f : U → V) (C : Stock U) : mass (pushStock f C) = mass C := by
  unfold mass pushStock
  exact Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _) C

/-- Single move pushed forward along a weak homomorphism yields either no move or a legal move. -/
lemma pushStock_step_le {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) {C D : Stock U} (hm : Move F C D) :
    ∃ E : Stock V, (E = pushStock φ.toFun C ∨ Move G (pushStock φ.toFun C) E) ∧
      LeStock (pushStock φ.toFun D) E := by
  cases hm with
  | @step u v hadj hge =>
    have hC_ge : 2 ≤ pushStock φ.toFun C (φ.toFun u) := by
      unfold pushStock
      have hu : u ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u) := by simp
      calc 2 ≤ C u := hge
        _ ≤ ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u), C x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu
    cases φ.map_adj hadj with
    | inl heq =>
      refine ⟨pushStock φ.toFun C, Or.inl rfl, ?_⟩
      intro w
      unfold pushStock
      by_cases hw : φ.toFun u = w
      · have hvu : φ.toFun v = w := heq.symm.trans hw
        have hu_mem : u ∈ Finset.univ.filter (fun x => φ.toFun x = w) := by simp [hw]
        have hv_mem : v ∈ Finset.univ.filter (fun x => φ.toFun x = w) := by simp [hvu]
        have hne : u ≠ v := F.ne_of_adj hadj
        have hle_pt : ∀ x, (if x = u then C u - 2 else if x = v then C v + 1 else C x)
            + (if x = u then 2 else 0) = C x + (if x = v then 1 else 0) := by
          intro x
          by_cases hxu : x = u
          · subst hxu; simp [hne]; omega
          · by_cases hxv : x = v
            · subst hxv; simp [hxu]
            · simp [hxu, hxv]
        have hsum := Finset.sum_congr
          (s₁ := Finset.univ.filter (fun x => φ.toFun x = w)) rfl (fun x _ => hle_pt x)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq'] at hsum
        simp only [hu_mem, hv_mem, ↓reduceIte] at hsum
        show (∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = w),
            if x = u then C u - 2 else if x = v then C v + 1 else C x) ≤
          ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = w), C x
        omega
      · have hvu : φ.toFun v ≠ w := by rwa [← heq]
        refine le_of_eq (Finset.sum_congr rfl ?_)
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxu : x ≠ u := fun h => hw (h ▸ hx)
        have hxv : x ≠ v := fun h => hvu (h ▸ hx)
        simp [hxu, hxv]
    | inr hadj' =>
      refine ⟨_, Or.inr (Move.step hadj' hC_ge), ?_⟩
      intro w
      unfold pushStock
      have hne_f : φ.toFun u ≠ φ.toFun v := G.ne_of_adj hadj'
      have hne : u ≠ v := F.ne_of_adj hadj
      by_cases hwu : w = φ.toFun u
      · subst hwu
        have hu_mem : u ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u) := by simp
        have hpt : ∀ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u),
            (if x = u then C u - 2 else if x = v then C v + 1 else C x)
              + (if x = u then 2 else 0) = C x := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxv : x ≠ v := fun h => hne_f (hx.symm.trans (h ▸ rfl))
          by_cases hxu : x = u
          · subst hxu; simp; omega
          · simp [hxu, hxv]
        have hsum := Finset.sum_congr rfl hpt
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
        simp only [hu_mem, ↓reduceIte] at hsum
        simp only [↓reduceIte]
        exact Nat.le_sub_of_add_le hsum.le
      · by_cases hwv : w = φ.toFun v
        · subst hwv
          have hv_mem : v ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun v) := by simp
          have hpt : ∀ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun v),
              (if x = u then C u - 2 else if x = v then C v + 1 else C x) =
                C x + (if x = v then 1 else 0) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hxu : x ≠ u := fun h => hne_f (h ▸ hx)
            by_cases hxv : x = v
            · subst hxv; simp [hne.symm]
            · simp [hxu, hxv]
          have hsum := Finset.sum_congr rfl hpt
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
          simp only [hv_mem, ↓reduceIte] at hsum
          simp only [hwu, ↓reduceIte]
          omega
        · simp only [hwu, hwv, ↓reduceIte]
          refine le_of_eq (Finset.sum_congr rfl ?_)
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxu : x ≠ u := fun h => hwu (hx.symm.trans (h ▸ rfl))
          have hxv : x ≠ v := fun h => hwv (hx.symm.trans (h ▸ rfl))
          simp [hxu, hxv]

/-- Reachability pushes forward along any weak homomorphism. -/
lemma WeakHom.reach_push {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) {C D : Stock U} (hr : Reach F C D) :
    ∃ E : Stock V, Reach G (pushStock φ.toFun C) E ∧ LeStock (pushStock φ.toFun D) E := by
  induction hr with
  | refl => exact ⟨pushStock φ.toFun C, Relation.ReflTransGen.refl, fun _ => le_rfl⟩
  | tail _ hstep ih =>
    obtain ⟨E1, hR1, hle1⟩ := ih
    obtain ⟨E2, hM2, hle2⟩ := pushStock_step_le φ hstep
    rcases hM2 with rfl | hmov
    · exact ⟨E1, hR1, fun w => le_trans (hle2 w) (hle1 w)⟩
    · obtain ⟨E3, hM3, hle3⟩ := hmov.mono hle1
      exact ⟨E3, hR1.tail hM3, fun w => le_trans (hle2 w) (hle3 w)⟩

/-- Winning pushes forward along any weak homomorphism. -/
lemma WeakHom.wins_push {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) {C : Stock U} {t : ℕ} (hd : Delivers F C s t) :
    Delivers G (pushStock φ.toFun C) a t := by
  obtain ⟨D, hR, hD⟩ := hd
  obtain ⟨E, hRE, hle⟩ := φ.reach_push hR
  refine ⟨E, hRE, ?_⟩
  have hs_mem : s ∈ Finset.univ.filter (fun u => φ.toFun u = a) := by
    simp [φ.map_root]
  calc t ≤ D s := hD
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u => φ.toFun u = a), D u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs_mem
    _ = pushStock φ.toFun D a := rfl
    _ ≤ E a := hle a

/-- A weak homomorphism gives a lower bound on rooted `t`-pebbling bounds. -/
lemma WeakHom.bound_mono {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) {t m : ℕ} (hb : IsRootedTBound F s t m) :
    IsRootedTBound G a t m := by
  intro C hC
  let σ : V → U := fun v => (φ.surj v).choose
  have hσ : ∀ v, φ.toFun (σ v) = v := fun v => (φ.surj v).choose_spec
  have hσ_inj : Function.Injective σ := fun v₁ v₂ h => by
    have := congrArg φ.toFun h; simpa [hσ] using this
  let lift : Stock U := fun u =>
    if ∃ v, σ v = u then C (φ.toFun u) else 0
  have hpush : pushStock φ.toFun lift = C := by
    funext v
    unfold pushStock
    have hmem : σ v ∈ Finset.univ.filter (fun u => φ.toFun u = v) := by simp [hσ v]
    rw [Finset.sum_eq_single (σ v)]
    · simp [lift, hσ v]
    · intro u hu hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have : ¬ ∃ v', σ v' = u := by
        rintro ⟨v', hv'⟩
        have hv : v' = v := by
          have := congrArg φ.toFun hv'; simpa [hσ v', hu] using this
        exact hne (hv' ▸ hv ▸ rfl)
      simp [lift, this]
    · intro h; exact absurd hmem h
  have hmass : mass lift = mass C := by
    have := mass_pushStock φ.toFun lift
    simpa [hpush] using this.symm
  have hwin := hb lift (by omega)
  have hpush_win := φ.wins_push hwin
  simpa [hpush] using hpush_win

/-- Weak homomorphism induced by taking the Cartesian product with an identity factor. -/
def WeakHom.prodId {U V W : Type*} {F : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} {s : U} {a : V} (b : W) (φ : WeakHom F G s a) :
    WeakHom (boxProd F H) (boxProd G H) (s, b) (a, b) where
  toFun p := (φ.toFun p.1, p.2)
  surj q := by
    obtain ⟨u, hu⟩ := φ.surj q.1
    exact ⟨(u, q.2), by simp [hu]⟩
  map_root := by simp [φ.map_root]
  map_adj h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases φ.map_adj h1 with
      | inl heq => exact Or.inl (Prod.ext heq h2)
      | inr hadj => exact Or.inr (Or.inl ⟨hadj, h2⟩)
    · exact Or.inr (Or.inr ⟨congrArg φ.toFun h1, h2⟩)

end PaperR3
