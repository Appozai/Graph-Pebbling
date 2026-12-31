import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace PaperR2

/-- A pebble stock assigns a nonnegative integer number of pebbles to each vertex. -/
abbrev Stock (V : Type*) := V → ℕ

/-- The unit stock with one pebble at `v`. -/
def unitStock {V : Type*} [DecidableEq V] (v : V) : Stock V :=
  fun u => if u = v then 1 else 0

/-- Total mass of a stock on a finite vertex type. -/
def mass {V : Type*} [Fintype V] (C : Stock V) : ℕ :=
  ∑ v : V, C v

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

/-- A directed move vector `y u v` records the number of moves fired from `u` to `v`. -/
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

/-- Directed edge relation induced by positive entries of `y`. -/
def Active {V : Type*} (y : Flow V) (u v : V) : Prop :=
  0 < y u v

/-- A flow is acyclic if its active digraph has no nonempty directed cycle. -/
def Acyclic {V : Type*} (y : Flow V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (Active y) v v

/-- Pointwise dominance of stocks. -/
def LeStock {V : Type*} (C D : Stock V) : Prop :=
  ∀ v : V, C v ≤ D v

/-- Addition of stocks. -/
def addStock {V : Type*} (C D : Stock V) : Stock V :=
  fun v => C v + D v

instance {V : Type*} : Add (Stock V) := ⟨addStock⟩

/-- A surjective weak graph homomorphism sending `s` to `a`. -/
structure WeakHom {U V : Type*} (F : SimpleGraph U) (G : SimpleGraph V) (s : U) (a : V) where
  toFun : U → V
  surj : Function.Surjective toFun
  map_root : toFun s = a
  map_adj : ∀ {x y : U}, F.Adj x y → toFun x = toFun y ∨ G.Adj (toFun x) (toFun y)

/-- Basic monotonicity of `Reach` under increasing initial stock. -/
lemma Move.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V} {C C' D : Stock V}
    (hle : LeStock C C') (hm : Move G C D) :
    ∃ D', Move G C' D' ∧ LeStock D D' := by
  cases hm with
  | @step u v hadj hge =>
    have hge' : 2 ≤ C' u := le_trans hge (hle u)
    refine ⟨_, Move.step hadj hge', ?_⟩
    intro w
    dsimp
    split_ifs with h1 h2
    · have := hle u; omega
    · have := hle v; omega
    · exact hle w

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

lemma Reach.mass_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C D : Stock V} (hr : Reach G C D) : mass D ≤ mass C := by
  induction hr with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    have := hstep.mass_lt
    omega

/-- Pushforward of a stock along a vertex map `f`. -/
def pushStock {U V : Type*} [Fintype U] [DecidableEq V] (f : U → V) (C : Stock U) : Stock V :=
  fun v => ∑ u ∈ Finset.univ.filter (fun u => f u = v), C u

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
        show (∑ u_1 ∈ Finset.univ.filter (fun x => φ.toFun x = w),
            if u_1 = u then C u - 2 else if u_1 = v then C v + 1 else C u_1) ≤
          ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = w), C x
        omega
      · have hvu : φ.toFun v ≠ w := by rwa [← heq]
        refine le_of_eq (Finset.sum_congr rfl ?_)
        intro x hx
        simp at hx
        have hxu : x ≠ u := fun h => hw (h ▸ hx)
        have hxv : x ≠ v := fun h => hvu (h ▸ hx)
        simp [hxu, hxv]
    | inr hGadj =>
      refine ⟨_, Or.inr (Move.step hGadj hC_ge), ?_⟩
      intro w
      unfold pushStock
      have hne : u ≠ v := F.ne_of_adj hadj
      have hfne : φ.toFun u ≠ φ.toFun v := G.ne_of_adj hGadj
      by_cases hwu : w = φ.toFun u
      · subst hwu
        have hu_mem : u ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u) := by simp
        have hv_nmem : v ∉ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u) := by
          simp [hfne.symm]
        simp only [↓reduceIte]
        have hsum : ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u),
            ((if x = u then C u - 2 else if x = v then C v + 1 else C x) +
             (if x = u then 2 else 0)) =
            ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun u), C x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          by_cases hxu : x = u
          · subst hxu; simp; omega
          · have hxv : x ≠ v := fun h => hv_nmem (h ▸ hx)
            simp [hxu, hxv]
        rw [Finset.sum_add_distrib] at hsum
        simp [hu_mem] at hsum
        omega
      · by_cases hwv : w = φ.toFun v
        · subst hwv
          have hv_mem : v ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun v) := by simp
          have hu_nmem : u ∉ Finset.univ.filter (fun x => φ.toFun x = φ.toFun v) := by
            simp [hfne]
          simp only [hwu, ↓reduceIte]
          have hsum : ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun v),
              (if x = u then C u - 2 else if x = v then C v + 1 else C x) =
              ∑ x ∈ Finset.univ.filter (fun x => φ.toFun x = φ.toFun v),
                (C x + if x = v then 1 else 0) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxu : x ≠ u := fun h => hu_nmem (h ▸ hx)
            by_cases hxv : x = v
            · subst hxv; simp [hne.symm]
            · simp [hxu, hxv]
          rw [hsum, Finset.sum_add_distrib]
          simp [hv_mem]
        · simp only [hwu, hwv, ↓reduceIte]
          refine le_of_eq (Finset.sum_congr rfl ?_)
          intro x hx
          simp at hx
          have hxu : x ≠ u := fun h => hwu (hx.symm.trans (congrArg φ.toFun h))
          have hxv : x ≠ v := fun h => hwv (hx.symm.trans (congrArg φ.toFun h))
          simp [hxu, hxv]

/-- Any legal play upstairs projects via a weak homomorphism to a dominating play downstairs. -/
lemma WeakHom.push_reach {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) {C D : Stock U} (hr : Reach F C D) :
    ∃ E : Stock V, Reach G (pushStock φ.toFun C) E ∧ LeStock (pushStock φ.toFun D) E := by
  induction hr with
  | refl => exact ⟨pushStock φ.toFun C, Relation.ReflTransGen.refl, fun _ => le_rfl⟩
  | @tail D1 D2 _ hstep ih =>
    obtain ⟨E1, hR1, hle1⟩ := ih
    obtain ⟨E2, hopt, hle2⟩ := pushStock_step_le φ hstep
    cases hopt with
    | inl heq =>
      exact ⟨E1, hR1, fun w => le_trans (hle2 w) (heq ▸ hle1 w)⟩
    | inr hM =>
      obtain ⟨E2', hM', hle2'⟩ := hM.mono hle1
      exact ⟨E2', hR1.tail hM', fun w => le_trans (hle2 w) (hle2' w)⟩

/-- Lift a stock on `G` to `F` via a section `σ`. -/
def liftStock {U V : Type*} [DecidableEq U] [Fintype V] (σ : V → U) (C : Stock V) : Stock U :=
  fun u => ∑ v : V, if σ v = u then C v else 0

lemma push_liftStock {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (f : U → V) (σ : V → U) (hσ : ∀ v, f (σ v) = v) (C : Stock V) :
    pushStock f (liftStock σ C) = C := by
  funext w
  unfold pushStock liftStock
  rw [Finset.sum_comm]
  have : ∀ v : V, (∑ u ∈ Finset.univ.filter (fun u => f u = w), if σ v = u then C v else 0)
      = if v = w then C v else 0 := by
    intro v
    by_cases hvw : v = w
    · subst hvw
      have hmem : σ v ∈ Finset.univ.filter (fun u => f u = v) := by simp [hσ v]
      rw [Finset.sum_ite_eq]; simp [hmem]
    · simp only [hvw, ↓reduceIte]
      refine Finset.sum_eq_zero ?_
      intro u hu
      simp at hu
      have hne : σ v ≠ u := by
        intro h
        apply hvw
        rw [← hσ v, h, hu]
      simp [hne]
  simp_rw [this]
  rw [Finset.sum_ite_eq']
  simp

/-- Rooted pebbling number definition: `p` works iff every stock of mass ≥ `p` wins at `r`. -/
def IsPebblingBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  ∀ C : Stock V, p ≤ mass C → Wins G C r

/-- Exact rooted `t`-pebbling bound. -/
def IsTPebblingBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (t p : ℕ) : Prop :=
  ∀ C : Stock V, p ≤ mass C → Delivers G C r t

/-- `(G, r)` is Class 0 at `r` if every stock of mass `|V|` wins at `r`. -/
def IsClass0 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V) : Prop :=
  IsPebblingBound G r (Fintype.card V)

/-- Exact rooted pebbling number `p(G, r) = p`. -/
def IsExactPebbling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) (p : ℕ) : Prop :=
  IsPebblingBound G r p ∧ (0 < p → ∃ D : Stock V, mass D = p - 1 ∧ Avoids G D r)

/-- Monotonicity of pebbling bounds under weak homomorphisms. -/
theorem WeakHom.pebbling_le {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {F : SimpleGraph U} {G : SimpleGraph V} {s : U} {a : V}
    (φ : WeakHom F G s a) {p : ℕ} (hF : IsPebblingBound F s p) :
    IsPebblingBound G a p := by
  intro C hmass
  have hσ_ex : ∀ v : V, ∃ u : U, φ.toFun u = v := φ.surj
  choose σ hσ using hσ_ex
  have hmass_lift : mass (liftStock σ C) = mass C := by
    unfold mass liftStock
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have hw := hF (liftStock σ C) (by rw [hmass_lift]; exact hmass)
  obtain ⟨E, hR, hE⟩ := hw
  obtain ⟨E', hR', hle'⟩ := φ.push_reach hR
  refine ⟨E', ?_, ?_⟩
  · rwa [push_liftStock φ.toFun σ hσ C] at hR'
  · calc 1 ≤ E s := hE
      _ ≤ pushStock φ.toFun E a := by
        unfold pushStock
        have hs : s ∈ Finset.univ.filter (fun u => φ.toFun u = a) := by simp [φ.map_root]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
      _ ≤ E' a := hle' a

end PaperR2
