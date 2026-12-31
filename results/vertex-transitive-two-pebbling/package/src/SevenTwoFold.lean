import SevenDoubleCount

/-! # The two-fold law and edge saturation

`TwoFold` and `DenseTwoFold` are statements about ONE copy of `G`. Neither is proved here.
What is proved: `DenseTwoFold` removes every unbounded case of the rooted prism theorem, and a losing board
may always be taken on an edge-maximal graph. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## 1. Statements -/

/-- Intermediate branch predicate: Two pebbles at `r` cost at most eight more than one, within distance three. -/
def TwoFold : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 →
    ∀ C : Board V, piRooted G c r 1 + 8 ≤ mass G C → Delivers G C r 2

/-- Intermediate predicate, weaker than `TwoFold`. The same for boards whose halves, rounded up, exceed the
    price. `oddCount + pairSum` is the sum of the rounded-up halves. -/
def DenseTwoFold : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 →
    ∀ C : Board V, piRooted G c r 1 + 8 ≤ mass G C →
      piRooted G c r 1 + 1 ≤ oddCount G C + pairSum G C → Delivers G C r 2

theorem dense_of_twoFold (h : TwoFold) : DenseTwoFold :=
  fun V _ G c r d k C m _ => h V G c r d k C m

section One
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- The sum of rounded-up halves is monotone in the board. -/
theorem halves_mono {B C : Board V} (le : leBoard B C) :
    oddCount G B + pairSum G B ≤ oddCount G C + pairSum G C := by
  have key : ∀ D : Board V, oddCount G D + pairSum G D = total G.verts (fun v => (D v + 1)/2) := by
    intro D
    have a := mass_eq_two_pairSum_add_odd G D
    have b : mass G D = 2 * pairSum G D + total G.verts (fun v => D v % 2) := by
      unfold mass pairSum
      rw [Nat.two_mul,← total_add,← total_add]
      apply total_congr
      intro v _
      omega
    have e : total G.verts (fun v => (D v + 1)/2) =
        pairSum G D + total G.verts (fun v => D v % 2) := by
      unfold pairSum
      rw [← total_add]
      apply total_congr
      intro v _
      omega
    omega
  rw [key,key]
  exact total_le_total fun v _ => by have := le v; omega

/-- **Bounded defect.** Under the one-copy law every loss at total `2p` has `f + j + s ≤ 7`. -/
theorem defect_le_seven (law : DenseTwoFold) (c : Connected G) (d : Within G r)
    (hk : IsKConnected G 2) {A B : Board V}
    (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0)) :
    pairSum G B + pairSum G A + (oddCount G B + pairSum G B - piRooted G c r 1) ≤ 7 := by
  have gap := gap_pos (piRooted_spec G c r 1).1 bad big
  apply Classical.byContradiction
  intro far
  have m : mass G (addBoard B (halfFloor A)) = mass G B + pairSum G A := mass_add G B _
  have e := mass_eq_two_pairSum_add_odd G B
  have le : leBoard B (addBoard B (halfFloor A)) := fun v => Nat.le_add_right _ _
  have h := halves_mono (G := G) le
  exact drop_fails bad (law V G c r d hk _ (by omega) (by omega))

/-- Bounded defect puts the board in the finite core. This is the argument of
    `cheap_win_forces_s1_bounded` with its cheap win replaced by the bound it was used for. -/
theorem core_of_defect (c : Connected G) (d : Within G r) (hk : IsKConnected G 2)
    {A B : Board V} (big : 2 * piRooted G c r 1 ≤ mass G A + mass G B)
    (bad : ¬ Solves (Cart G K2Graph) (two A B) (r,0))
    (small : pairSum G B + pairSum G A +
      (oddCount G B + pairSum G B - piRooted G c r 1) ≤ 7) :
    oddCount G B + pairSum G B = piRooted G c r 1 + 1 ∧
    5 ≤ pairSum G B ∧ pairSum G B ≤ 6 ∧ pairSum G B + pairSum G A ≤ 6 ∧
    piRooted G c r 1 ≤ G.order + 1 ∧
    G.order + 2 * (piRooted G c r 1 - G.order) + 1 ≤
      bothOdd G A B + 2 * (pairSum G B + pairSum G A) := by
  have up : HasRootedUpper G r 1 (piRooted G c r 1) := (piRooted_spec G c r 1).1
  have hord := piRooted_ge_order G c r
  have gap := gap_pos up bad big
  have one : oddCount G B + pairSum G B = piRooted G c r 1 + 1 := by
    apply Classical.byContradiction
    intro ne
    exact bad (surplus_two_cheap_wins c d hk big (by omega) (by omega))
  have five : (piRooted G c r 1 - G.order) + 5 ≤ pairSum G B := by
    by_cases ff : ∀ x y, 2 ≤ B x → G.adj x y → B y % 2 = 1
    · exact (bad (fill_free_prism_wins c d hk big ff)).elim
    · have ex : ∃ x y, 2 ≤ B x ∧ G.adj x y ∧ B y % 2 = 0 := by
        apply Classical.byContradiction
        intro no
        exact ff fun x y p a => by
          apply Classical.byContradiction
          intro ne
          exact no ⟨x,y,p,a,by omega⟩
      obtain ⟨x,y,p,a,z⟩ := ex
      obtain ⟨B1,w1,f1,o1⟩ := fill_one a p z
      obtain ⟨E,k,w2,f2,o2,ff2⟩ := fill (G := G) B1
      have failB : ¬ Delivers G B r 2 := fun h => bad (solves1 h)
      have three := fill_free_evenCount_ge_3 c d hk ff2 (by omega)
        (fails_after (reach_trans w1 w2) failB)
      have eo := evenCount_add_oddCount G E
      omega
  have a0 : A r = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    exact bad ⟨two A B,.refl _,by simp [two]; omega⟩
  have b0 : B r = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    have h := light up (W := single r 1)
      (fun v => by by_cases e : v = r <;> simp [single,e]; omega) (self 1)
      (fun h => bad (solves1 h))
    rw [mass_single] at h
    have := mass_eq_two_pairSum_add_odd G B
    omega
  have bo := both_odd (G := G) a0 b0
  have ma := mass_eq_two_pairSum_add_odd G A
  have mb := mass_eq_two_pairSum_add_odd G B
  exact ⟨one,by omega,by omega,by omega,by omega,by omega⟩
end One

/-! ## 2. Adding edges -/

/-- `H` has the vertices of `G` and at least its edges. -/
def Extends {V : Type} (G H : Graph V) : Prop :=
  H.verts = G.verts ∧ ∀ u v, G.adj u v → H.adj u v

section Ext
variable {V : Type} {G H : Graph V} {r : V}

theorem Extends.refl (G : Graph V) : Extends G G := ⟨rfl,fun _ _ a => a⟩
theorem Extends.trans {K : Graph V} (a : Extends G H) (b : Extends H K) : Extends G K :=
  ⟨b.1.trans a.1,fun u v h => b.2 u v (a.2 u v h)⟩
theorem Extends.mass (x : Extends G H) (B : Board V) : mass H B = mass G B := by
  unfold GraphPebbling.Core.mass; rw [x.1]
theorem Extends.order (x : Extends G H) : H.order = G.order := by
  unfold Graph.order; rw [x.1]
theorem Extends.oddCount (x : Extends G H) (B : Board V) : oddCount H B = oddCount G B := by
  unfold GraphPebbling.Core.oddCount; rw [x.1]
theorem Extends.pairSum (x : Extends G H) (B : Board V) : pairSum H B = pairSum G B := by
  unfold GraphPebbling.Core.pairSum; rw [x.1]

theorem Extends.reach (x : Extends G H) {B C : Board V} (w : Reach G B C) : Reach H B C := by
  induction w with
  | refl => exact .refl _
  | tail _ s ih =>
    obtain ⟨u,v,a,rest⟩ := s
    exact .tail ih ⟨u,v,x.2 u v a,rest⟩
theorem Extends.delivers (x : Extends G H) {B : Board V} {k : Nat} (h : Delivers G B r k) :
    Delivers H B r k := by obtain ⟨E,w,l⟩ := h; exact ⟨E,x.reach w,l⟩
theorem Extends.solves (x : Extends G H) {B : Board V} (h : Solves G B r) : Solves H B r := by
  obtain ⟨E,w,l⟩ := h; exact ⟨E,x.reach w,l⟩

theorem Extends.walk (x : Extends G H) {u v : V} {k : Nat} (w : WalkLen G u v k) :
    WalkLen H u v k := by
  induction w with
  | refl => exact .refl _
  | step a _ ih => exact .step (x.2 _ _ a) ih
theorem Extends.connected (x : Extends G H) (c : Connected G) : Connected H :=
  fun u v => by obtain ⟨k,w⟩ := c u v; exact ⟨k,x.walk w⟩
theorem Extends.within (x : Extends G H) (d : Within G r) : Within H r :=
  fun v => by obtain ⟨k,l,w⟩ := d v; exact ⟨k,l,x.walk w⟩
theorem Extends.avoid (x : Extends G H) {S : List V} {u v : V} (w : WalkAvoid G S u v) :
    WalkAvoid H S u v := by
  induction w with
  | refl h => exact .refl h
  | step h a _ ih => exact .step h (x.2 _ _ a) ih
theorem Extends.kConnected (x : Extends G H) {k : Nat} (h : IsKConnected G k) :
    IsKConnected H k :=
  ⟨by rw [x.order]; exact h.1,fun S s u v a b => x.avoid (h.2 S s u v a b)⟩

/-- **Adding edges never raises the price.** -/
theorem Extends.price [DecidableEq V] (x : Extends G H) (c : Connected G) (c' : Connected H)
    (k : Nat) : piRooted H c' r k ≤ piRooted G c r k :=
  piRooted_le_of_upper H c' r k fun B m =>
    x.delivers ((piRooted_spec G c r k).1 B (by rw [x.mass] at m; exact m))

theorem Extends.cart (x : Extends G H) {W : Type} (K : Graph W) :
    Extends (Cart G K) (Cart H K) := by
  refine ⟨?_,?_⟩
  · show H.verts.flatMap _ = G.verts.flatMap _
    rw [x.1]
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    rcases h with ⟨h,e⟩ | ⟨e,h⟩
    · first | exact Or.inl ⟨x.2 _ _ h,e⟩ | exact Or.inl ⟨h,e⟩
    · first | exact Or.inr ⟨e,h⟩ | exact Or.inr ⟨e,x.2 _ _ h⟩

open Classical in
/-- Ordered non-adjacent pairs. -/
noncomputable def missing (G : Graph V) : Nat :=
  total G.verts fun u => total G.verts fun v => if G.adj u v then 0 else 1

theorem missing_lt (x : Extends G H) {u v : V} (new : H.adj u v) (old : ¬ G.adj u v) :
    missing H < missing G := by
  classical
  unfold missing
  rw [x.1]
  have point : ∀ a b, (if H.adj a b then 0 else 1) ≤ (if G.adj a b then 0 else 1) := by
    intro a b
    by_cases h : G.adj a b
    · simp [h,x.2 a b h]
    · by_cases h' : H.adj a b <;> simp [h,h']
  have strict : ∀ (l : List V) (f g : V → Nat), (∀ a, f a ≤ g a) → (∃ a ∈ l, f a < g a) →
      total l f < total l g := by
    intro l f g le ex
    induction l with
    | nil => obtain ⟨a,m,_⟩ := ex; cases m
    | cons b t ih =>
      have t1 : total t f ≤ total t g := total_le_total fun a _ => le a
      obtain ⟨a,m,h⟩ := ex
      simp only [total]
      cases m with
      | head => omega
      | tail _ m => have := ih ⟨a,m,h⟩; have := le b; omega
  apply strict
  · intro a; exact total_le_total fun b _ => point a b
  · refine ⟨u,G.complete u,strict _ _ _ (point u) ⟨v,G.complete v,?_⟩⟩
    simp [new,old]

/-- `P` fails on `G` and holds on every graph with more edges. -/
def EdgeMaximal (P : Graph V → Prop) (G : Graph V) : Prop :=
  ¬ P G ∧ ∀ H, Extends G H → (∃ u v, H.adj u v ∧ ¬ G.adj u v) → P H

/-- **Saturation.** A failure on `G` gives an edge-maximal failure with the same vertices. -/
theorem exists_edgeMaximal (P : Graph V → Prop) (G : Graph V) (bad : ¬ P G) :
    ∃ H, Extends G H ∧ EdgeMaximal P H := by
  generalize h : missing G = m
  induction m using Nat.strongRecOn generalizing G with
  | ind m ih =>
    by_cases s : EdgeMaximal P G
    · exact ⟨G,.refl G,s⟩
    · have ex : ∃ H, Extends G H ∧ (∃ u v, H.adj u v ∧ ¬ G.adj u v) ∧ ¬ P H := by
        apply Classical.byContradiction
        intro no
        exact s ⟨bad,fun H x n => Classical.byContradiction fun q => no ⟨H,x,n,q⟩⟩
      obtain ⟨H,x,⟨u,v,new,old⟩,q⟩ := ex
      obtain ⟨K,y,t⟩ := ih (missing H) (by rw [← h]; exact missing_lt x new old) H q rfl
      exact ⟨K,x.trans y,t⟩
end Ext

/-! ## 3. Reductions of the goal -/

/-- **Saturated minimal counterexample.** It is enough to rule out losing boards on graphs of
    minimal order in which every additional edge makes the board win. -/
theorem goal_of_saturated
    (hstep : ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
      Within G r → IsKConnected G 2 → GoalBelow G.order →
      ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B →
        ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G) : Goal := by
  apply goal_of_minimal
  intro V _ G c r d k below A B big
  apply Classical.byContradiction
  intro bad
  obtain ⟨H,x,s⟩ := exists_edgeMaximal
    (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G bad
  refine hstep V H (x.connected c) r (x.within d) (x.kConnected k)
    (by rw [x.order]; exact below) A B ?_ s
  rw [x.mass,x.mass]
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (x.price c (x.connected c) 1)) big

/-- The dense two-fold law may be checked on edge-maximal failures only. There every win costs
    at least nine, on that graph and on every larger one where the board still fails. -/
theorem dense_of_saturated
    (hstep : ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
      Within G r → IsKConnected G 2 → ∀ C : Board V,
      piRooted G c r 1 + 8 ≤ mass G C →
      piRooted G c r 1 + 1 ≤ oddCount G C + pairSum G C →
      (∀ W, leBoard W C → Solves G W r → 9 ≤ mass G W) →
      ¬ EdgeMaximal (fun H => Delivers H C r 2) G) : DenseTwoFold := by
  intro V _ G c r d k C big half
  apply Classical.byContradiction
  intro bad
  obtain ⟨H,x,s⟩ := exists_edgeMaximal (fun H => Delivers H C r 2) G bad
  have p := x.price (r := r) c (x.connected c) 1
  refine hstep V H (x.connected c) r (x.within d) (x.kConnected k) C
    (by rw [x.mass]; omega) (by rw [x.oddCount,x.pairSum]; omega) ?_ s
  intro W le win
  have := light (piRooted_spec H (x.connected c) r 1).1 le win s.1
  rw [x.mass] at this
  omega

/-- Intermediate branch predicate: The finite-defect core of the rooted prism theorem: no edge-maximal loss with one unit of surplus,
    five or six donor pairs and at most ten sites that are not odd in both layers. -/
def Core : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Graph V) (c : Connected G) (r : V),
    Within G r → IsKConnected G 2 → GoalBelow G.order →
    ∀ A B : Board V, 2 * piRooted G c r 1 ≤ mass G A + mass G B →
      oddCount G B + pairSum G B = piRooted G c r 1 + 1 →
      5 ≤ pairSum G B → pairSum G B ≤ 6 → pairSum G B + pairSum G A ≤ 6 →
      piRooted G c r 1 ≤ G.order + 1 →
      G.order + 2 * (piRooted G c r 1 - G.order) + 1 ≤
        bothOdd G A B + 2 * (pairSum G B + pairSum G A) →
      ¬ EdgeMaximal (fun H => Solves (Cart H K2Graph) (two A B) (r,0)) G

/-- **Reduction.** The rooted prism theorem follows from one law about a single copy of `G` and the
    finite-defect core. -/
theorem goal_of_dense_and_core (law : DenseTwoFold) (core : Core) : Goal := by
  apply goal_of_saturated
  intro V _ G c r d k below A B big sat
  obtain ⟨a,b,e,f,g,h⟩ := core_of_defect c d k big sat.1 (defect_le_seven law c d k big sat.1)
  exact core V G c r d k below A B big a b e f g h sat

/-- The core is also necessary, so nothing is lost in that half. -/
theorem core_of_goal (goal : Goal) : Core := by
  intro V _ G c r d k _ A B big _ _ _ _ _ _ sat
  have up := goal V G c r d k
  exact sat.1 ((piRooted_spec (Cart G K2Graph) (Cart_connected c edge_connected) (r,0) 1).1
    (two A B) (by rw [mass_layers,two_zero,two_one]; omega))

end Seven
