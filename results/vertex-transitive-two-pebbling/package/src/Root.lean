import Base
/- Rooted joins. Only one root is used and pebbles only move toward its part, so a partition needs
   links in one direction only: every vertex of the outer part has a neighbour in the root's part,
   and the outer part's own root is a neighbour of the root. Parts may have any sizes.
   No bound on diameter, degree or order. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Linked Chain
namespace Root
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {H : Graph V} {P Q S : V → Prop} {r q : V} {f g : Nat}

/-- The board lives on `S`. -/
def On (S : V → Prop) (B : Board V) : Prop := ∀ v, B v ≠ 0 → S v

theorem On.sub {B C : Board V} (h : On S B) (le : leBoard C B) : On S C :=
  fun v n => h v (by have := le v; omega)

/-- `f` behaves as a price for boards on `S` with root `r`, and the two-pebbling bound holds there. -/
structure Ready (H : Graph V) (S : V → Prop) (r : V) (f : Nat) : Prop where
  size : ∀ B, On S B → supportSize H B ≤ f
  one : ∀ B, On S B → f ≤ mass H B → Delivers H B r 1
  two : ∀ B, On S B → 2 * f + 1 ≤ score H B → Delivers H B r 2

/-- Spare pairs for boards on `S`. -/
theorem spare_on (R : Ready H S r f) : ∀ j B, On S B → 2 * f + 1 + 2 * j ≤ score H B →
    ∃ W E, leBoard (addBoard W E) B ∧ Delivers H W r 2 ∧ j ≤ pairSum H E := by
  classical
  intro j
  induction j with
  | zero => intro B o h; exact ⟨B, fun _ => 0, fun v => by simp [addBoard], R.two B o h, by omega⟩
  | succ j ih =>
    intro B o h
    by_cases tall : ∃ v, 3 ≤ B v
    · obtain ⟨v, hv⟩ := tall
      let B0 : Board V := fun w => if w = v then B v - 2 else B w
      have o0 : On S B0 := o.sub fun w => by
        by_cases i : w = v
        · subst i; simp [B0]
        · simp [B0, i]
      have := total_one_site (G := H) (fun w => B0 w + if 0 < B0 w then 1 else 0)
        (fun w => B w + if 0 < B w then 1 else 0) v (fun w n => by simp [B0, n])
      have s : score H B0 + 2 = score H B := by
        rw [score_eq, score_eq]
        have a : 0 < B v := by omega
        have b : 0 < B v - 2 := by omega
        have ev : B0 v = B v - 2 := by simp [B0]
        simp only [ev, a, b, ite_true] at this
        omega
      obtain ⟨W, E, le, w, p⟩ := ih B0 o0 (by omega)
      refine ⟨W, addBoard E (single v 2), fun u => ?_, w, ?_⟩
      · have := le u
        by_cases i : u = v
        · subst i; simp [B0, addBoard, single] at this ⊢; omega
        · simp [B0, addBoard, single, i] at this ⊢; omega
      · have := pair_single (G := H) E v 2; omega
    have flat : ∀ v, B v ≤ 2 := fun v => by
      have : ¬ 3 ≤ B v := fun t => tall ⟨v, t⟩
      omega
    have fs := flat_score (G := H) flat
    have sl := R.size B o
    obtain ⟨D, dl, dp, ds⟩ := lower (G := H) flat (j+1) (by omega)
    have w := R.two D (o.sub dl) (by omega)
    obtain ⟨W, wl, ww, wp, full⟩ := settle _ D rfl dl w
    refine ⟨W, fun v => if B v = 2 ∧ W v = 0 then 2 else 0, fun v => ?_, ww, ?_⟩
    · have := wl v
      simp only [addBoard]; split <;> omega
    · have : pairSum H B ≤ pairSum H W + pairSum H (fun v => if B v = 2 ∧ W v = 0 then 2 else 0) := by
        unfold pairSum
        rw [← total_add]
        apply total_le_total; intro v _
        have a := flat v; have b := wl v; have c := full v
        by_cases t : B v = 2
        · have := c t
          by_cases z : W v = 0
          · simp [t, z]
          · simp [t, z]; omega
        · have : B v / 2 = 0 := by omega
          omega
      omega

/-- All pairs of the outer part move into the root's part. -/
theorem sweep_on (link : ∀ v, Q v → ∃ w, P w ∧ H.adj v w) {E : Board V} (o : On Q E) :
    ∃ T, On P T ∧ mass H T = pairSum H E ∧ CoversDist H E T := by
  classical
  let l := fun v => if h : Q v then Classical.choose (link v h) else v
  have hl : ∀ v, Q v → P (l v) ∧ H.adj v (l v) := fun v h => by
    simp only [l, h, dite_true]; exact Classical.choose_spec (link v h)
  have go : ∀ xs : List V, CoversDist H (fun v => total xs fun x => if x = v then E x else 0)
      (fun v => total xs fun x => if l x = v then E x / 2 else 0) := by
    intro xs
    induction xs with
    | nil => exact ⟨_, .refl _, leBoard_refl _⟩
    | cons x xs ih =>
      have one : CoversDist H (fun v => if x = v then E x else 0) (fun v => if l x = v then E x / 2 else 0) := by
        by_cases z : E x = 0
        · exact ⟨_, .refl _, fun v => by simp [z]⟩
        refine coversDist_mono H (A := single x (2 * (E x / 2))) (fun v => ?_)
          ⟨_, reach_edge_push H (hl x (o x z)).2 (E x / 2), fun v => ?_⟩
        · by_cases t : x = v
          · simp [single, t]; omega
          · simp [single, t, Ne.symm t]
        · by_cases t : l x = v
          · simp [single, t]
          · simp [single, t, Ne.symm t]
      exact coversDist_add H one ih
  refine ⟨pushBoard H l fun x => E x / 2, fun w n => ?_, pushBoard_mass H H l _, ?_⟩
  · apply Classical.byContradiction; intro no
    refine n (total_zero_of_all_zero fun x _ => ?_)
    by_cases t : l x = w
    · by_cases z : E x = 0
      · simp [z]
      · exact absurd (t ▸ (hl x (o x z)).1) no
    · simp [t]
  · obtain ⟨Z, p, z⟩ := go H.verts
    have e : (fun v => total H.verts fun x => if x = v then E x else 0) = E := by
      funext v
      refine Eq.trans (total_congr fun x _ => ?_) (total_ite_eq H.nodup (H.complete v) (E v))
      by_cases i : x = v
      · subst i; simp
      · simp [i]
    rw [e] at p
    exact ⟨Z, p, z⟩

theorem half (A : Board V) : score H A ≤ 2 * mass H A := by
  rw [score_eq]; unfold mass; rw [← total_scale_left]
  apply total_le_total; intro v _; split <;> omega

/-- **Rooted join.** -/
theorem join (p : Ready H P r f) (o : Ready H Q q g) (gate : H.adj q r)
    (link : ∀ v, Q v → ∃ w, P w ∧ H.adj v w) : Ready H (fun v => P v ∨ Q v) r (f + g) := by
  classical
  have cut : ∀ B, On (fun v => P v ∨ Q v) B → ∃ B1 B2, On P B1 ∧ On Q B2 ∧ B = addBoard B1 B2 ∧
      score H B = score H B1 + score H B2 ∧ supportSize H B = supportSize H B1 + supportSize H B2 := by
    intro B h
    refine ⟨fun v => if P v then B v else 0, fun v => if P v then 0 else B v, fun v n => ?_, fun v n => ?_,
      ?_, ?_, ?_⟩
    · by_cases i : P v
      · exact i
      · simp [i] at n
    · by_cases i : P v
      · simp [i] at n
      · simp [i] at n; exact (h v n).resolve_left i
    · funext v; by_cases i : P v <;> simp [addBoard, i]
    · rw [score_eq, score_eq, score_eq, ← total_add]
      apply total_congr; intro v _; by_cases i : P v <;> simp [i]
    · rw [support_count, support_count, support_count]; unfold mass; rw [← total_add]
      apply total_congr; intro v _; by_cases i : P v <;> simp [i]
  refine ⟨fun B h => ?_, fun B h m => ?_, fun B h m => ?_⟩
  · obtain ⟨B1, B2, o1, o2, _, _, s⟩ := cut B h
    have := p.size B1 o1; have := o.size B2 o2; omega
  · obtain ⟨B1, B2, o1, o2, e, _, _⟩ := cut B h
    subst e
    rw [mass_add] at m
    by_cases rich : 2 * g + 1 ≤ score H B2
    · exact delivers_mono H (fun v => by simp [addBoard]) (near_two gate (o.two B2 o2 rich))
    obtain ⟨T, ot, mt, ct⟩ := sweep_on link o2
    have hp := Parts.half_pairs (G := H) B2
    have d := p.one (addBoard B1 T) (fun v n => by
      by_cases z : B1 v = 0
      · exact ot v (by simpa [addBoard, z] using n)
      · exact o1 v z) (by rw [mass_add]; omega)
    exact covers_delivers (coversDist_add H ⟨_, .refl _, leBoard_refl _⟩ ct) d
  · obtain ⟨B1, B2, o1, o2, e, s, _⟩ := cut B h
    subst e
    by_cases home : 2 * f + 1 ≤ score H B1
    · exact delivers_mono H (fun v => by simp [addBoard]) (p.two B1 o1 home)
    have hm := half (H := H) B1
    obtain ⟨W, E, le, w, pe⟩ := spare_on o (f - mass H B1) B2 o2 (by omega)
    obtain ⟨T, ot, mt, ct⟩ := sweep_on link (o2.sub (C := E) fun v => by
      have := le v; simp only [addBoard] at this; omega)
    have d := p.one (addBoard B1 T) (fun v n => by
      by_cases z : B1 v = 0
      · exact ot v (by simpa [addBoard, z] using n)
      · exact o1 v z) (by rw [mass_add]; omega)
    refine (delivers_split H _ r 1 1).mpr ⟨W, addBoard B1 E, fun v => ?_, near_two gate w,
      covers_delivers (coversDist_add H ⟨_, .refl _, leBoard_refl _⟩ ct) d⟩
    have := le v; simp only [addBoard] at this ⊢; omega

/-- A single vertex. -/
theorem point (r : V) : Ready H (fun v => v = r) r 1 := by
  have at_ : ∀ B, On (fun v => v = r) B → B = single r (B r) := fun B h => by
    funext v; by_cases i : v = r
    · subst i; simp [single]
    · have : B v = 0 := Classical.byContradiction fun n => i (h v n)
      simp [single, i, this]
  have m : ∀ B, On (fun v => v = r) B → mass H B = B r := fun B h => by
    have := at_ B h; rw [this, mass_single]; simp [single]
  have s : ∀ B, On (fun v => v = r) B → supportSize H B ≤ 1 := fun B h => by
    have le : supportSize H B ≤ mass H (single r 1) := by
      rw [support_count]
      apply mass_mono H; intro v
      by_cases i : v = r
      · subst i; simp [single]; split <;> omega
      · have : B v = 0 := Classical.byContradiction fun n => i (h v n)
        simp [single, i, this]
    rwa [mass_single] at le
  refine ⟨s, fun B h k => ⟨B, .refl _, by rw [← m B h]; exact k⟩, fun B h k => ⟨B, .refl _, ?_⟩⟩
  have a := m B h; have b := s B h
  have e : score H B = mass H B + supportSize H B := rfl
  omega

/-- A closed graph sitting inside `H`. -/
theorem block {X : Type} [DecidableEq X] {K : Graph X} (c : Connected K) (F : Full K c) (e : X → V)
    (hom : ∀ {x y}, K.adj x y → H.adj (e x) (e y)) (inj : ∀ {x y}, e x = e y → x = y) (r : X) :
    Ready H (fun v => ∃ x, e x = v) (e r) K.order := by
  have at_ : ∀ (A : Board X) x, pushBoard K e A (e x) = A x := fun A x => by
    refine Eq.trans (total_congr fun z _ => ?_) (total_ite_eq K.nodup (K.complete x) (A x))
    by_cases i : z = x
    · subst i; simp
    · have : e z ≠ e x := fun t => i (inj t)
      simp [i, this]
  have off : ∀ (A : Board X) v, (∀ x, e x ≠ v) → pushBoard K e A v = 0 := fun A v h =>
    total_zero_of_all_zero fun x _ => by simp [h x]
  have step : ∀ {A C : Board X}, Step K A C → Step H (pushBoard K e A) (pushBoard K e C) := by
    rintro A C ⟨u, v, adj, two, du, dv, rest⟩
    refine ⟨e u, e v, hom adj, by rw [at_]; exact two, by rw [at_, at_]; exact du,
      by rw [at_, at_]; exact dv, fun z a b => ?_⟩
    apply total_congr; intro x _
    by_cases i : e x = z
    · simp only [i, ite_true]
      exact rest x (fun t => a (by rw [← i, t])) (fun t => b (by rw [← i, t]))
    · simp [i]
  have reach : ∀ {A C : Board X}, Reach K A C → Reach H (pushBoard K e A) (pushBoard K e C) := by
    intro A C s
    induction s with
    | refl => exact .refl _
    | tail _ s ih => exact .tail ih (step s)
  have sum : ∀ g : V → Nat, (∀ v, (∀ x, e x ≠ v) → g v = 0) →
      total H.verts g = total K.verts fun x => g (e x) := fun g z => by
    refine Eq.trans (total_congr fun v _ => ?_) (pushBoard_mass K H e fun x => g (e x))
    by_cases i : ∃ x, e x = v
    · obtain ⟨x, rfl⟩ := i; rw [at_]
    · rw [off _ _ fun x t => i ⟨x, t⟩]; exact z v fun x t => i ⟨x, t⟩
  have zero : ∀ B, On (fun v => ∃ x, e x = v) B → ∀ v, (∀ x, e x ≠ v) → B v = 0 := fun B h v n =>
    Classical.byContradiction fun t => by obtain ⟨x, i⟩ := h v t; exact n x i
  have back : ∀ B, On (fun v => ∃ x, e x = v) B → pushBoard K e (fun x => B (e x)) = B := fun B h => by
    funext v
    by_cases i : ∃ x, e x = v
    · obtain ⟨x, rfl⟩ := i; rw [at_]
    · rw [off _ _ fun x t => i ⟨x, t⟩, zero B h v fun x t => i ⟨x, t⟩]
  have send : ∀ B k, On (fun v => ∃ x, e x = v) B → Delivers K (fun x => B (e x)) r k →
      Delivers H B (e r) k := fun B k h ⟨Z, p, z⟩ =>
    ⟨_, back B h ▸ reach p, by rw [at_]; exact z⟩
  have mass_ : ∀ B, On (fun v => ∃ x, e x = v) B → mass H B = mass K fun x => B (e x) := fun B h =>
    sum B (zero B h)
  have supp : ∀ B, On (fun v => ∃ x, e x = v) B → supportSize H B = supportSize K fun x => B (e x) :=
    fun B h => by
      rw [support_count, support_count]
      exact sum _ fun v n => by simp [zero B h v n]
  refine ⟨fun B h => ?_, fun B h m => send B 1 h ?_, fun B h m => send B 2 h ?_⟩
  · rw [supp B h]; exact support_le _
  · exact (piK_spec K c 1).1 r _ (by rw [F.1, ← mass_ B h]; exact m)
  · refine F.2 r _ ?_
    rw [F.1, ← mass_ B h, ← supp B h]; exact m

/-- Sets reached from single vertices and closed graphs by rooted joins. -/
inductive Grown (H : Graph V) : (V → Prop) → V → Nat → Prop
  | point (r : V) : Grown H (fun v => v = r) r 1
  | ready {S : V → Prop} {r : V} {f : Nat} : Ready H S r f → Grown H S r f
  | join {P Q : V → Prop} {r q : V} {f g : Nat} : Grown H P r f → Grown H Q q g → H.adj q r →
      (∀ v, Q v → ∃ w, P w ∧ H.adj v w) → Grown H (fun v => P v ∨ Q v) r (f + g)

theorem Grown.isReady (h : Grown H S r f) : Ready H S r f := by
  induction h with
  | point r => exact Root.point r
  | ready h => exact h
  | join _ _ a l p o => exact Root.join p o a l

/-- **One rooted certificate settles a vertex-transitive graph.** If the certificate's total is at
most the price, the price equals it and the graph has the two-pebbling property. -/
theorem settles (hc : Connected H) (tr : TransitiveAt H r) (h : Grown H S r f) (all : ∀ v, S v)
    (low : f ≤ piK H hc 1) : piK H hc 1 = f ∧ HasGlobal2PP H hc := by
  have R := h.isReady
  have on : ∀ B, On S B := fun B v _ => all v
  have price : piK H hc 1 = f := by
    refine Nat.le_antisymm (piK_le_of_upper H hc 1 (fun t B m => ?_)) low
    obtain ⟨e, i⟩ := tr t
    have d := R.one (e.mapBoard B) (on _) (by rw [e.mapBoard_mass]; exact m)
    rw [← i] at d
    have j := e.symm.map_delivers d
    have b : e.symm.mapBoard (e.mapBoard B) = B := by
      funext v; change B (e.invFun (e.toFun v)) = B v; rw [e.left_inv]
    rw [b, show e.symm.toFun (e.toFun t) = t from e.left_inv t] at j
    exact j
  refine ⟨price, (one_root_iff hc r tr).mpr fun B m => R.two B (on B) ?_⟩
  rw [price] at m; exact m

/-- Price equal to order needs no lower bound. -/
theorem settles_order (hc : Connected H) (tr : TransitiveAt H r) (h : Grown H S r f) (all : ∀ v, S v)
    (le : f ≤ H.order) : Full H hc := by
  have o := order_le H hc r
  obtain ⟨p, t⟩ := settles hc tr h all (by omega)
  exact ⟨by omega, t⟩
end Root
#print axioms Root.join
#print axioms Root.block
#print axioms Root.settles
#print axioms Root.settles_order
