import Spare
/- Linked partitions. Split the vertices of H into parts, each spanned by a connected graph with
   the two-pebbling property, so that every vertex has a neighbour in every other part.
   Then price(H) ≤ sum of the prices, and equality gives H the two-pebbling property.
   No bound on diameter, degree or order; no symmetry. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare
namespace Linked
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W] {H : Graph V} {K : Graph W}
  {X : W → Type} [∀ w, DecidableEq (X w)] {P : ∀ w, Graph (X w)}

/-- `K` only lists the parts; its edges are not used. -/
structure Parts (H : Graph V) (K : Graph W) (P : ∀ w, Graph (X w)) where
  e : ∀ w, X w → V
  hom : ∀ w {x y : X w}, (P w).adj x y → H.adj (e w x) (e w y)
  inj : ∀ w {x y : X w}, e w x = e w y → x = y
  apart : ∀ {w w' : W} {x : X w} {y : X w'}, e w x = e w' y → w = w'
  cover : ∀ v, ∃ w, ∃ x : X w, e w x = v
  link : ∀ {w w' : W}, w ≠ w' → ∀ x : X w, ∃ y : X w', H.adj (e w x) (e w' y)

theorem total_map {α β : Type} (l : List α) (h : α → β) (g : β → Nat) :
    total (l.map h) g = total l fun a => g (h a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, total, ih]

theorem total_flatMap {α β : Type} (l : List α) (h : α → List β) (g : β → Nat) :
    total (l.flatMap h) g = total l fun a => total (h a) g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, total_append, total, ih]

theorem split_one {α : Type} [DecidableEq α] {l : List α} (n : l.Nodup) {a : α} (m : a ∈ l) (g : α → Nat) :
    total l g = g a + total (l.erase a) g := by
  rw [total_nodup_perm_eq l (a :: l.erase a) n
    (List.nodup_cons.mpr ⟨fun t => ((List.Nodup.mem_erase_iff n).mp t).1 rfl, List.Nodup.erase a n⟩)
    (fun b => by
      rw [List.mem_cons, List.Nodup.mem_erase_iff n]
      by_cases i : b = a
      · subst i; simp [m]
      · simp [i])]
  rfl

theorem covers_delivers {A D : Board V} {r : V} {k : Nat} (c : CoversDist H A D) (d : Delivers H D r k) :
    Delivers H A r k := by
  obtain ⟨E, p, e⟩ := c
  obtain ⟨F, q, f⟩ := delivers_mono H e d
  exact ⟨F, reach_trans p q, f⟩

namespace Parts
variable (Q : Parts H K P)

theorem sum (f : V → Nat) :
    total H.verts f = total K.verts fun w => total (P w).verts fun x => f (Q.e w x) := by
  rw [total_nodup_perm_eq H.verts (K.verts.flatMap fun w => (P w).verts.map (Q.e w)) H.nodup ?_ ?_,
    total_flatMap]
  · apply total_congr; intro w _; exact total_map _ _ _
  · refine List.pairwise_flatMap.mpr ⟨fun w _ => ?_, ?_⟩
    · exact List.pairwise_map.mpr ((P w).nodup.imp fun n t => n (Q.inj w t))
    · refine K.nodup.imp fun n x hx y hy t => ?_
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact n (Q.apart t)
  · intro v
    refine ⟨fun _ => ?_, fun _ => H.complete v⟩
    obtain ⟨w, x, e⟩ := Q.cover v
    exact List.mem_flatMap.mpr ⟨w, K.complete w, List.mem_map.mpr ⟨x, (P w).complete x, e⟩⟩

/-- Put a board of one part on `H`. -/
def lay (w : W) (A : Board (X w)) : Board V := pushBoard (P w) (Q.e w) A

theorem lay_at (w : W) (A : Board (X w)) (x : X w) : Q.lay w A (Q.e w x) = A x := by
  refine Eq.trans (total_congr fun z _ => ?_) (total_ite_eq (P w).nodup ((P w).complete x) (A x))
  by_cases i : z = x
  · subst i; simp
  · have : Q.e w z ≠ Q.e w x := fun t => i (Q.inj w t)
    simp [i, this]

theorem lay_off (w : W) (A : Board (X w)) {v : V} (h : ∀ x, Q.e w x ≠ v) : Q.lay w A v = 0 :=
  total_zero_of_all_zero fun x _ => by simp [h x]

theorem lay_other {w w' : W} (n : w ≠ w') (A : Board (X w)) (x : X w') : Q.lay w A (Q.e w' x) = 0 :=
  Q.lay_off w A fun _ t => n (Q.apart t)

theorem lay_add (w : W) (A C : Board (X w)) : Q.lay w (addBoard A C) = addBoard (Q.lay w A) (Q.lay w C) := by
  funext v
  show _ = total _ _ + total _ _
  rw [← total_add]
  apply total_congr; intro x _
  simp only [addBoard]; split <;> omega

theorem lay_step (w : W) {A C : Board (X w)} (s : Step (P w) A C) : Step H (Q.lay w A) (Q.lay w C) := by
  obtain ⟨u, v, adj, two, du, dv, rest⟩ := s
  refine ⟨Q.e w u, Q.e w v, Q.hom w adj, ?_, ?_, ?_, fun z a b => ?_⟩
  · rw [Q.lay_at]; exact two
  · rw [Q.lay_at, Q.lay_at]; exact du
  · rw [Q.lay_at, Q.lay_at]; exact dv
  · apply total_congr; intro x _
    by_cases i : Q.e w x = z
    · have a1 : x ≠ u := fun t => a (by rw [← i, t])
      have a2 : x ≠ v := fun t => b (by rw [← i, t])
      simp only [i, ite_true]; exact rest x a1 a2
    · simp [i]

theorem lay_reach (w : W) {A C : Board (X w)} (s : Reach (P w) A C) : Reach H (Q.lay w A) (Q.lay w C) := by
  induction s with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (Q.lay_step w s)

theorem lay_wins (w : W) {A : Board (X w)} {x : X w} {k : Nat} (d : Delivers (P w) A x k) :
    Delivers H (Q.lay w A) (Q.e w x) k := by
  obtain ⟨Z, p, z⟩ := d
  exact ⟨_, Q.lay_reach w p, by rw [Q.lay_at]; exact z⟩

/-- All pairs of one part move to another part. -/
theorem sweep {i s : W} (n : i ≠ s) (R : Board (X i)) :
    ∃ T : Board (X s), mass (P s) T = pairSum (P i) R ∧ CoversDist H (Q.lay i R) (Q.lay s T) := by
  classical
  let l := fun x => Classical.choose (Q.link n x)
  have hl : ∀ x, H.adj (Q.e i x) (Q.e s (l x)) := fun x => Classical.choose_spec (Q.link n x)
  have go : ∀ xs : List (X i), CoversDist H (fun v => total xs fun x => if Q.e i x = v then R x else 0)
      (fun v => total xs fun x => if Q.e s (l x) = v then R x / 2 else 0) := by
    intro xs
    induction xs with
    | nil => exact ⟨_, .refl _, leBoard_refl _⟩
    | cons x xs ih =>
      have one : CoversDist H (fun v => if Q.e i x = v then R x else 0)
          (fun v => if Q.e s (l x) = v then R x / 2 else 0) := by
        refine coversDist_mono H (A := single (Q.e i x) (2 * (R x / 2))) (fun v => ?_)
          ⟨_, reach_edge_push H (hl x) (R x / 2), fun v => ?_⟩
        · by_cases t : Q.e i x = v
          · simp [single, t]; omega
          · simp [single, t, Ne.symm t]
        · by_cases t : Q.e s (l x) = v
          · simp [single, t]
          · simp [single, t, Ne.symm t]
      exact coversDist_add H one ih
  refine ⟨pushBoard (P i) l fun x => R x / 2, pushBoard_mass (P i) (P s) l _, ?_⟩
  obtain ⟨Z, p, z⟩ := go (P i).verts
  refine ⟨Z, p, fun v => Nat.le_trans ?_ (z v)⟩
  by_cases h : ∃ y, Q.e s y = v
  · obtain ⟨y, rfl⟩ := h
    rw [Q.lay_at]
    apply total_le_total; intro x _
    by_cases t : l x = y
    · simp [t]
    · simp [t]
  · rw [Q.lay_off s _ fun y t => h ⟨y, t⟩]; omega

theorem sweep_all {s : W} (R : ∀ w, Board (X w)) : ∀ l : List W, (∀ w, w ∈ l → w ≠ s) →
    ∃ T : Board (X s), mass (P s) T = total l (fun w => pairSum (P w) (R w)) ∧
      CoversDist H (fun v => total l fun w => Q.lay w (R w) v) (Q.lay s T) := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun _ => 0, total_zero_of_all_zero fun _ _ => rfl, _, .refl _, fun v => ?_⟩
    exact Nat.le_of_eq (total_zero_of_all_zero fun x _ => by simp)
  | cons w l ih =>
    intro h
    obtain ⟨T, m, c⟩ := ih fun u m => h u (List.mem_cons_of_mem _ m)
    obtain ⟨T1, m1, c1⟩ := Q.sweep (h w (by simp)) (R w)
    refine ⟨addBoard T1 T, by rw [mass_add, m, m1]; rfl, ?_⟩
    rw [Q.lay_add]
    exact coversDist_add H c1 c

/-- The board on one part. -/
def at_ (B : Board V) (w : W) : Board (X w) := fun x => B (Q.e w x)

theorem mass_parts (B : Board V) : mass H B = total K.verts fun w => mass (P w) (Q.at_ B w) := Q.sum B

theorem score_parts (B : Board V) : score H B = total K.verts fun w => score (P w) (Q.at_ B w) := by
  rw [score_eq, Q.sum]
  apply total_congr; intro w _
  rw [score_eq]; rfl

theorem lay_le {B : Board V} {w : W} {A : Board (X w)} (h : leBoard A (Q.at_ B w)) : leBoard (Q.lay w A) B := by
  intro v
  by_cases i : ∃ x, Q.e w x = v
  · obtain ⟨x, rfl⟩ := i; rw [Q.lay_at]; exact h x
  · rw [Q.lay_off w A fun x t => i ⟨x, t⟩]; omega

theorem lay_two {B : Board V} {w w' : W} (n : w ≠ w') {A : Board (X w)} {C : Board (X w')}
    (h : leBoard A (Q.at_ B w)) (h' : leBoard C (Q.at_ B w')) :
    leBoard (addBoard (Q.lay w A) (Q.lay w' C)) B := by
  intro v
  by_cases i : ∃ x, Q.e w x = v
  · obtain ⟨x, rfl⟩ := i
    simp only [addBoard, Q.lay_at, Q.lay_other n.symm]; exact h x
  · simp only [addBoard]; rw [Q.lay_off w A fun x t => i ⟨x, t⟩]
    have := Q.lay_le h' v; omega

theorem lay_all (B : Board V) (v : V) : (total K.verts fun w => Q.lay w (Q.at_ B w) v) = B v := by
  obtain ⟨w, x, rfl⟩ := Q.cover v
  refine Eq.trans (total_congr fun u _ => ?_) (total_ite_eq K.nodup (K.complete w) _)
  by_cases i : u = w
  · subst i; simp [Q.lay_at, at_]
  · simp [i, Q.lay_other i]

/-- A double win inside another part gives one pebble on the root. -/
theorem cross {i s : W} (n : i ≠ s) (r : X s) :
    ∃ y : X i, ∀ A, Delivers (P i) A y 2 → Delivers H (Q.lay i A) (Q.e s r) 1 := by
  obtain ⟨y, a⟩ := Q.link n.symm r
  exact ⟨y, fun A d => near_two (H.symm a) (Q.lay_wins i d)⟩

theorem half_pairs {U : Type} [DecidableEq U] {G : Graph U} (A : Board U) : 2 * mass G A ≤ 2 * pairSum G A + score G A := by
  rw [score_eq]; unfold mass pairSum
  rw [← total_scale_left, ← total_scale_left, ← total_add]
  apply total_le_total; intro v _
  split <;> omega

variable (c : ∀ w, Connected (P w)) (tp : ∀ w, HasGlobal2PP (P w) (c w)) (hc : Connected H)
include Q tp

/-- **Price bound.** -/
theorem price : piK H hc 1 ≤ total K.verts fun w => piK (P w) (c w) 1 := by
  apply piK_le_of_upper
  intro t B m
  obtain ⟨s, r, rfl⟩ := Q.cover t
  by_cases rich : ∃ i, i ≠ s ∧ 2 * piK (P i) (c i) 1 + 1 ≤ score (P i) (Q.at_ B i)
  · obtain ⟨i, n, big⟩ := rich
    obtain ⟨y, go⟩ := Q.cross n r
    exact delivers_mono H (Q.lay_le (leBoard_refl _)) (go _ (tp i y _ big))
  have poor : ∀ i, i ≠ s → score (P i) (Q.at_ B i) ≤ 2 * piK (P i) (c i) 1 := fun i n => by
    have : ¬ 2 * piK (P i) (c i) 1 + 1 ≤ score (P i) (Q.at_ B i) := fun t => rich ⟨i, n, t⟩
    omega
  have away : ∀ w, w ∈ K.verts.erase s → w ≠ s := fun w h => ((List.Nodup.mem_erase_iff K.nodup).mp h).1
  obtain ⟨T, mt, ct⟩ := Q.sweep_all (Q.at_ B) (K.verts.erase s) away
  rw [Q.mass_parts, split_one K.nodup (K.complete s), split_one K.nodup (K.complete s)] at m
  have l : total (K.verts.erase s) (fun w => mass (P w) (Q.at_ B w)) ≤
      total (K.verts.erase s) (fun w => pairSum (P w) (Q.at_ B w)) +
      total (K.verts.erase s) (fun w => piK (P w) (c w) 1) := by
    rw [← total_add]
    apply total_le_total; intro w h
    have a := half_pairs (G := P w) (Q.at_ B w); have b := poor w (away w h); omega
  have d : Delivers (P s) (addBoard (Q.at_ B s) T) r 1 :=
    (piK_spec (P s) (c s) 1).1 r _ (by rw [mass_add]; omega)
  have h := Q.lay_wins s d
  rw [Q.lay_add] at h
  refine covers_delivers (coversDist_mono H (fun v => ?_)
    (coversDist_add H ⟨_, .refl _, leBoard_refl _⟩ ct)) h
  have := Q.lay_all B v
  rw [split_one K.nodup (K.complete s)] at this
  exact Nat.le_of_eq this

/-- **Two pebbles.** If the price of `H` is the sum of the prices of its parts, then `H` has the
two-pebbling property. -/
theorem two (full : (total K.verts fun w => piK (P w) (c w) 1) ≤ piK H hc 1) : HasGlobal2PP H hc := by
  intro t B m
  obtain ⟨s, r, rfl⟩ := Q.cover t
  let f := fun w => piK (P w) (c w) 1
  let g := fun w => score (P w) (Q.at_ B w)
  have m : 2 * total K.verts f + 1 ≤ total K.verts g := by
    have := Q.score_parts B
    have e : mass H B + supportSize H B = score H B := rfl
    show 2 * (total K.verts fun w => piK (P w) (c w) 1) + 1 ≤ total K.verts fun w => score (P w) (Q.at_ B w)
    omega
  by_cases home : 2 * f s + 1 ≤ g s
  · exact delivers_mono H (Q.lay_le (leBoard_refl _)) (Q.lay_wins s (tp s r _ home))
  have ⟨i, n, big⟩ : ∃ i, i ≠ s ∧ 2 * f i + 1 ≤ g i := by
    apply Classical.byContradiction; intro no
    have : total K.verts g ≤ total K.verts fun w => 2 * f w := total_le_total fun w _ => by
      by_cases t : w = s
      · subst t; omega
      · have : ¬ 2 * f w + 1 ≤ g w := fun h => no ⟨w, t, h⟩
        omega
    rw [total_scale_left] at this; omega
  by_cases more : ∃ j, j ≠ s ∧ j ≠ i ∧ 2 * f j + 1 ≤ g j
  · obtain ⟨j, js, ji, bj⟩ := more
    obtain ⟨y, go⟩ := Q.cross n r
    obtain ⟨z, go'⟩ := Q.cross js r
    exact (delivers_split H B (Q.e s r) 1 1).mpr ⟨_, _, Q.lay_two ji.symm (leBoard_refl _) (leBoard_refl _),
      go _ (tp i y _ big), go' _ (tp j z _ bj)⟩
  have most : 2 * f i + 2 * f s + 1 ≤ g i + g s := by
    have : total K.verts g + (2 * f s + 2 * f i) ≤ 2 * total K.verts f + (g s + g i) := by
      rw [← total_ite_eq K.nodup (K.complete s) (2 * f s), ← total_ite_eq K.nodup (K.complete i) (2 * f i),
        ← total_ite_eq K.nodup (K.complete s) (g s), ← total_ite_eq K.nodup (K.complete i) (g i),
        ← total_scale_left]
      simp only [← total_add]
      apply total_le_total; intro w _
      by_cases a : w = s
      · subst a; simp [Ne.symm n]; omega
      by_cases b : w = i
      · subst b; simp [a]; omega
      · have : ¬ 2 * f w + 1 ≤ g w := fun h => more ⟨w, a, b, h⟩
        simp [a, b]; omega
    omega
  obtain ⟨y, go⟩ := Q.cross n r
  have half : g s ≤ 2 * mass (P s) (Q.at_ B s) := by
    show score _ _ ≤ _
    rw [score_eq]; unfold mass; rw [← total_scale_left]
    apply total_le_total; intro v _; split <;> omega
  have size : (P i).order ≤ f i :=
    Nat.le_trans (piRooted_ge_order (P i) (c i) y) (piRooted_le_piK (P i) (c i) y 1)
  obtain ⟨S, R, le, w, p⟩ := spare size (tp i y) (f s - mass (P s) (Q.at_ B s)) (Q.at_ B i)
    (show _ ≤ g i by omega)
  obtain ⟨T, mt, ct⟩ := Q.sweep n R
  have d : Delivers (P s) (addBoard (Q.at_ B s) T) r 1 :=
    (piK_spec (P s) (c s) 1).1 r _ (by rw [mass_add]; show f s ≤ _; omega)
  have h := Q.lay_wins s d
  rw [Q.lay_add] at h
  refine (delivers_split H B (Q.e s r) 1 1).mpr ⟨Q.lay i S, addBoard (Q.lay s (Q.at_ B s)) (Q.lay i R), ?_,
    go _ w, covers_delivers (coversDist_add H ⟨_, .refl _, leBoard_refl _⟩ ct) h⟩
  have := Q.lay_two (B := B) n (A := addBoard S R) (C := Q.at_ B s) le (leBoard_refl _)
  rw [Q.lay_add] at this
  intro v; have := this v; simp only [addBoard] at this ⊢; omega

end Parts
end Linked
#print axioms Linked.Parts.price
#print axioms Linked.Parts.two
