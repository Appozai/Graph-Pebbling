import Ride
import CutLink
/- Disjoint routes as pebble moves. If no small set of sites and tokens cuts the tokens off from the target,
all deliveries can be made at once. Route lengths do not matter. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Chain Sym Carry Orbit Law Grow Pile
namespace Flow
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V}

theorem count_eq {β : Type} (P : β → Prop) [DecidablePred P] : ∀ xs : List β, (total xs fun x => if P x then 1 else 0) = (xs.filter fun x => decide (P x)).length
  | [] => rfl
  | x :: xs => by
    show (if P x then 1 else 0) + total xs (fun x => if P x then 1 else 0) = _
    rw [count_eq P xs, List.filter_cons]
    by_cases k : P x <;> simp [k]; omega

theorem map_nodup {β α : Type} {f : β → α} (inj : ∀ a b, f a = f b → a = b) : ∀ {xs : List β}, xs.Nodup → (xs.map f).Nodup
  | [], _ => by simp
  | x :: xs, n => by
    have ⟨a, b⟩ := List.nodup_cons.mp n
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, map_nodup inj b⟩
    obtain ⟨y, ym, e⟩ := List.mem_map.mp m
    exact a (inj _ _ e ▸ ym)

open Classical in
theorem count_le {β α : Type} {f : β → α} (inj : ∀ a b, f a = f b → a = b) {xs : List β} (n : xs.Nodup) (S : List α) :
    (total xs fun x => if f x ∈ S then 1 else 0) ≤ S.length := by
  rw [count_eq (fun x => f x ∈ S), ← List.length_map (f := f)]
  refine Cut.length_le (map_nodup inj (n.sublist List.filter_sublist)) fun v m => ?_
  obtain ⟨x, xm, e⟩ := List.mem_map.mp m
  have := (List.mem_filter.mp xm).2
  exact e ▸ (by simpa using this)

/-- Sites, and single tokens `(w, s)` lying on `w`. -/
abbrev Node (V : Type) := V ⊕ (V × Nat)

def Arc (G : Graph V) (c : Connected G) (i : Nat) (g : Board V) (X T : V → Prop) : Node V → Node V → Prop
  | .inr (w, s), .inl u => s < g w ∧ dst c w u ≤ i ∧ ¬ X u
  | .inl u, .inl v => G.adj u v ∧ ¬ X u ∧ ¬ X v ∧ ¬ T u
  | _, _ => False

open Classical in
noncomputable def arcs (G : Graph V) (c : Connected G) (i : Nat) (g : Board V) (X T : V → Prop) : List (Node V × Node V) :=
  let A : List (Node V) := G.verts.map .inl ++ G.verts.flatMap fun w => (List.range (g w)).map fun s => .inr (w, s)
  (A.flatMap fun a => A.map fun b => (a, b)).filter fun e => decide (Arc G c i g X T e.1 e.2)

variable {c : Connected G} {i : Nat} {g : Board V} {X T : V → Prop}

theorem mem_arcs (a b : Node V) : (a, b) ∈ arcs G c i g X T ↔ Arc G c i g X T a b := by
  classical
  unfold arcs
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have l : ∀ u : V, (Sum.inl u : Node V) ∈ G.verts.map Sum.inl ++ G.verts.flatMap fun w => (List.range (g w)).map fun s => Sum.inr (w, s) :=
    fun u => List.mem_append_left _ (List.mem_map_of_mem (G.complete u))
  refine List.mem_flatMap.mpr ⟨a, ?_, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
  · rcases a with u | ⟨w, s⟩
    · exact l u
    · rcases b with v | _
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, G.complete w, List.mem_map.mpr ⟨s, List.mem_range.mpr h.1, rfl⟩⟩)
      · exact h.elim
  · rcases b with v | ⟨w, s⟩
    · exact l v
    · rcases a with u | ⟨w', s'⟩ <;> exact h.elim

theorem out {α : Type} {L : List (α × α)} {a b : α} {p : List α} (h : Cut.Route L a b p) {x : α} (m : x ∈ p) (n : x ≠ b) :
    ∃ y, (x, y) ∈ L := by
  induction h with
  | one a => simp at m; exact (n m).elim
  | @step a b c p e _ ih =>
    rcases List.mem_cons.mp m with k | k
    · exact ⟨b, k ▸ e⟩
    · exact ih k n

open Classical in
/-- One pebble slides along a simple route, using one pebble from every site before the end. -/
theorem carry {a b : Node V} {p : List (Node V)} (h : Cut.Route (arcs G c i g X T) a b p) (nd : p.Nodup) :
    ∀ u v, a = .inl u → b = .inl v →
      CoversDist G (addBoard (fun x => if (Sum.inl x : Node V) ∈ p ∧ x ≠ v then 1 else 0) (single u 1)) (single v 1) := by
  induction h with
  | one a =>
    intro u v e f
    have : u = v := by rw [e] at f; exact Sum.inl.inj f
    subst this
    exact cle fun x => by unfold addBoard; omega
  | @step a b c' p e t ih =>
    intro u v ha hb
    subst ha
    have ar := (mem_arcs _ _).mp e
    rcases b with u' | ⟨w, s⟩
    rotate_left
    · exact ar.elim
    have ⟨na, np⟩ := List.nodup_cons.mp nd
    have uv : u ≠ v := fun k => na (by rw [k, ← hb]; exact t.last)
    have uu : u ≠ u' := fun k => G.irrefl u (by have := ar.1; rwa [← k] at this)
    refine Odd.covers_trans ⟨_, reach_step (Cut.mv_step ar.1 ?_), fun x => ?_⟩ (ih np u' v rfl hb)
    · simp [addBoard, single, uv]
    · simp only [addBoard, single, Cut.mv]
      by_cases i : x = u
      · subst i; simp [uu, na]
      · by_cases j : x = u'
        · subst j; simp [i]
        · simp [i, j]

theorem site_walk {S : List (Node V)} {F : V → Prop} (hF : ∀ v, (Sum.inl v : Node V) ∈ S → F v) {u v : V} {n : Nat}
    (w : Go G (fun x => ¬ (X x ∨ F x)) u v n) (fu : ¬ (X u ∨ F u)) (tv : T v) :
    ∃ v', T v' ∧ Cut.Walk (arcs G c i g X T) (· ∈ S) (.inl u) (.inl v') := by
  induction w with
  | refl a => exact ⟨a, tv, .nil fun m => fu (.inr (hF _ m))⟩
  | @step a b _ k e hb _ ih =>
    by_cases ta : T a
    · exact ⟨a, ta, .nil fun m => fu (.inr (hF _ m))⟩
    · obtain ⟨v', tv', w⟩ := ih hb tv
      exact ⟨v', tv', .cons (fun m => fu (.inr (hF _ m)))
        ((mem_arcs (.inl a) (.inl b)).mpr ⟨e, fun k => fu (.inl k), fun k => hb (.inl k), ta⟩) w⟩

/-- Tokens left after removing the units listed in `S`. -/
theorem strip (g : Board V) (S : List (Node V)) : ∃ g' : Board V, (∀ w, g' w ≤ g w) ∧ mass G g ≤ mass G g' + S.length ∧
    ∀ w, 1 ≤ g' w → ∃ s, s < g w ∧ (Sum.inr (w, s) : Node V) ∉ S := by
  classical
  let bad : V → Nat := fun w => total (List.range (g w)) fun s => if (Sum.inr (w, s) : Node V) ∈ S then 1 else 0
  have each : ∀ w, bad w ≤ (S.filter fun x => decide (∃ s, x = Sum.inr (w, s))).length := fun w => by
    refine Nat.le_trans (total_le_total fun s _ => ?_) (count_le (f := fun s => (Sum.inr (w, s) : Node V))
      (fun a b e => (Prod.mk.inj (Sum.inr.inj e)).2) List.nodup_range (S.filter fun x => decide (∃ s, x = Sum.inr (w, s))))
    by_cases k : (Sum.inr (w, s) : Node V) ∈ S
    · rw [ite_eq_left k, ite_eq_left (List.mem_filter.mpr ⟨k, by simp⟩)]; exact Nat.le_refl _
    · rw [ite_eq_right k]; exact Nat.zero_le _
  have all : ∀ S : List (Node V), (total G.verts fun w => (S.filter fun x => decide (∃ s, x = Sum.inr (w, s))).length) ≤ S.length := by
    intro S
    induction S with
    | nil => exact Nat.le_of_eq (total_zero_of_all_zero fun _ _ => rfl)
    | cons x S ih =>
      have e : ∀ w, ((x :: S).filter fun x => decide (∃ s, x = Sum.inr (w, s))).length =
          (if ∃ s, x = Sum.inr (w, s) then 1 else 0) + (S.filter fun x => decide (∃ s, x = Sum.inr (w, s))).length := fun w => by
        rw [List.filter_cons]
        by_cases k : ∃ s, x = Sum.inr (w, s) <;> simp only [k, decide_true, decide_false, ite_true, ite_false, List.length_cons, Bool.false_eq_true] <;> omega
      rw [total_congr fun w _ => e w, total_add, List.length_cons]
      have one : (total G.verts fun w => if ∃ s, x = Sum.inr (w, s) then 1 else 0) ≤ 1 := by
        rcases x with v | ⟨w0, s0⟩
        · exact Nat.le_trans (Nat.le_of_eq (total_zero_of_all_zero fun w _ => ite_eq_right fun ⟨s, k⟩ => by cases k)) (Nat.zero_le _)
        · refine Nat.le_trans (total_le_total (g := fun w => if w = w0 then 1 else 0) fun w _ => ?_)
            (Nat.le_of_eq (total_ite_eq G.nodup (G.complete w0) 1))
          by_cases k : w = w0
          · rw [ite_eq_left k]; split <;> omega
          · rw [ite_eq_right fun ⟨s, e⟩ => k (Prod.mk.inj (Sum.inr.inj e)).1.symm]; exact Nat.zero_le _
      omega
  refine ⟨fun w => g w - bad w, fun w => Nat.sub_le _ _, ?_, fun w one => ?_⟩
  · have a : mass G g ≤ mass G (fun w => g w - bad w) + total G.verts bad := by
      unfold mass; rw [← total_add]; exact total_le_total fun w _ => by omega
    have b := total_le_total (xs := G.verts) fun w _ => each w
    have := all S; omega
  · apply Classical.byContradiction; intro no
    have : bad w = g w := by
      show total (List.range (g w)) _ = _
      rw [total_congr (g := fun _ => 1) fun s m => ite_eq_left (Classical.byContradiction fun k => no ⟨s, List.mem_range.mp m, k⟩),
        total_const, List.length_range, Nat.mul_one]
    have one : 1 ≤ g w - bad w := one
    omega

open Classical in
/-- **Simultaneous delivery.** -/
theorem deliver (c : Connected G) {i q : Nat} {H g : Board V} {X T : V → Prop} (occ : ∀ v, ¬ X v → 1 ≤ H v) (free : ∀ v, T v → ¬ X v)
    (link : ∀ (F : V → Prop) (g' : Board V), sites G F < q → (∀ w, g' w ≤ g w) → mass G g < mass G g' + q →
      ∃ w u v n, 1 ≤ g' w ∧ dst c w u ≤ i ∧ ¬ (X u ∨ F u) ∧ Go G (fun x => ¬ (X x ∨ F x)) u v n ∧ T v) :
    ∃ H' ℓ : Board V, CoversDist G (addBoard H (scale (2 ^ i) g)) (addBoard H' ℓ) ∧ mass G ℓ = q ∧
      (∀ v, ℓ v ≠ 0 → T v) ∧ ∀ v, T v → H' v = H v := by
  obtain ⟨Q⟩ := Cut.menger q (arcs G c i g X T) (fun a => ∃ w s, a = .inr (w, s) ∧ s < g w) (fun b => ∃ v, b = .inl v ∧ T v)
    ⟨[], fun v ⟨_, _, a, _⟩ ⟨_, b, _⟩ => by rw [a] at b; cases b⟩ (by
      intro S sep
      apply Nat.le_of_not_lt; intro lt
      obtain ⟨g', gl, gm, gs⟩ := strip (G := G) g S
      have sf : sites G (fun v => (Sum.inl v : Node V) ∈ S) < q :=
        Nat.lt_of_le_of_lt (Nat.le_trans (total_le_total fun v _ => by
          by_cases k : (Sum.inl v : Node V) ∈ S
          · rw [ite_eq_left k, ite_eq_left k]; exact Nat.le_refl _
          · rw [ite_eq_right k]; exact Nat.zero_le _) (count_le (f := fun v => (Sum.inl v : Node V)) (fun a b e => Sum.inl.inj e) G.nodup S)) lt
      obtain ⟨w, u, v, n, w1, wu, fu, path, tv⟩ := link _ g' sf gl (by omega)
      obtain ⟨s, sl, sn⟩ := gs w w1
      obtain ⟨v', tv', walk⟩ := site_walk (c := c) (i := i) (g := g) (S := S) (fun _ m => m) path fu tv
      exact sep _ _ ⟨w, s, rfl, sl⟩ ⟨v', rfl, tv'⟩ (.cons sn ((mem_arcs (.inr (w, s)) (.inl u)).mpr ⟨sl, wu, fun k => fu (.inl k)⟩) walk))
  -- the data of one route
  have data : ∀ e, e ∈ Q.ends → ∃ v w s, e = .inl v ∧ T v ∧ Q.start e = .inr (w, s) ∧ s < g w ∧
      CoversDist G (addBoard (fun x => if (Sum.inl x : Node V) ∈ Q.path e ∧ (Sum.inl x : Node V) ≠ e then 1 else 0) (single w (2 ^ i))) (single v 1) := by
    intro e m
    obtain ⟨⟨v, ev, tv⟩, ⟨w, s, es, sl⟩, nd, rt⟩ := Q.good e m
    refine ⟨v, w, s, ev, tv, es, sl, ?_⟩
    rw [es] at rt
    generalize Q.path e = p at rt nd
    subst ev
    cases rt with
    | @step _ b _ p e t =>
      have ar := (mem_arcs _ _).mp e
      rcases b with u | _
      rotate_left
      · exact ar.elim
      have ⟨_, np⟩ := List.nodup_cons.mp nd
      refine Odd.covers_trans (coversDist_add G (cle (B := fun x => if (Sum.inl x : Node V) ∈ p ∧ x ≠ v then 1 else 0) fun x => ?_)
        ((cle fun x => ?_ : CoversDist G (single w (2 ^ i)) (single w (1 * 2 ^ i)))|> fun z => Odd.covers_trans z (hop c ar.2.1 1))) (carry t np u v rfl rfl)
      · by_cases k : (Sum.inl x : Node V) ∈ p ∧ x ≠ v
        · rw [ite_eq_left k, ite_eq_left ⟨List.mem_cons_of_mem _ k.1, fun j => k.2 (Sum.inl.inj j)⟩]; exact Nat.le_refl _
        · rw [ite_eq_right k]; exact Nat.zero_le _
      · rw [Nat.one_mul]; exact Nat.le_refl _
  let need : List (Node V) → Board V := fun es x => total es fun e => if (Sum.inl x : Node V) ∈ Q.path e ∧ (Sum.inl x : Node V) ≠ e then 1 else 0
  let tok : List (Node V) → Board V := fun es w => total es fun e => if ∃ s, Q.start e = .inr (w, s) then 1 else 0
  let land : List (Node V) → Board V := fun es v => total es fun e => if e = .inl v then 1 else 0
  have play : ∀ es : List (Node V), (∀ e, e ∈ es → e ∈ Q.ends) → CoversDist G (addBoard (need es) (scale (2 ^ i) (tok es))) (land es) := by
    intro es
    induction es with
    | nil => exact fun _ => cle fun v => by show 0 ≤ _; exact Nat.zero_le _
    | cons e es ih =>
      intro sub
      obtain ⟨v, w, s, ev, _, est, _, cv⟩ := data e (sub e (by simp))
      have rest := ih fun f m => sub f (List.mem_cons_of_mem _ m)
      refine Odd.covers_trans (cle fun x => ?_) (Odd.covers_trans (coversDist_add G cv rest) (cle fun x => ?_))
      · show (if (Sum.inl x : Node V) ∈ Q.path e ∧ (Sum.inl x : Node V) ≠ e then 1 else 0) + (if x = w then 2 ^ i else 0) + (need es x + tok es x * 2 ^ i) ≤
          ((if (Sum.inl x : Node V) ∈ Q.path e ∧ (Sum.inl x : Node V) ≠ e then 1 else 0) + need es x) + ((if ∃ s, Q.start e = .inr (x, s) then 1 else 0) + tok es x) * 2 ^ i
        rw [Nat.add_mul]
        have : (if x = w then 2 ^ i else 0) ≤ (if ∃ s, Q.start e = .inr (x, s) then 1 else 0) * 2 ^ i := by
          by_cases k : x = w
          · subst k; rw [ite_eq_left rfl, ite_eq_left ⟨s, est⟩, Nat.one_mul]; exact Nat.le_refl _
          · rw [ite_eq_right k]; exact Nat.zero_le _
        omega
      · show (if e = .inl x then 1 else 0) + land es x ≤ (if x = v then 1 else 0) + land es x
        by_cases k : x = v
        · rw [ite_eq_left k]; split <;> omega
        · rw [ite_eq_right fun j : e = .inl x => k (Sum.inl.inj (j.symm.trans ev)), ite_eq_right k]; exact Nat.le_refl _
  have nsites : ∀ x, need Q.ends x ≤ 1 := by
    intro x
    show (total Q.ends fun e => if (Sum.inl x : Node V) ∈ Q.path e ∧ (Sum.inl x : Node V) ≠ e then 1 else 0) ≤ 1
    by_cases k : ∃ e, e ∈ Q.ends ∧ (Sum.inl x : Node V) ∈ Q.path e
    · obtain ⟨e, em, ep⟩ := k
      refine Nat.le_trans (total_le_total (g := fun f => if f = e then 1 else 0) fun f m => ?_) (Nat.le_of_eq (total_ite_eq Q.nodup em 1))
      by_cases j : (Sum.inl x : Node V) ∈ Q.path f ∧ (Sum.inl x : Node V) ≠ f
      · rw [ite_eq_left (Q.apart f e m em _ j.1 ep)]; split <;> omega
      · rw [ite_eq_right j]; exact Nat.zero_le _
    · exact Nat.le_trans (Nat.le_of_eq (total_zero_of_all_zero fun f m => ite_eq_right fun j => k ⟨f, m, j.1⟩)) (Nat.zero_le _)
  have nfree : ∀ x, need Q.ends x ≠ 0 → ¬ X x ∧ ¬ T x := by
    intro x n
    obtain ⟨e, em, ep, en⟩ : ∃ e, e ∈ Q.ends ∧ (Sum.inl x : Node V) ∈ Q.path e ∧ (Sum.inl x : Node V) ≠ e := by
      apply Classical.byContradiction; intro no
      exact n (total_zero_of_all_zero fun f m => ite_eq_right fun j => no ⟨f, m, j.1, j.2⟩)
    obtain ⟨y, ym⟩ := out (Q.good e em).2.2.2 ep en
    have ar := (mem_arcs _ _).mp ym
    rcases y with v | _
    · exact ⟨ar.2.1, ar.2.2.2⟩
    · exact ar.elim
  have tg : ∀ w, tok Q.ends w ≤ g w := by
    intro w
    show (total Q.ends fun e => if ∃ s, Q.start e = .inr (w, s) then 1 else 0) ≤ g w
    rw [count_eq (fun e => ∃ s, Q.start e = .inr (w, s)), ← List.length_map (f := Q.start)]
    have : g w = ((List.range (g w)).map fun s => (Sum.inr (w, s) : Node V)).length := by rw [List.length_map, List.length_range]
    rw [this]
    refine Cut.length_le ?_ fun v m => ?_
    · have nd : (Q.ends.filter fun e => decide (∃ s, Q.start e = .inr (w, s))).Nodup := Q.nodup.sublist List.filter_sublist
      have inn : ∀ e, e ∈ Q.ends.filter (fun e => decide (∃ s, Q.start e = .inr (w, s))) → e ∈ Q.ends := fun e m => (List.mem_filter.mp m).1
      generalize Q.ends.filter (fun e => decide (∃ s, Q.start e = .inr (w, s))) = es at nd inn
      induction es with
      | nil => simp
      | cons e es ih =>
        have ⟨a, b⟩ := List.nodup_cons.mp nd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun m => ?_, ih b fun f k => inn f (List.mem_cons_of_mem _ k)⟩
        obtain ⟨f, fm, fe⟩ := List.mem_map.mp m
        have f1 := inn f (List.mem_cons_of_mem _ fm)
        have e1 := inn e (by simp)
        exact a (Q.apart f e f1 e1 _ (fe ▸ (Q.good f f1).2.2.2.head) (Q.good e e1).2.2.2.head ▸ fm)
    · obtain ⟨e, em, ev⟩ := List.mem_map.mp m
      have ⟨e1, e2⟩ := List.mem_filter.mp em
      obtain ⟨s, es⟩ : ∃ s, Q.start e = .inr (w, s) := by simpa using e2
      obtain ⟨_, ⟨w', s', es', sl⟩, _⟩ := Q.good e e1
      rw [es] at es'
      have := Prod.mk.inj (Sum.inr.inj es')
      refine List.mem_map.mpr ⟨s, List.mem_range.mpr ?_, by rw [← ev, es]⟩
      rw [this.1, this.2]; exact sl
  refine ⟨fun x => H x - need Q.ends x, land Q.ends, ?_, ?_, ?_, ?_⟩
  · refine Odd.covers_trans (cle (B := addBoard (fun x => H x - need Q.ends x) (addBoard (need Q.ends) (scale (2 ^ i) (tok Q.ends)))) fun x => ?_)
      (coversDist_add G (cle fun _ => Nat.le_refl _) (play Q.ends fun _ m => m))
    show H x - need Q.ends x + (need Q.ends x + tok Q.ends x * 2 ^ i) ≤ H x + g x * 2 ^ i
    have a := Nat.mul_le_mul_right (2 ^ i) (tg x)
    have b : need Q.ends x ≤ H x := by
      by_cases k : need Q.ends x = 0
      · omega
      · have := occ x (nfree x k).1; have := nsites x; omega
    omega
  · show (total G.verts fun v => total Q.ends fun e => if e = .inl v then 1 else 0) = q
    rw [swap (fun (v : V) (e : Node V) => if e = .inl v then 1 else 0), total_congr (g := fun _ => 1) fun e m => ?_, total_const, Nat.mul_one, Q.size]
    obtain ⟨v, _, _, ev, _⟩ := data e m
    refine Eq.trans (total_congr fun x _ => ?_) (total_ite_eq G.nodup (G.complete v) 1)
    by_cases k : x = v
    · rw [ite_eq_left k, ite_eq_left (by rw [ev, k])]
    · rw [ite_eq_right k, ite_eq_right fun j : e = .inl x => k (Sum.inl.inj (j.symm.trans ev))]
  · intro v n
    apply Classical.byContradiction; intro nt
    refine n (total_zero_of_all_zero fun e m => ite_eq_right fun j => ?_)
    obtain ⟨v', _, _, ev, tv, _⟩ := data e m
    exact nt (Sum.inl.inj (j.symm.trans ev) ▸ tv)
  · intro v tv
    have : need Q.ends v = 0 := Classical.byContradiction fun k => (nfree v k).2 tv
    show H v - need Q.ends v = H v
    omega
end Flow
#print axioms Flow.deliver
