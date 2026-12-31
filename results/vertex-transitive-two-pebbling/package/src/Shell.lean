import Flow
import NineOut
/- **Free pairs.** A pair of pebbles walks along occupied sites without loss, one site per pair.
Only empty neighbours of the root cost anything: two pairs must meet there. Menger's theorem counts the disjoint walks. -/
open GraphPebbling GraphPebbling.Core GraphPebbling.PaperF GraphPebbling.PaperD
open Prepub Prepub.EccTwo Seven Spare Chain Sym Carry Orbit Law Grow Pile
namespace Shell
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {B : Board V}

/-- Sites, and numbered places on a site: the pairs of a pile, or the two places on an empty neighbour of the root. -/
abbrev Node (V : Type) := V ⊕ (V × Nat)
def site : Node V → V
  | .inl v => v
  | .inr (w, _) => w

def Arc (G : Graph V) (r : V) (B : Board V) : Node V → Node V → Prop
  | .inr (w, s), .inl u => s < B w / 2 ∧ G.adj w u ∧ B u % 2 = 1
  | .inr (w, s), .inr (u, j) => s < B w / 2 ∧ G.adj w u ∧ G.adj u r ∧ B u = 0 ∧ j < 2
  | .inl u, .inl v => G.adj u v ∧ B u % 2 = 1 ∧ ¬ G.adj u r ∧ B v % 2 = 1
  | .inl u, .inr (v, j) => G.adj u v ∧ B u % 2 = 1 ∧ ¬ G.adj u r ∧ G.adj v r ∧ B v = 0 ∧ j < 2
def Tok (B : Board V) : Node V → Prop
  | .inr (w, s) => s < B w / 2
  | .inl _ => False
def End (G : Graph V) (r : V) (B : Board V) : Node V → Prop
  | .inl g => G.adj g r ∧ B g % 2 = 1
  | .inr (g, j) => G.adj g r ∧ B g = 0 ∧ j < 2

open Classical in
noncomputable def arcs (G : Graph V) (r : V) (B : Board V) : List (Node V × Node V) :=
  let A : List (Node V) := G.verts.map .inl ++ G.verts.flatMap fun w => (List.range (B w + 2)).map fun s => .inr (w, s)
  (A.flatMap fun a => A.map fun b => (a, b)).filter fun e => decide (Arc G r B e.1 e.2)

theorem mem_arcs (a b : Node V) : (a, b) ∈ arcs G r B ↔ Arc G r B a b := by
  classical
  unfold arcs
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have l : ∀ u : V, (Sum.inl u : Node V) ∈ G.verts.map Sum.inl ++ G.verts.flatMap fun w => (List.range (B w + 2)).map fun s => Sum.inr (w, s) :=
    fun u => List.mem_append_left _ (List.mem_map_of_mem (G.complete u))
  have t : ∀ (w : V) (s : Nat), s < B w + 2 → (Sum.inr (w, s) : Node V) ∈ G.verts.map Sum.inl ++ G.verts.flatMap fun w => (List.range (B w + 2)).map fun s => Sum.inr (w, s) :=
    fun w s h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, G.complete w, List.mem_map.mpr ⟨s, List.mem_range.mpr h, rfl⟩⟩)
  refine List.mem_flatMap.mpr ⟨a, ?_, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
  · rcases a with u | ⟨w, s⟩
    · exact l u
    · rcases b with v | ⟨v, j⟩
      · exact t w s (by have := h.1; omega)
      · exact t w s (by have := h.1; omega)
  · rcases b with v | ⟨v, j⟩
    · exact l v
    · rcases a with u | ⟨w, s⟩
      · exact t v j (by have := h.2.2.2.2.2; omega)
      · exact t v j (by have := h.2.2.2.2; omega)

theorem dead {v : V} {j : Nat} {b : Node V} (z : B v = 0) : (.inr (v, j), b) ∉ arcs G r B := fun h => by
  have a := (mem_arcs _ _).mp h
  rcases b with q | ⟨q, k⟩
  · have := a.1; omega
  · have := a.1; omega

open Classical in
/-- What a walk uses up: one pebble from every site before its end. -/
noncomputable def need (p : List (Node V)) (b : Node V) : Board V := fun x => if (Sum.inl x : Node V) ∈ p ∧ (Sum.inl x : Node V) ≠ b then 1 else 0

theorem carry {a b : Node V} {p : List (Node V)} (h : Cut.Route (arcs G r B) a b p) (nd : p.Nodup) :
    ∀ u, a = .inl u → CoversDist G (addBoard (need p b) (single u 1)) (single (site b) 1) := by
  classical
  induction h with
  | one a => intro u e; subst e; exact cle fun x => by show single u 1 x ≤ need _ _ x + single u 1 x; omega
  | @step a b c p e t ih =>
    intro u ha
    subst ha
    have ar := (mem_arcs _ _).mp e
    have ⟨na, np⟩ := List.nodup_cons.mp nd
    have uc : (Sum.inl u : Node V) ≠ c := fun k => na (k ▸ t.last)
    have ub : G.adj u (site b) := by
      rcases b with v | ⟨v, j⟩
      · exact ar.1
      · exact ar.1
    have uu : u ≠ site b := fun k => G.irrefl u (by rwa [← k] at ub)
    have go : CoversDist G (addBoard (need (.inl u :: p) c) (single u 1)) (addBoard (need p c) (single (site b) 1)) := by
      refine ⟨_, reach_step (Cut.mv_step ub ?_), fun x => ?_⟩
      · simp [addBoard, single, need, uc]
      · simp only [addBoard, single, Cut.mv, need]
        by_cases i : x = u
        · subst i; simp [uu, na]
        · by_cases j : x = site b
          · subst j; simp [i]
          · simp [i, j]
    refine Odd.covers_trans go ?_
    rcases b with v | ⟨v, j⟩
    · exact ih np v rfl
    · cases t with
      | one => exact cle fun x => by unfold addBoard; omega
      | step e' _ => exact (dead ar.2.2.2.2.1 e').elim

/-- Pairs on neighbours of the root enter the root. -/
theorem gather : ∀ (m : Nat) (L : Board V), m ≤ (total G.verts fun v => open Classical in if G.adj v r then L v / 2 else 0) →
    ∃ E, Reach G L E ∧ L r + m ≤ E r := by
  classical
  intro m
  induction m with
  | zero => exact fun L _ => ⟨L, .refl _, Nat.le_refl _⟩
  | succ m ih =>
    intro L h
    have ex : ∃ v, G.adj v r ∧ 2 ≤ L v := Classical.byContradiction fun no => by
      have : (total G.verts fun v => if G.adj v r then L v / 2 else 0) = 0 := total_zero_of_all_zero fun v _ => by
        by_cases a : G.adj v r
        · rw [ite_eq_left a]
          have : ¬ 2 ≤ L v := fun k => no ⟨v, a, k⟩
          omega
        · exact ite_eq_right a
      omega
    obtain ⟨v, a, two⟩ := ex
    have vr : v ≠ r := fun k => G.irrefl r (by rwa [k] at a)
    obtain ⟨C, s, c1, c2, c3⟩ := EccTwo.push a two
    obtain ⟨E, re, le⟩ := ih C (by
      have p : ∀ w, (if G.adj w r then L w / 2 else 0) ≤ (if G.adj w r then C w / 2 else 0) + (if w = v then 1 else 0) := fun w => by
        by_cases i : w = v
        · subst i; rw [ite_eq_left a, ite_eq_left a, ite_eq_left rfl]; omega
        · by_cases j : w = r
          · subst j; rw [ite_eq_right (G.irrefl _)]; exact Nat.zero_le _
          · rw [c3 w i j]; omega
      have q := total_le_total (xs := G.verts) fun w _ => p w
      rw [total_add, total_ite_eq G.nodup (G.complete v) 1] at q
      omega)
    exact ⟨E, reach_head s re, by omega⟩

open Classical in
/-- Empty neighbours of the root. -/
noncomputable def holes (G : Graph V) (r : V) (B : Board V) : Nat := sites G fun v => G.adj v r ∧ B v = 0

/-- **Free pairs win.** If no set of fewer than `holes + m` places cuts all pairs off from the root, then `m` pebbles reach the root. -/
theorem flow {m : Nat} (low : ∀ v, G.adj v r → B v ≤ 1)
    (link : ∀ S, Cut.Sep (arcs G r B) (Tok B) (End G r B) S → holes G r B + m ≤ S.length) : Delivers G B r m := by
  classical
  obtain ⟨Q⟩ := Cut.menger (holes G r B + m) (arcs G r B) (Tok B) (End G r B)
    ⟨[], fun v a t => by
      rcases v with v | ⟨v, j⟩
      · exact a.elim
      · have a1 : j < B v / 2 := a
        have := t.2.1; omega⟩ link
  have data : ∀ e, e ∈ Q.ends → ∃ w s, End G r B e ∧ Q.start e = .inr (w, s) ∧ s < B w / 2 ∧
      CoversDist G (addBoard (need (Q.path e) e) (single w 2)) (single (site e) 1) := by
    intro e m
    obtain ⟨te, ts, nd, rt⟩ := Q.good e m
    rcases hs : Q.start e with v | ⟨w, s⟩
    · rw [hs] at ts; exact ts.elim
    rw [hs] at ts rt
    have ts' : s < B w / 2 := ts
    refine ⟨w, s, te, rfl, ts', ?_⟩
    generalize Q.path e = p at rt nd
    cases rt with
    | one => have t2 : B w = 0 := te.2.1; omega
    | @step _ b _ p e' t =>
      have ar := (mem_arcs _ _).mp e'
      have ⟨_, np⟩ := List.nodup_cons.mp nd
      have wb : G.adj w (site b) := by
        rcases b with v | ⟨v, j⟩
        · exact ar.2.1
        · exact ar.2.1
      have ww : w ≠ site b := fun k => G.irrefl w (by rwa [← k] at wb)
      have go : CoversDist G (addBoard (need (.inr (w, s) :: p) e) (single w 2)) (addBoard (need p e) (single (site b) 1)) := by
        refine ⟨_, reach_step (Cut.mv_step wb ?_), fun x => ?_⟩
        · simp [addBoard, single]
        · simp only [addBoard, single, Cut.mv, need]
          by_cases i : x = w
          · subst i; simp [ww]
          · by_cases j : x = site b
            · subst j; simp [i]
            · simp [i, j]
      refine Odd.covers_trans go ?_
      rcases b with v | ⟨v, j⟩
      · exact carry t np v rfl
      · cases t with
        | one => exact cle fun x => by unfold addBoard; omega
        | step e2 _ => exact (dead ar.2.2.2.1 e2).elim
  let nd : List (Node V) → Board V := fun es x => total es fun e => need (Q.path e) e x
  let tok : List (Node V) → Board V := fun es w => total es fun e => if ∃ s, Q.start e = .inr (w, s) then 1 else 0
  let land : List (Node V) → Board V := fun es v => total es fun e => if site e = v then 1 else 0
  have play : ∀ es : List (Node V), (∀ e, e ∈ es → e ∈ Q.ends) → CoversDist G (addBoard (nd es) (Pile.scale 2 (tok es))) (land es) := by
    intro es
    induction es with
    | nil => exact fun _ => cle fun v => by show 0 ≤ _; exact Nat.zero_le _
    | cons e es ih =>
      intro sub
      obtain ⟨w, s, _, est, _, cv⟩ := data e (sub e (by simp))
      have rest := ih fun f m => sub f (List.mem_cons_of_mem _ m)
      refine Odd.covers_trans (cle fun x => ?_) (Odd.covers_trans (coversDist_add G cv rest) (cle fun x => ?_))
      · show need (Q.path e) e x + (if x = w then 2 else 0) + (nd es x + tok es x * 2) ≤
          (need (Q.path e) e x + nd es x) + ((if ∃ s, Q.start e = .inr (x, s) then 1 else 0) + tok es x) * 2
        have : (if x = w then 2 else 0) ≤ (if ∃ s, Q.start e = .inr (x, s) then 1 else 0) * 2 := by
          by_cases k : x = w
          · subst k; rw [ite_eq_left rfl, ite_eq_left ⟨s, est⟩]; exact Nat.le_refl _
          · rw [ite_eq_right k]; exact Nat.zero_le _
        omega
      · show (if site e = x then 1 else 0) + land es x ≤ (if x = site e then 1 else 0) + land es x
        by_cases k : x = site e
        · rw [ite_eq_left k]; split <;> omega
        · rw [ite_eq_right fun j => k j.symm, ite_eq_right k]; exact Nat.le_refl _
  have nsites : ∀ x, nd Q.ends x ≤ 1 := by
    intro x
    by_cases k : ∃ e, e ∈ Q.ends ∧ (Sum.inl x : Node V) ∈ Q.path e
    · obtain ⟨e, em, ep⟩ := k
      refine Nat.le_trans (total_le_total (g := fun f => if f = e then 1 else 0) fun f m => ?_) (Nat.le_of_eq (total_ite_eq Q.nodup em 1))
      show (if (Sum.inl x : Node V) ∈ Q.path f ∧ (Sum.inl x : Node V) ≠ f then 1 else 0) ≤ _
      by_cases j : (Sum.inl x : Node V) ∈ Q.path f ∧ (Sum.inl x : Node V) ≠ f
      · rw [ite_eq_left (Q.apart f e m em _ j.1 ep)]; split <;> omega
      · rw [ite_eq_right j]; exact Nat.zero_le _
    · exact Nat.le_trans (Nat.le_of_eq (total_zero_of_all_zero fun f m => ite_eq_right fun j => k ⟨f, m, j.1⟩)) (Nat.zero_le _)
  have nfree : ∀ x, nd Q.ends x ≠ 0 → B x % 2 = 1 ∧ ¬ G.adj x r := by
    intro x n
    obtain ⟨e, em, ep, en⟩ : ∃ e, e ∈ Q.ends ∧ (Sum.inl x : Node V) ∈ Q.path e ∧ (Sum.inl x : Node V) ≠ e := by
      apply Classical.byContradiction; intro no
      exact n (total_zero_of_all_zero fun f m => ite_eq_right fun j => no ⟨f, m, j.1, j.2⟩)
    obtain ⟨y, ym⟩ := Flow.out (Q.good e em).2.2.2 ep en
    have ar := (mem_arcs _ _).mp ym
    rcases y with v | ⟨v, j⟩
    · exact ⟨ar.2.1, ar.2.2.1⟩
    · exact ⟨ar.2.1, ar.2.2.1⟩
  have tg : ∀ w, tok Q.ends w ≤ B w / 2 := by
    intro w
    show (total Q.ends fun e => if ∃ s, Q.start e = .inr (w, s) then 1 else 0) ≤ B w / 2
    rw [Flow.count_eq (fun e => ∃ s, Q.start e = .inr (w, s)), ← List.length_map (f := Q.start)]
    have : B w / 2 = ((List.range (B w / 2)).map fun s => (Sum.inr (w, s) : Node V)).length := by rw [List.length_map, List.length_range]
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
      obtain ⟨w', s', _, es', sl, _⟩ := data e e1
      rw [es] at es'
      have := Prod.mk.inj (Sum.inr.inj es')
      refine List.mem_map.mpr ⟨s, List.mem_range.mpr ?_, by rw [← ev, es]⟩
      rw [this.1, this.2]; exact sl
  let L : Board V := addBoard (fun x => B x - nd Q.ends x - tok Q.ends x * 2) (land Q.ends)
  have cov : CoversDist G B L := by
    refine Odd.covers_trans (cle (B := addBoard (fun x => B x - nd Q.ends x - tok Q.ends x * 2) (addBoard (nd Q.ends) (Pile.scale 2 (tok Q.ends)))) fun x => ?_)
      (coversDist_add G (cle fun _ => Nat.le_refl _) (play Q.ends fun _ m => m))
    show B x - nd Q.ends x - tok Q.ends x * 2 + (nd Q.ends x + tok Q.ends x * 2) ≤ B x
    have a := tg x
    have b := nsites x
    by_cases k : nd Q.ends x = 0
    · omega
    · have := (nfree x k).1; omega
  have landsum : (total G.verts fun v => land Q.ends v) = holes G r B + m := by
    show (total G.verts fun v => total Q.ends fun e => if site e = v then 1 else 0) = _
    rw [Sym.swap (fun (v : V) (e : Node V) => if site e = v then 1 else 0), total_congr (g := fun _ => 1) fun e m => ?_, total_const, Nat.mul_one, Q.size]
    refine Eq.trans (total_congr fun x _ => ?_) (total_ite_eq G.nodup (G.complete (site e)) 1)
    by_cases k : x = site e
    · rw [ite_eq_left k, ite_eq_left k.symm]
    · rw [ite_eq_right k, ite_eq_right fun j => k j.symm]
  have cap : ∀ (g : V) (l : List (Node V)), (∀ e, e ∈ Q.ends → site e = g → e ∈ l) → land Q.ends g ≤ l.length := by
    intro g l h
    show (total Q.ends fun e => if site e = g then 1 else 0) ≤ _
    rw [Flow.count_eq (fun e => site e = g)]
    exact Cut.length_le (Q.nodup.sublist List.filter_sublist) fun e m => by
      have ⟨a, b⟩ := List.mem_filter.mp m
      exact h e a (by simpa using b)
  have each : ∀ g, land Q.ends g ≤ (if G.adj g r then L g / 2 else 0) + (if G.adj g r ∧ B g = 0 then 1 else 0) := by
    intro g
    by_cases a : G.adj g r
    · have b1 := low g a
      have n0 : nd Q.ends g = 0 := Classical.byContradiction fun k => (nfree g k).2 a
      have t0 : tok Q.ends g = 0 := by have := tg g; omega
      have lg : L g = B g + land Q.ends g := by
        show B g - nd Q.ends g - tok Q.ends g * 2 + land Q.ends g = _
        rw [n0, t0]; omega
      rw [ite_eq_left a, lg]
      by_cases z : B g = 0
      · rw [ite_eq_left ⟨a, z⟩]
        have := cap g [.inr (g, 0), .inr (g, 1)] fun e em es => by
          have te := (Q.good e em).1
          rcases e with v | ⟨v, j⟩
          · have es' : v = g := es
            subst es'; have := te.2; omega
          · have es' : v = g := es
            subst es'
            have j2 : j < 2 := te.2.2
            rcases (show j = 0 ∨ j = 1 by omega) with k | k <;> subst k <;> simp
        simp only [List.length_cons, List.length_nil] at this
        omega
      · have := cap g [.inl g] fun e em es => by
          have te := (Q.good e em).1
          rcases e with v | ⟨v, j⟩
          · have es' : v = g := es
            subst es'; simp
          · have es' : v = g := es
            subst es'; exact (z te.2.1).elim
        simp only [List.length_cons, List.length_nil] at this
        omega
    · refine Nat.le_trans (Nat.le_of_eq (total_zero_of_all_zero fun e em => ite_eq_right fun k => ?_)) (Nat.zero_le _)
      have te := (Q.good e em).1
      rcases e with v | ⟨v, j⟩
      · have k' : v = g := k
        exact a (k' ▸ te.1)
      · have k' : v = g := k
        exact a (k' ▸ te.1)
  have sum := total_le_total (xs := G.verts) fun g _ => each g
  rw [total_add, landsum] at sum
  have hh : (total G.verts fun g => if G.adj g r ∧ B g = 0 then 1 else 0) = holes G r B := by
    unfold holes sites; exact total_congr fun g _ => by congr
  rw [hh] at sum
  have rich : m ≤ total G.verts fun v => if G.adj v r then L v / 2 else 0 := by omega
  obtain ⟨E, re, le⟩ := gather (G := G) (r := r) m L (Nat.le_trans rich (Nat.le_of_eq (total_congr fun v _ => by congr)))
  obtain ⟨F, rf, lf⟩ := Odd.covers_trans cov ⟨E, re, fun _ => Nat.le_refl _⟩
  exact ⟨F, rf, by have := lf r; omega⟩
end Shell
#print axioms Shell.flow
