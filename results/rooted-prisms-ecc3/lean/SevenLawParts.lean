import SevenLawSeal

/-! # Components of the settled network -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

namespace TokenFrame
variable (F : TokenFrame G r) (C : Board V)

/-- A union of components of `G - r` cut at the reserved sites, with their reserved sites. -/
structure Closed (Q : V → Prop) : Prop where
  root : ¬ Q r
  pair : ∀ y, F.Big C y → (Q y ↔ Q (F.z y))
  step : ∀ u w, Q u → ¬ F.Res C u → G.adj u w → w ≠ r → ¬ F.Res C w → Q w

variable {F C}
theorem outer_not_res {v : V} (h : Outer G r v) : ¬ F.Res C v := fun k => h.2.1 (F.res_adj C k)
theorem mid_not_res {v : V} (h : Mid G r v) : ¬ F.Res C v := fun k => h.2.1 (F.res_adj C k)

theorem Closed.back {Q : V → Prop} (h : F.Closed C Q) {u w : V} (q : Q w) (nw : ¬ F.Res C w)
    (e : G.adj u w) (ur : u ≠ r) (nu : ¬ F.Res C u) : Q u := h.step w u q nw (G.symm e) ur nu

theorem Closed.target {Q : V → Prop} (h : F.Closed C Q) {x : V} (o : Outer G r x) :
    Q x ↔ Q (F.a x) := by
  obtain ⟨e,m⟩ := F.outer x o
  exact ⟨fun q => h.step x _ q (outer_not_res o) e m.1 (mid_not_res m),
    fun q => h.back q (mid_not_res m) e o.1 (outer_not_res o)⟩

theorem Closed.union {Q N : V → Prop} (h : F.Closed C Q) (k : F.Closed C N) :
    F.Closed C (fun v => Q v ∨ N v) :=
  ⟨fun x => x.elim h.root k.root,fun y b => or_congr (h.pair y b) (k.pair y b),
    fun u w q a e c d => q.imp (fun q => h.step u w q a e c d) fun q => k.step u w q a e c d⟩

/-- The nonroot sites of `R` outside `Q`. -/
theorem Closed.diff {R Q : V → Prop} (hR : F.Closed C R) (h : F.Closed C Q) :
    F.Closed C (fun v => R v ∧ ¬ Q v) :=
  ⟨fun x => hR.root x.1,fun y b => and_congr (hR.pair y b) (not_congr (h.pair y b)),
    fun u w q a e c d => ⟨hR.step u w q.1 a e c d,fun qw => q.2 (h.back qw d e (fun x => hR.root (x ▸ q.1)) a)⟩⟩

theorem closed_all : F.Closed C (fun v => v ≠ r) :=
  ⟨fun h => h rfl,fun y b => ⟨fun _ e => G.irrefl _ (e ▸ (F.mid y b.1).2),fun _ => b.1.1⟩,
    fun _ _ _ _ _ c _ => c⟩

theorem closed_empty : F.Closed C (fun _ => False) := ⟨id,fun _ _ => Iff.rfl,fun _ _ h => h.elim⟩

open Classical in
/-- **Settling** happens inside every closed set. -/
theorem settle {Q : V → Prop} (h : F.Closed C Q) : Reach G (cut C Q) (cut (F.rest C) Q) := by
  let part : List V → Board V := fun l v => if Q v then
    (if Outer G r v then (if v ∈ l then C v % 2 else C v) else if Mid G r v then
      C v + total l (fun x => if Outer G r x ∧ F.a x = v then C x / 2 else 0) else C v) else 0
  have go : ∀ l : List V, l.Nodup → Reach G (cut C Q) (part l) := by
    intro l
    induction l with
    | nil =>
      intro _
      have : part [] = cut C Q := by
        funext v; simp only [part,cut,total]; split <;> simp
      rw [this]; exact .refl _
    | cons x l ih =>
      intro nd
      obtain ⟨nx,nl⟩ := List.nodup_cons.1 nd
      by_cases hx : Outer G r x ∧ Q x
      · obtain ⟨ox,qx⟩ := hx
        obtain ⟨e,m⟩ := F.outer x ox
        have px : part l x = C x := by simp only [part,if_pos qx,if_pos ox,if_neg nx]
        have q := haul e (C x / 2) (part l) (by rw [px]; omega)
        have eq : (fun w => if w = x then part l x - 2 * (C x / 2) else
            if w = F.a x then part l (F.a x) + C x / 2 else part l w) = part (x :: l) := by
          funext v
          by_cases vx : v = x
          · subst vx
            simp only [if_pos,px]
            simp only [part,if_pos qx,if_pos ox,if_pos (List.mem_cons_self ..)]
            omega
          · by_cases va : v = F.a x
            · subst va
              have qa := (h.target ox).1 qx
              simp only [if_neg vx,if_pos]
              simp only [part,if_pos qa,if_neg (not_outer_of_mid m),if_pos m,total]
              simp only [and_true,if_pos ox]
              omega
            · simp only [if_neg vx,if_neg va]
              have mem : (v ∈ x :: l) ↔ v ∈ l := by simp [vx]
              have no : ¬ (Outer G r x ∧ F.a x = v) := fun k => va k.2.symm
              simp only [part,mem,total,if_neg no,Nat.zero_add]
        rw [eq] at q
        exact reach_trans (ih nl) q
      · have eq : part (x :: l) = part l := by
          funext v
          by_cases qv : Q v
          · have mem : Outer G r v → ((v ∈ x :: l) ↔ v ∈ l) := by
              intro o
              have : v ≠ x := fun e => hx ⟨e ▸ o,e ▸ qv⟩
              simp [this]
            have no : ¬ (Outer G r x ∧ F.a x = v) := by
              intro k
              exact hx ⟨k.1,(h.target k.1).2 (k.2.symm ▸ qv)⟩
            by_cases o : Outer G r v
            · simp only [part,if_pos o,mem o]
            · simp only [part,if_neg o,total,if_neg no,Nat.zero_add]
          · simp only [part,if_neg qv]
        rw [eq]; exact ih nl
  have last : part G.verts = cut (F.rest C) Q := by
    funext v
    simp only [part,cut,rest,got,G.complete v,if_true]
  rw [← last]; exact go _ G.nodup

/-- **Exit.** A closed set that is not sealed wins or reaches a reserved site of another part. -/
theorem exit {N : V → Prop} (h : F.Closed C N) (no : ¬ Sealed G C N) :
    Solves G (cut C N) r ∨ ∃ y, F.Big C y ∧ ¬ N y ∧ Delivers G (cut C N) (F.z y) 1 := by
  apply Classical.byContradiction
  intro bad
  apply no
  intro E w
  induction w with
  | refl => exact fun v hv => cut_off hv
  | tail w st ih =>
    obtain ⟨u,v,a,two,h1,h2,h3⟩ := st
    have hu : N u := Classical.byContradiction fun k => by have := ih u k; omega
    have hv : N v := by
      apply Classical.byContradiction
      intro nv
      by_cases vr : v = r
      · exact bad (Or.inl ⟨_,.tail w ⟨u,v,a,two,h1,h2,h3⟩,by rw [← vr]; omega⟩)
      · by_cases ru : F.Res C u
        · exact bad (Or.inl (near_two (F.res_adj C ru) ⟨_,w,two⟩))
        · by_cases rv : F.Res C v
          · obtain ⟨y,b,e⟩ := rv
            exact bad (Or.inr ⟨y,b,fun k => nv (e ▸ (h.pair y b).1 k),_,
              .tail w ⟨u,v,a,two,h1,h2,h3⟩,by rw [e]; omega⟩)
          · exact nv (h.step u v hu ru a vr rv)
    intro x hx
    have xu : x ≠ u := fun e => hx (e ▸ hu)
    have xv : x ≠ v := fun e => hx (e ▸ hv)
    rw [h3 x xu xv]; exact ih x hx

theorem delivers_mono {A B : Board V} {v : V} {k : Nat} (le : leBoard A B) (h : Delivers G A v k) :
    Delivers G B v k := by
  have e : addBoard A (fun x => B x - A x) = B := by
    funext x; have := le x; simp only [addBoard]; omega
  have := delivers_plus h (show Delivers G (fun x => B x - A x) v 0 from ⟨_,.refl _,Nat.zero_le _⟩)
  rw [e] at this; exact this

theorem delivers_after {A B : Board V} {v : V} {k : Nat} (w : Reach G A B) (h : Delivers G B v k) :
    Delivers G A v k := by obtain ⟨E,p,q⟩ := h; exact ⟨E,reach_trans w p,q⟩

/-- A site with two settled pebbles puts one on its reserved neighbour. -/
theorem token {Q : V → Prop} (h : F.Closed C Q) {y : V} (b : F.Big C y) (q : Q y) :
    Delivers G (cut C Q) (F.z y) 1 := by
  refine delivers_after (settle h) (move_one (k := 1) (F.mid y b.1).1 ?_)
  exact ⟨_,.refl _,by rw [cut_on q]; exact b.2⟩

/-- Two pebbles arriving on a neighbour of the root from separate boards win. -/
theorem join {A B : Board V} {w : V} (n : G.adj w r) (a : Delivers G A w 1) (b : Delivers G B w 1) :
    Solves G (addBoard A B) r := near_two n (delivers_plus a b)
end TokenFrame
end Seven
#print axioms Seven.TokenFrame.exit
