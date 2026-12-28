import SevenSaturate

/-! # Flow tools for losses one pebble short of the price

`L = A + floor(B/2)` misses the price by one, so `L` plus one pebble anywhere has a winning flow.
Changing a few arcs of that flow, some of them to the donor layer, gives a prism win unless the
flow is very restricted. Everything here holds for all finite graphs. -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- `k` arcs from `u` to `w`. -/
def arc (u w : V) (k : Nat) : Arcs V := fun a b => if a = u ∧ b = w then k else 0

theorem out_arc (u w : V) (k : Nat) (v : V) :
    outOf G (arc u w k) v = if v = u then k else 0 := by
  unfold outOf arc
  by_cases e : v = u
  · subst e; simp only [true_and,ite_true]
    exact total_ite_eq G.nodup (G.complete w) k
  · simp only [e,false_and,ite_false]
    exact total_zero_of_all_zero (fun _ _ => rfl)

theorem into_arc (u w : V) (k : Nat) (v : V) :
    into G (arc u w k) v = if v = w then k else 0 := by
  unfold into arc
  by_cases e : v = w
  · subst e; simp only [and_true,ite_true]
    exact total_ite_eq G.nodup (G.complete u) k
  · simp only [e,and_false,ite_false]
    exact total_zero_of_all_zero (fun _ _ => rfl)

theorem arc_pos {u w : V} {k : Nat} {a b : V} (h : 0 < arc u w k a b) : a = u ∧ b = w := by
  unfold arc at h
  by_cases e : a = u ∧ b = w
  · exact e
  · rw [if_neg e] at h; omega

/-- `m` without `l`. -/
def minus (m l : Arcs V) : Arcs V := fun a b => m a b - l a b

theorem minus_add {m l : Arcs V} (le : ∀ a b, l a b ≤ m a b) : addArcs (minus m l) l = m := by
  funext a b; have := le a b; unfold addArcs minus; omega

theorem out_minus {m l : Arcs V} (le : ∀ a b, l a b ≤ m a b) (v : V) :
    outOf G (minus m l) v + outOf G l v = outOf G m v := by
  rw [← outOf_addArcs,minus_add le]

theorem into_minus {m l : Arcs V} (le : ∀ a b, l a b ≤ m a b) (v : V) :
    into G (minus m l) v + into G l v = into G m v := by
  rw [← into_addArcs,minus_add le]

theorem arc_le {m : Arcs V} {u w : V} {k : Nat} (h : k ≤ m u w) :
    ∀ a b, arc u w k a b ≤ m a b := by
  intro a b; unfold arc
  by_cases e : a = u ∧ b = w
  · rw [if_pos e,e.1,e.2]; exact h
  · rw [if_neg e]; omega

theorem no_out {m : Arcs V} {v : V} (h : ∀ b, m v b = 0) : outOf G m v = 0 :=
  total_zero_of_all_zero (fun b _ => h b)

/-- A unit path of arcs from `a` to `b`. -/
structure Lane2 (G : Graph V) (S : V → Prop) (a b : V) (l : Arcs V) : Prop where
  adj : ∀ u w, 0 < l u w → G.adj u w
  bal : ∀ v, outOf G l v + (if v = b then 1 else 0) = into G l v + (if v = a then 1 else 0)
  one : ∀ v, outOf G l v ≤ 1
  start : into G l a = 0
  stop : outOf G l b = 0
  on : ∀ v, 0 < outOf G l v → v = a ∨ S v

/-- Inside an acyclic flow a directed path is a lane of the flow. -/
theorem lane_of_path {m : Arcs V} (src : Sourced G m) (adj : ∀ u w, 0 < m u w → G.adj u w)
    {a b : V} (p : PathTo m a b) :
    ∃ l, Lane2 G (fun v => PathTo m a v) a b l ∧ ∀ u w, l u w ≤ m u w := by
  induction p with
  | @edge a b h =>
    have ne : a ≠ b := fun e => G.irrefl a (by have := adj a b h; rwa [← e] at this)
    refine ⟨arc a b 1,⟨?_,?_,?_,?_,?_,?_⟩,arc_le h⟩
    · intro u w q; obtain ⟨x,y⟩ := arc_pos q; rw [x,y]; exact adj _ _ h
    · intro v; rw [out_arc,into_arc]; omega
    · intro v; rw [out_arc]; split <;> omega
    · rw [into_arc,if_neg ne]
    · rw [out_arc,if_neg (Ne.symm ne)]
    · intro v q; rw [out_arc] at q
      by_cases e : v = a
      · exact Or.inl e
      · rw [if_neg e] at q; omega
  | @step a c b h p ih =>
    obtain ⟨l,L,le⟩ := ih
    have ne : a ≠ c := fun e => G.irrefl a (by have := adj a c h; rwa [← e] at this)
    have nb : a ≠ b := fun e => PathTo.irrefl src (by have q := PathTo.step h p; rw [← e] at q; exact q)
    have a0 : outOf G l a = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro q
      rcases L.on a q with e | e
      · exact ne e
      · exact PathTo.irrefl src (PathTo.step h e)
    have a1 : into G l a = 0 := by have := L.bal a; rw [if_neg nb,if_neg ne] at this; omega
    refine ⟨addArcs (arc a c 1) l,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · intro u w q
      by_cases e : 0 < arc a c 1 u w
      · obtain ⟨x,y⟩ := arc_pos e; rw [x,y]; exact adj _ _ h
      · exact L.adj u w (by unfold addArcs at q; omega)
    · intro v
      have := L.bal v
      rw [outOf_addArcs,into_addArcs,out_arc,into_arc]; omega
    · intro v
      have := L.one v
      rw [outOf_addArcs,out_arc]
      by_cases e : v = a
      · subst e; rw [if_pos rfl]; omega
      · rw [if_neg e]; omega
    · rw [into_addArcs,into_arc,if_neg ne]; omega
    · rw [outOf_addArcs,out_arc,if_neg (Ne.symm nb),L.stop]
    · intro v q
      by_cases e : v = a
      · exact Or.inl e
      rw [outOf_addArcs,out_arc,if_neg e] at q
      rcases L.on v (by omega) with x | x
      · rw [x]; exact Or.inr (.edge h)
      · exact Or.inr (.step h x)
    · intro u w
      have := le u w
      unfold addArcs arc
      by_cases e : u = a ∧ w = c
      · rw [if_pos e]
        have : l u w ≤ outOf G l u := le_out l u w
        rw [e.1,a0] at this; rw [e.1,e.2] at *; omega
      · rw [if_neg e]; omega
end Seven
