import SevenCoreFill

/-! # Lanes and explicit prism wins -/
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF
open Prepub Prepub.Prism Prepub.Far PrismObstruction
namespace Seven
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V}

/-- A walk from `a` to `b` whose inner sites satisfy `S`. -/
inductive Way (G : Graph V) (S : V → Prop) (b : V) : V → Prop
  | edge {a : V} : G.adj a b → Way G S b a
  | step {a c : V} : G.adj a c → S c → Way G S b c → Way G S b a

theorem Way.mono {S T : V → Prop} {a b : V} (h : ∀ v, S v → T v) (w : Way G S b a) : Way G T b a := by
  induction w with
  | edge e => exact .edge e
  | step e s _ ih => exact .step e (h _ s) ih

/-- Extend a walk at its end. -/
theorem Way.snoc {S : V → Prop} {a c b : V} (w : Way G S c a) (s : S c) (e : G.adj c b) :
    Way G S b a := by
  induction w with
  | edge e' => exact .step e' s (.edge e)
  | step e' s' _ ih => exact .step e' s' ih

/-- Walks with a length. -/
def WayN (G : Graph V) (S : V → Prop) (b : V) : Nat → V → Prop
  | 0, a => a = b
  | n+1, a => ∃ c, G.adj a c ∧ (c = b ∨ S c) ∧ WayN G S b n c

theorem Way.len {S : V → Prop} {a b : V} (w : Way G S b a) : ∃ n, WayN G S b n a := by
  induction w with
  | edge e => exact ⟨1,b,e,Or.inl rfl,rfl⟩
  | @step a c e s _ ih => obtain ⟨n,h⟩ := ih; exact ⟨n+1,c,e,Or.inr s,h⟩

theorem lane_of_len {S : V → Prop} {b : V} : ∀ (n : Nat) (a : V), WayN G S b n a →
    (∀ k, k < n → ¬ WayN G S b k a) → a ≠ b →
    ∃ l, Lane2 G S a b l ∧ ∀ v, 0 < outOf G l v → ∃ k, k ≤ n ∧ WayN G S b k v
  | 0, a, h, _, ne => absurd h ne
  | n+1, a, h, least, ne => by
    obtain ⟨c,e,sc,h'⟩ := h
    have nac : a ≠ c := fun q => G.irrefl a (by rw [← q] at e; exact e)
    by_cases cb : c = b
    · subst cb
      refine ⟨arc a c 1,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
      · intro u w q; obtain ⟨x,y⟩ := arc_pos q; rw [x,y]; exact e
      · intro v; rw [out_arc,into_arc]; omega
      · intro v; rw [out_arc]; split <;> omega
      · rw [into_arc,if_neg nac]
      · rw [out_arc,if_neg (Ne.symm nac)]
      · intro v q; rw [out_arc] at q
        by_cases x : v = a
        · exact Or.inl x
        · rw [if_neg x] at q; omega
      · intro v q; rw [out_arc] at q
        by_cases x : v = a
        · rw [x]; exact ⟨n+1,Nat.le_refl _,c,e,Or.inl rfl,h'⟩
        · rw [if_neg x] at q; omega
    have sc' : S c := by rcases sc with q | q; exact absurd q cb; exact q
    obtain ⟨l,L,on⟩ := lane_of_len n c h' (fun k kn q => least (k+1) (by omega) ⟨c,e,sc,q⟩) cb
    have a0 : outOf G l a = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro q
      obtain ⟨k,kn,w⟩ := on a q
      exact least k (by omega) w
    have a1 : into G l a = 0 := by have := L.bal a; rw [if_neg ne,if_neg nac] at this; omega
    refine ⟨addArcs (arc a c 1) l,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · intro u w q
      by_cases k : 0 < arc a c 1 u w
      · obtain ⟨x,y⟩ := arc_pos k; rw [x,y]; exact e
      · exact L.adj u w (by unfold addArcs at q; omega)
    · intro v
      have := L.bal v
      rw [outOf_addArcs,into_addArcs,out_arc,into_arc]; omega
    · intro v
      have := L.one v
      rw [outOf_addArcs,out_arc]
      by_cases x : v = a
      · subst x; rw [if_pos rfl]; omega
      · rw [if_neg x]; omega
    · rw [into_addArcs,into_arc,if_neg nac]; omega
    · rw [outOf_addArcs,out_arc,if_neg (Ne.symm ne),L.stop]
    · intro v q
      by_cases x : v = a
      · exact Or.inl x
      rw [outOf_addArcs,out_arc,if_neg x] at q
      rcases L.on v (by omega) with y | y
      · rw [y]; exact Or.inr sc'
      · exact Or.inr y
    · intro v q
      by_cases x : v = a
      · rw [x]; exact ⟨n+1,Nat.le_refl _,c,e,sc,h'⟩
      rw [outOf_addArcs,out_arc,if_neg x] at q
      obtain ⟨k,kn,w⟩ := on v (by omega)
      exact ⟨k,by omega,w⟩

/-- A walk gives a lane. -/
theorem Way.lane {S : V → Prop} {a b : V} (w : Way G S b a) (ne : a ≠ b) :
    ∃ l, Lane2 G S a b l := by
  classical
  obtain ⟨n,h⟩ := w.len
  have : ∀ n, WayN G S b n a → ∃ k, WayN G S b k a ∧ ∀ j, j < k → ¬ WayN G S b j a := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h
      by_cases c : ∃ j, j < n ∧ WayN G S b j a
      · obtain ⟨j,lt,q⟩ := c; exact ih j lt q
      · exact ⟨n,h,fun j lt q => c ⟨j,lt,q⟩⟩
  obtain ⟨k,h',least⟩ := this n h
  obtain ⟨l,L,_⟩ := lane_of_len k a h' least ne
  exact ⟨l,L⟩

/-- Off the walk a lane does nothing. -/
theorem Lane2.off {S : V → Prop} {a b : V} {l : Arcs V} (L : Lane2 G S a b l) {v : V}
    (va : v ≠ a) (vb : v ≠ b) (no : ¬ S v) : outOf G l v = 0 ∧ into G l v = 0 := by
  have o : outOf G l v = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro q
    rcases L.on v q with e | e
    · exact va e
    · exact no e
  have := L.bal v
  rw [if_neg va,if_neg vb] at this
  exact ⟨o,by omega⟩

theorem Lane2.ends {S : V → Prop} {a b : V} {l : Arcs V} (L : Lane2 G S a b l) (ne : a ≠ b) :
    outOf G l a = 1 ∧ into G l b = 1 := by
  have x := L.bal a
  have y := L.bal b
  have := L.start
  have := L.stop
  rw [if_neg ne,if_pos rfl] at x
  rw [if_pos rfl,if_neg (Ne.symm ne)] at y
  omega

theorem Lane2.stop_row {S : V → Prop} {a b : V} {l : Arcs V} (L : Lane2 G S a b l)
    (ra : r ≠ a) (no : ¬ S r) : ∀ c, l r c = 0 := by
  intro c
  have q := le_out (G:=G) l r c
  by_cases e : r = b
  · rw [e] at q ⊢; have := L.stop; omega
  · have := (L.off ra e no).1; omega

/-- Arcs of a sum. -/
theorem add_adj {m n : Arcs V} (h : ∀ a b, 0 < m a b → G.adj a b)
    (k : ∀ a b, 0 < n a b → G.adj a b) : ∀ a b, 0 < addArcs m n a b → G.adj a b := by
  intro a b q
  by_cases e : 0 < m a b
  · exact h a b e
  · exact k a b (by unfold addArcs at q; omega)

theorem arc_adj {u w : V} {k : Nat} (h : G.adj u w) : ∀ a b, 0 < arc u w k a b → G.adj a b := by
  intro a b q; obtain ⟨e,e'⟩ := arc_pos q; rw [e,e']; exact h

theorem add_stop {m n : Arcs V} (h : ∀ b, m r b = 0) (k : ∀ b, n r b = 0) :
    ∀ b, addArcs m n r b = 0 := by
  intro b; unfold addArcs; rw [h b,k b]

theorem arc_stop {u w : V} {k : Nat} (h : r ≠ u) : ∀ b, arc u w k r b = 0 := by
  intro b; unfold arc; rw [if_neg (fun e => h e.1)]

/-- No arcs. -/
def none2 : Arcs V := fun _ _ => 0
theorem none_adj : ∀ a b, 0 < (none2 : Arcs V) a b → G.adj a b := fun _ _ q => absurd q (Nat.lt_irrefl 0)
theorem none_stop : ∀ b, (none2 : Arcs V) r b = 0 := fun _ => rfl
theorem out_none (v : V) : outOf G none2 v = 0 := no_out (fun _ => rfl)
theorem into_none (v : V) : into G none2 v = 0 := total_zero_of_all_zero (fun _ _ => rfl)
end Seven
