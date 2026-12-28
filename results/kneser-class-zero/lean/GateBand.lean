import GateK94Cover
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94.Packing
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {w C : Board Pt}

def trace (d : Pt → Entry) (g x : Pt) : Prop :=
  let a := (d x).2.1
  let b := (d x).2.2
  let u := (d a).2.1
  let v := (d b).2.1
  u ≠ v ∧ disj x a ∧ disj x b ∧ disj a u ∧ disj b v ∧ disj u g ∧
    (d u).1 = 8 ∧ (d v).1 = 8
instance (d : Pt → Entry) (g x : Pt) : Decidable (trace d g x) := by
  unfold trace disj; infer_instance

structure Band (w : Board Pt) extends Packing w where
  cert : Certified w
  gate : Pt
  hit : graph.adj gate 0
  path : ∀ x, w x=2 → (∃ y z, y ≠ z ∧ WalkLen graph x y 2 ∧ WalkLen graph x z 2 ∧
    w y=8 ∧ w z=8) ∧ WalkLen graph x gate 3

def band (d : Pt → Entry) (p : Packing (fun x => (d x).1))
    (s : Certified (fun x => (d x).1)) (g : Pt) (hit : disj g 0)
    (ok : ∀ x, (d x).1=2 → trace d g x) : Band (fun x => (d x).1) := by
  refine ⟨p,s,g,hit,?_⟩
  intro x h
  obtain ⟨n,a,b,c,e,f,j,k⟩ := ok x h
  exact ⟨⟨_,_,n,.step a (.step c (.refl _)),.step b (.step e (.refl _)),j,k⟩,
    .step a (.step c (.step f (.refl _)))⟩

def ample (w C : Board Pt) (x : Pt) : Prop := w x=2 ∧ 8 ≤ C x

theorem one_large (p : Band w) (h : ¬ Solves graph C 0) {x : Pt} (a : ample w C x) :
    C x ≤ 15 ∧ ∀ y, ample w C y → x=y := by
  have u := (p.path x a.1).2
  have win : Solves graph (single p.gate 2) 0 :=
    ⟨_,reach_walk_push graph (.step p.hit (.refl _)) 1,by simp [single]⟩
  constructor
  · apply Nat.le_of_not_gt; intro big
    apply h
    have go := reach_walk_push graph u 2
    obtain ⟨B,k,b⟩ := win
    exact solves_mono graph (A:=single x (2*2^3)) (by intro v; unfold single; split <;> subst_vars <;> omega)
      ⟨B,reach_trans go k,b⟩
  intro y t
  apply Classical.byContradiction; intro ne
  have path := reach_add graph (reach_walk_push graph u 1) (reach_walk_push graph (p.path y t.1).2 1)
  rw [show addBoard (single p.gate 1) (single p.gate 1) = single p.gate 2 by
    funext v; simp [addBoard,single]; split <;> rfl] at path
  obtain ⟨B,k,b⟩ := win
  apply h
  apply solves_mono graph _ (show Solves graph _ 0 from ⟨B,reach_trans path k,b⟩)
  intro v
  have := a.2; have := t.2
  by_cases i : v=x
  · subst v; simp [addBoard,single,ne]; omega
  by_cases j : v=y
  · subst v; simp [addBoard,single,i]; omega
  simp [addBoard,single,i,j]

def over (w C : Board Pt) (x : Pt) := if w x=2 then C x/2-3 else 0
abbrev excessPairs (w C : Board Pt) := total sources (over w C)

theorem over_cap (p : Band w) (h : ¬ Solves graph C 0) :
    excessPairs w C ≤ 4 ∧ (0 < excessPairs w C → ∃ x, ample w C x) := by
  by_cases b : ∃ x, ample w C x
  · obtain ⟨x,a⟩ := b
    refine ⟨?_,fun _ => ⟨x,a⟩⟩
    obtain ⟨cap,unique⟩ := one_large p h a
    have v : leBoard (over w C) (single x 4) := by
      intro y
      by_cases yx : y=x
      · subst y; unfold over single; split <;> simp <;> omega
      have q : w y=2 → C y < 8 := by
        intro t; exact Nat.lt_of_not_ge (fun e => yx (unique y ⟨t,e⟩).symm)
      unfold over; split <;> omega
    have l := total_le_total (xs:=sources) (fun y _ => v y)
    by_cases j : x ∈ sources
    · unfold single at l
      rw [total_ite_eq (show sources.Nodup from graph.nodup.filter _) j] at l; exact l
    have r : total sources (single x 4) = 0 := total_zero_of_all_zero (by
      intro y m; have n : y ≠ x := fun e => j (e ▸ m); simp [single,n])
    rw [r] at l; unfold excessPairs; omega
  have z : excessPairs w C = 0 := total_zero_of_all_zero (by
    intro y _
    have q : w y=2 → C y < 8 := fun t => Nat.lt_of_not_ge (fun e => b ⟨y,t,e⟩)
    unfold over; split <;> omega)
  simp [z]
end Prepub.K94.Packing
