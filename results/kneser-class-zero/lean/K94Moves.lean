import K94Trees
import Vacancy
open GraphPebbling.Core Prepub.Weight
namespace Prepub.K94
set_option maxHeartbeats 1800000
variable {w C : Board Pt}
def tally (w C : Board Pt) := wt graph w C + mass graph (holes w C)
theorem plain (s : Certified w) (h : ¬ Solves graph C 0) :
    tally w C ≤ 196 := by
  have a := vacancy s.strategy s.two C h 0 0 (.inl rfl) (.inl rfl)
  unfold tally; rw [s.cost] at a; omega

theorem active (s : Certified w) (h : ¬ Solves graph C 0)
    {x : Pt} (low : w x=1 ∨ w x=2) (big : 2 ≤ C x) :
    tally w C + 2*w x ≤ 196 := by
  unfold tally
  rcases low with a|a
  · have b := vacancy s.strategy s.two C h 2 0 (.inr ⟨rfl,.inl ⟨x,a,big⟩⟩) (.inl rfl)
    rw [s.cost] at b; omega
  have b := vacancy s.strategy s.two C h 0 4 (.inl rfl) (.inr ⟨rfl,.inl ⟨x,a,big⟩⟩)
  rw [s.cost] at b; omega

theorem adjacent (s : Certified w) (h : ¬ Solves graph C 0)
    {x y : Pt} (e : graph.adj x y) (big : 2 ≤ C x) (odd : C y%2=1)
    (a : w x=1) (b : w y=2) : tally w C + 6 ≤ 196 := by
  let B := fun v => if v=x then C x-2 else if v=y then C y+1 else C v
  have ne : x ≠ y := fun t => graph.irrefl x (t ▸ e)
  have c : B x+2=C x := by simp [B]; omega
  have d : B y=C y+1 := by simp [B,Ne.symm ne]
  have f : ∀ v, v ≠ x → v ≠ y → B v=C v := by intro v i j; simp [B,i,j]
  have k : Step graph C B := ⟨x,y,e,big,c,d,f⟩
  have fail : ¬ Solves graph B 0 := by
    rintro ⟨F,j,t⟩; exact h ⟨F,reach_head k j,t⟩
  have eq : w y=2*w x := by omega
  have ea : holes w B = holes w C := by
    funext v; unfold holes
    by_cases i : v=x
    · subst v; split <;> omega
    by_cases j : v=y
    · subst v; split <;> omega
    rw [f _ i j]
  have v := vacancy s.strategy s.two B fail 2 4
    (.inr ⟨rfl,.inr ⟨y,b,by omega⟩⟩) (.inr ⟨rfl,.inl ⟨y,b,by omega⟩⟩)
  rw [s.cost,ea,weight_step c d f ne eq] at v
  unfold tally; omega

def extra (w : Board Pt) (y : Pt) := if w y=2 then 4 else 0

theorem pay (s : Certified w) (h : ¬ Solves graph C 0)
    {x y : Pt} (e : graph.adj x y) (big : 2 ≤ C x) (odd : C y%2=1)
    (pairs : (w x=1 ∨ w x=2) ∧ (w y=2 → w x=1)) :
    tally w C + 2*w x + extra w y ≤ 196 := by
  unfold extra; split
  · rename_i k
    have := adjacent s h e big odd (pairs.2 k) k; omega
  rw [Nat.add_zero]; exact active s h pairs.1 big

def bill (C : Board Pt) := tally w0 C + tally w1 C + tally w2 C + tally w3 C + tally w4 C
def low (x : Pt) := (w0 x=1 ∨ w0 x=2) ∧ (w1 x=1 ∨ w1 x=2) ∧
  (w2 x=1 ∨ w2 x=2) ∧ (w3 x=1 ∨ w3 x=2) ∧ (w4 x=1 ∨ w4 x=2)
instance (x : Pt) : Decidable (low x) := by unfold low; infer_instance
def avoids (x y : Pt) := (w0 y=2 → w0 x=1) ∧ (w1 y=2 → w1 x=1) ∧
  (w2 y=2 → w2 x=1) ∧ (w3 y=2 → w3 x=1) ∧ (w4 y=2 → w4 x=1)
instance (x y : Pt) : Decidable (avoids x y) := by unfold avoids; infer_instance

theorem low_props : ∀ x, net x=7 → low x ∧
    extra w0 x+extra w1 x+extra w2 x+extra w3 x+extra w4 x=8 ∧
    holes w0 (fun _ => 0) x + holes w1 (fun _ => 0) x + holes w2 (fun _ => 0) x +
      holes w3 (fun _ => 0) x + holes w4 (fun _ => 0) x = 3 := by decide

theorem upper_basic (h : ¬ Solves graph C 0) : bill C ≤ 980 := by
  unfold bill
  have := plain ok0 h; have := plain ok1 h; have := plain ok2 h
  have := plain ok3 h; have := plain ok4 h; omega

theorem upper_active (h : ¬ Solves graph C 0) {x : Pt} (l : net x=7) (big : 2 ≤ C x) :
    bill C ≤ 966 := by
  obtain ⟨a,b,c,d,e⟩ := (low_props x l).1
  have := active ok0 h a big; have := active ok1 h b big; have := active ok2 h c big
  have := active ok3 h d big; have := active ok4 h e big
  unfold bill; unfold net at l; omega

theorem upper_extra (h : ¬ Solves graph C 0) {x y : Pt} (l : net x=7) (big : 2 ≤ C x)
    (e : graph.adj x y) (p : avoids x y) (k : net y=7) (odd : C y%2=1) :
    bill C ≤ 958 := by
  obtain ⟨a,b,c,d,f⟩ := (low_props x l).1
  have t := (low_props y k).2.1
  obtain ⟨i,j,m,n,q⟩ := p
  have := pay ok0 h e big odd ⟨a,i⟩
  have := pay ok1 h e big odd ⟨b,j⟩
  have := pay ok2 h e big odd ⟨c,m⟩
  have := pay ok3 h e big odd ⟨d,n⟩
  have := pay ok4 h e big odd ⟨f,q⟩
  unfold bill; unfold net at l; omega

#print axioms upper_extra
end Prepub.K94
