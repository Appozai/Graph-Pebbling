import ZLPath
open GraphPebbling.Core GraphPebbling.PaperD GraphPebbling.PaperF Prepub.Prism Prepub.Far
open Prepub.TwoFar (mark count positive count_sel mem_sel selected two_sel)
namespace Prepub.Zero
set_option maxHeartbeats 2300000
variable {V : Type} [DecidableEq V] {G : Graph V} {r : V} {L : Levels G r}
  {B : Board V} {x y z u v g : V} {Q : V → Board V} {T U : V → Prop}

theorem Quiet.exclusive (h : Quiet L B) (a : Assignment L B Q)
    (j : load G Q u=3) (s : 0<Q u x) (t : 0<Q v x) : u=v := by
  apply Classical.byContradiction; intro n
  have := h.full (h.six a) a j (a.legal _ _ s).2.1 (a.legal _ _ s).2.2
  have := a.two n x; omega

theorem Quiet.bill (h : Quiet L B) (a : Assignment L B Q) (i : V) :
    raw L B i + load G Q i + mark (spare L B Q) i + mark (freeGate G r B) i +
      mark (evenDeep L B) i + single r 1 i ≤
    ev B i + mark (active L B Q) i + mark (mixed G B Q) i + mark (pureGroup G B Q) i := by
  classical
  have zero (d : L.d i≠2) : load G Q i=0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun j => d (a.site j)))
  have root := L.zero
  by_cases e : i=r
  · subst i
    simp [raw,freeGate,evenDeep,spare,single,mark,ev,L.zero,h.root,G.irrefl,zero (by omega)]; omega
  by_cases k : G.adj i r
  · have := h.lip _ _ k
    have z := zero (by omega)
    simp [raw,mark,spare,freeGate,evenDeep,single,ev,k,e,z,show L.d i≠2 by omega,show L.d i≠3 by omega]
    split <;> (try split) <;> omega
  by_cases d : L.d i=2
  · have l := h.limit (h.six a) a d
    have b (t : 0<load G Q i) : B i%2=0 := by
      obtain ⟨x,j⟩ := pos (G:=G) (A:=Q i) t
      exact h.still x i (by have := a.one i x; omega) (a.legal i x j).2.2
    have t : load G Q i=0 ∨ B i%2=0 := by
      by_cases q : 0<load G Q i
      · exact Or.inr (b q)
      omega
    have f : load G Q i≠3 ∨ 1≤mark (mixed G B Q) i + mark (pureGroup G B Q) i := by
      by_cases m : load G Q i=3
      · right; by_cases p : pureGroup G B Q i <;> simp [mark,mixed,m,p]
      exact Or.inl m
    simp only [raw,d,↓reduceIte,show mark (freeGate G r B) i=0 by simp [mark,freeGate,k],
      show mark (evenDeep L B) i=0 by simp [mark,evenDeep,d],show single r 1 i=0 by simp [single,e]]
    have s : mark (spare L B Q) i = if B i=0 ∧ load G Q i=0 then 1 else 0 := by
      simp [spare,d,mark]
    have c : mark (active L B Q) i = if 2≤B i+load G Q i then 1 else 0 := by
      simp [active,d,mark]
    rw [s,c]; unfold ev
    split <;> split <;> split <;> omega
  simp only [show raw L B i=0 by simp [raw,d],zero d,show mark (freeGate G r B) i=0 by simp [mark,freeGate,k],
    show single r 1 i=0 by simp [single,e]]
  have hs : mark (spare L B Q) i + mark (evenDeep L B) i ≤ ev B i := by
    by_cases m : L.d i=3 <;> by_cases b : B i=0 <;> by_cases c : B i%2=0 <;>
      simp [mark,spare,evenDeep,d,ev,m,b,c] <;> (try split) <;> omega
  omega

theorem Quiet.surplus (h : Quiet L B) (a : Assignment L B Q) :
    count G (spare L B Q)+2 ≤ count G (pureGroup G B Q) := by
  have l : count G (active L B Q) ≤ count G (freeGate G r B) := by
    apply injection G _ _ G.adj
    · intro v j
      obtain ⟨g,e,d,f⟩ := exit j.1
      exact ⟨g,⟨f,h.empty (by have := h.six a; omega) a j e d f⟩,e⟩
    exact fun _ t _ _ i j e f => h.separate (h.six a) a i j e f t.1
  have m : count G (mixed G B Q) ≤ count G (evenDeep L B) := by
    apply injection G _ _ (fun u x => 0<Q u x)
    · intro u j
      apply Classical.byContradiction; intro no
      apply j.2; refine ⟨j.1,?_⟩; intro x t
      have := a.one u x
      by_cases c : B x%2=1
      · exact c
      exact (no ⟨x,⟨(a.legal _ _ t).2.1,by omega,by omega⟩,t⟩).elim
    exact fun _ _ _ _ i _ s t => h.exclusive a i.1 s t
  have q : mass G (raw L B) + mass G (load G Q) + count G (spare L B Q) +
      count G (freeGate G r B) + count G (evenDeep L B) + 1 ≤
      M G B + count G (active L B Q) + count G (mixed G B Q) + count G (pureGroup G B Q) := by
    rw [show 1=mass G (single r 1) from (mass_single _ _ _).symm]
    unfold count M mass; simp only [← total_add]
    exact total_le_total (fun i _ => h.bill a i)
  have := h.many; have := h.sum a; omega
end Prepub.Zero
